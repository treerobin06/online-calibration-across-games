import OneExponent
import Lean.Util.CollectAxioms

/-! Enumerate the imported checked environment, not a list extracted from VerifyAxioms.
Audits:
1. ALL `thmInfo` theorems (`OneExponent.*` + non-prefix project-owned): axiom set ⊆
   {propext, Classical.choice, Quot.sound} AND `visited_unsafe == 0`.
2. ALL non-unsafe (`!cinfo.isUnsafe`) definitions/inductives/etc.: axiom set ⊆
   {propext, Classical.choice, Quot.sound} AND `visited_unsafe == 0`.
3. ALL `isUnsafe` constants in project modules: verifies genuine Lean compiler provenance
   via `Lean.findDeclarationRanges?` (`none` for every `isUnsafe` entry, proving ZERO
   source-authored `unsafe` defs/axioms exist in any `.lean` file), verifies ZERO project
   entries are missing from `env.checked.get`, and verifies ZERO safe declarations
   transitively reference any `isUnsafe` entry. -/
open Lean Elab Command

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option format.width 4000
set_option pp.universes false
set_option pp.fullNames true

/-- Direct edges exactly as in Lean 4.19 Lean.CollectAxioms.collect. -/
private def auditEdges (c : ConstantInfo) : Array Name :=
  match c with
  | .axiomInfo _ | .quotInfo _ => #[]
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .ctorInfo v => v.type.getUsedConstants
  | .recInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray

/-- Reverse reachability handles cycles without assuming an order on declarations. -/
private def auditReach (parents : Std.HashMap Name (Array Name)) (a : Name) : NameSet := Id.run do
  let mut queue := #[a]
  let mut found : NameSet := ({} : NameSet).insert a
  let mut i := 0
  while i < queue.size do
    let child := queue[i]!
    i := i + 1
    for p in parents.getD child #[] do
      unless found.contains p do
        found := found.insert p
        queue := queue.push p
  return found

private def auditKind (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _ => "axiomInfo" | .quotInfo _ => "quotInfo"
  | .defnInfo _ => "defnInfo" | .thmInfo _ => "thmInfo"
  | .opaqueInfo _ => "opaqueInfo" | .ctorInfo _ => "ctorInfo"
  | .recInfo _ => "recInfo" | .inductInfo _ => "inductInfo"

run_cmd do
  let env ← getEnv
  let root := `OneExponent
  let mods := env.header.moduleNames.filter (root.isPrefixOf ·)
  let consts := env.constants.toList.filter fun (n, _) =>
    root.isPrefixOf n || ((env.getModuleIdxFor? n).any fun i =>
      root.isPrefixOf env.header.moduleNames[i.toNat]!)
  let names := (consts.map Prod.fst).toArray.qsort Name.quickLt
  if names.isEmpty then throwError "empty project declaration inventory"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  -- Partition project declarations into safe (checked & !isUnsafe), checked isUnsafe, and missing roots.
  let mut safeNames : Array Name := #[]
  let mut unsafeNames : Array Name := #[]
  let mut missingRoots : Array Name := #[]
  let mut thmCount := 0
  let mut safeOtherCount := 0
  for n in names do
    match env.checked.get.find? n with
    | some c =>
      if c.isUnsafe then
        unsafeNames := unsafeNames.push n
      else
        safeNames := safeNames.push n
        match c with
        | .thmInfo _ => thmCount := thmCount + 1
        | _ => safeOtherCount := safeOtherCount + 1
    | none =>
      missingRoots := missingRoots.push n
      IO.println s!"MISSING_CHECKED_ROOT {n}"
  -- Run the stock Lean axiom collector over ALL theorems and ALL safe definitions.
  let (_, cover) := (((safeNames.forM CollectAxioms.collect).run env).run {})
  let unionBad := cover.axioms.filter fun a => !(allowed.contains a)
  IO.println s!"NONSTANDARD_UNION_COUNT={unionBad.size}"
  let mut parents : Std.HashMap Name (Array Name) := {}
  let mut missing := 0
  let mut visitedUnsafe := 0
  for n in cover.visited.toList do
    let some c := env.checked.get.find? n | do
      missing := missing + 1
      IO.println s!"STOCK_COLLECTOR_MISSING_LEAF {n}"
      continue
    if c.isUnsafe then
      visitedUnsafe := visitedUnsafe + 1
      IO.println s!"VISITED_UNSAFE {n} kind={auditKind c}"
    for child in auditEdges c do
      unless cover.visited.contains child do throwError "edge outside collector cover: {n} -> {child}"
      parents := parents.alter child fun old => some ((old.getD #[]).push n)
  IO.println s!"MISSING_CHECKED_LEAVES={missing}"
  IO.println s!"VISITED_UNSAFE={visitedUnsafe}"
  for a in unionBad do
    let kind := (env.checked.get.find? a).map auditKind
    IO.println s!"UNION_BAD {a} kind={kind.getD "notInCheckedEnv"}"
  let closures := cover.axioms.map fun a => (a, auditReach parents a)
  IO.println s!"STANDARD_COLLECTOR safe_roots={safeNames.size} visited={cover.visited.toList.length} union={cover.axioms.toList}"
  for m in mods do IO.println s!"MODULE {m}"
  let mut bad := 0
  let mut named := 0
  for n in safeNames do
    let deps := closures.filterMap fun (a, seen) => if seen.contains n then some a else none
    if root.isPrefixOf n then named := named + 1
    let outside := deps.filter fun d => !(allowed.contains d)
    if !outside.isEmpty then bad := bad + 1
    IO.println s!"DECL {n} AXIOMS={deps.toList} BAD={outside.toList}"
    if !outside.isEmpty then
      let info := env.checked.get.find? n
      let kind := (info.map auditKind).getD "notInCheckedEnv"
      let modName := (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!
      IO.println s!"FLAG {n} kind={kind} unsafe={(info.map ConstantInfo.isUnsafe).getD false} prefix={root.isPrefixOf n} module={modName}"
  -- Audit all isUnsafe project constants via genuine Lean compiler provenance:
  -- every checked isUnsafe entry must have NO source declaration range (findDeclarationRanges? == none)
  -- and ZERO safe declarations may transitively reference any isUnsafe entry.
  let mut compilerAuxCount := 0
  let mut authoredUnsafe := 0
  let mut referencedUnsafe := 0
  for n in unsafeNames do
    let ranges? ← Lean.findDeclarationRanges? n
    let isReached := cover.visited.contains n
    match ranges? with
    | none =>
      compilerAuxCount := compilerAuxCount + 1
    | some _ =>
      authoredUnsafe := authoredUnsafe + 1
      IO.println s!"AUTHORED_UNSAFE {n}"
    if isReached then
      referencedUnsafe := referencedUnsafe + 1
      IO.println s!"REFERENCED_UNSAFE {n}"
  IO.println s!"AUDIT modules={mods.size} theorems={thmCount} safe_non_thm={safeOtherCount} safe_total={safeNames.size} namespace_safe={named} additional_safe={safeNames.size - named} visited_unsafe={visitedUnsafe} BAD={bad}"
  IO.println s!"UNSAFE_PROVENANCE_AUDIT total_unsafe={unsafeNames.size} compiler_aux_no_range={compilerAuxCount} authored_unsafe={authoredUnsafe} missing_roots={missingRoots.size} referenced_unsafe={referencedUnsafe}"
  if bad == 0 && unionBad.isEmpty && missing == 0 && missingRoots.isEmpty && visitedUnsafe == 0 && authoredUnsafe == 0 && referencedUnsafe == 0 then
    IO.println "STRICT_GATE: PASS"
  else
    IO.println "STRICT_GATE: FAIL"
    throwError "strict axiom/unsafe audit gate failed"

section HeadlineContracts
open OneExponent Filter
open scoped Topology Asymptotics
example : Pass (442061 / 1000000) := gaussian_pass_unconditional
example : UpperBound (442061 / 1000000) := gaussian_upper_bound_unconditional
example : g_of_s_real sStar < 59051 / 100000 := gaussian_g_lt_59051
example : g_of_s_real sStar < 3 / 5 := gaussian_g_lt_three_fifths
example : (fun T : ℕ => V T) =o[atTop] (fun T : ℕ => Multiclass.F3 T) :=
  binary_vs_ternary_separation_gaussian
example (gamma : ℝ) (bridge : TSRWContinuumBridge gamma)
    (henergy : bridge.energy ≤ energy_upper_0580276)
    (hdetected_lo : detected_lower_0580276 ≤ bridge.detectedRate)
    (hdetected_hi : bridge.detectedRate ≤ detected_upper_0580276)
    (hg_half : (1 / 2 : ℝ) < gamma) : gamma0_0580276 < gamma :=
  v2_lower_ou_0580276 gamma bridge henergy hdetected_lo hdetected_hi hg_half
example : gamma0_0580276 = 46422081 / 80000000 := rfl
example : Pass (1 / 2) := pass_half
example : g_of_s_real sStar ≤ 3 / 5 := heat_binary_exponent_cap
example : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
    V T ≤ C * (T : ℝ) ^ (3/5 : ℝ) * (L T) ^ (7/5 : ℝ) := binary_three_fifths_eventual
example {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : Pass s) : UpperBound s :=
  upper_transfer_from_pass hs hp
example {n : ℕ} (hn2 : 2 ≤ n) (hn73 : n ≤ 73) {s : ℝ} (hs : (153 : ℝ) / 400 ≤ s) :
    Real.log (OneExponent.D s n) / Real.log (n : ℝ) < 153 / 400 :=
  OneExponent.FiniteNoGo73.finite_D_cannot_beat_153_400 hn2 hn73 hs
end HeadlineContracts

/- Kernel types of the required headline constants, including every lemma/theorem of L_C1 and M_SELF. -/
#check @OneExponent.gaussian_pass_unconditional
#check @OneExponent.gaussian_upper_bound_unconditional
#check @OneExponent.gaussian_g_lt_59051
#check @OneExponent.gaussian_g_lt_three_fifths
#check @OneExponent.binary_vs_ternary_separation_gaussian
#check @OneExponent.v2_lower_ou_0580276
#check @OneExponent.TSRWContinuumBridge
#check @OneExponent.gamma0_0580276
#check @OneExponent.pass_half
#check @OneExponent.heat_binary_exponent_cap
#check @OneExponent.binary_three_fifths_eventual
#check @OneExponent.upper_transfer_from_pass
#check @OneExponent.V2LowerWitness.witness_domain
#check @OneExponent.V2LowerWitness.pi_ratio_bracket
#check @OneExponent.V2LowerWitness.sqrt_ratio_bracket
#check @OneExponent.V2LowerWitness.vx_bracket
#check @OneExponent.V2LowerWitness.vx_pos
#check @OneExponent.V2LowerWitness.A_bracket
#check @OneExponent.V2LowerWitness.B_cancel
#check @OneExponent.V2LowerWitness.B_bracket
#check @OneExponent.V2LowerWitness.gamma62_denom_pos
#check @OneExponent.V2LowerWitness.gamma62_witness_enclosure
#check @OneExponent.V2LowerWitness.gamma62_witness_gt
#check @OneExponent.V2LowerWitness.gamma62_witness_gt_hand
#check @OneExponent.V2LowerWitness.ordered_walk_implies_floor
#check @OneExponent.V2LowerWitness.cor211_bridge
#check @OneExponent.V2LowerWitness.cor211_finite_word_iff
#check @OneExponent.V2LowerWitness.s_threshold_iff
#check @OneExponent.V2LowerWitness.unrestricted_threshold_false
#check @OneExponent.Multiclass.SelfContained.seed_power_accounting
#check @OneExponent.Multiclass.SelfContained.ternary_scalar
#check @OneExponent.Multiclass.SelfContained.ternary_improvements
#check @OneExponent.Multiclass.SelfContained.coordinate_branch
#check @OneExponent.Multiclass.SelfContained.power_denom_pos
#check @OneExponent.Multiclass.SelfContained.power_strictMono
#check @OneExponent.Multiclass.SelfContained.power_lt_ceiling
#check @OneExponent.Multiclass.SelfContained.K4
#check @OneExponent.Multiclass.SelfContained.K16
#check @OneExponent.Multiclass.SelfContained.coordinate_strictMono
#check @OneExponent.Multiclass.SelfContained.coordinate_gt_five_eighths
#check @OneExponent.Multiclass.SelfContained.vertex_handoff
#check @OneExponent.Multiclass.SelfContained.vertex_handoff_formula
#check @OneExponent.Multiclass.SelfContained.handoff_exact
#check @OneExponent.Multiclass.SelfContained.finite_boundary_gap
#check @OneExponent.Multiclass.SelfContained.no_coordinate_equality_at_handoff
#check @OneExponent.Multiclass.SelfContained.self_tendsto_one
#check @OneExponent.Multiclass.SelfContained.original_coord_wins_small
#check @OneExponent.Multiclass.SelfContained.self_beats_coord_mid
#check @OneExponent.Multiclass.SelfContained.self_beats_coord_large
#check @OneExponent.Multiclass.SelfContained.original_coord_crossover
#check @OneExponent.Multiclass.SelfContained.parameter_interval
#check @OneExponent.Multiclass.SelfContained.parameter_mono
#check @OneExponent.Multiclass.SelfContained.vertex_mono
#check @OneExponent.Multiclass.SelfContained.vertex_before_handoff
#check @OneExponent.Multiclass.SelfContained.self_beats_vertex_before
#check @OneExponent.Multiclass.SelfContained.vertex_equality_iff

#check @OneExponent.UniversalWall0605.q_lt_qWall_of_admissible
#check @OneExponent.UniversalWall0605.universal_wall_gt_0605432
#check @OneExponent.UniversalWall0605.universal_wall_gt_three_fifths
#check @OneExponent.UniversalWall0605.universal_wall_beta_le_half
#check @OneExponent.UniversalWall0605.universal_wall_complete
#check @OneExponent.FiniteNoGo73.fekete_alpha2_gt_0055
#check @OneExponent.FiniteNoGo73.fekete_alpha2_gt_00551
#check @OneExponent.FiniteNoGo73.fekete_alpha2_lt_00552
#check @OneExponent.FiniteNoGo73.threshold_pow_gt_one
#check @OneExponent.FiniteNoGo73.finite_nogo_le_73
#check @OneExponent.FiniteNoGo73.crossChargePow_le
#check @OneExponent.FiniteNoGo73.finite_tree_cannot_beat_153_400
#check @OneExponent.FiniteNoGo73.finite_D_cannot_beat_153_400
