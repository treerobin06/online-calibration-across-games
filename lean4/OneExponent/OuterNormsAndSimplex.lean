import OneExponent.FourGames
import OneExponent.WordPressure
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Real.Pointwise

/-! Exact-price vector calibration, finite-law outer norms, and certified brackets. -/
noncomputable section
namespace OneExponent.OuterSimplex
open Finset MeasureTheory
open scoped Classical

section OuterNorms
variable {I J : Type} [Fintype I]

def bucketPower (r : ℝ) (S : Finset J) (b : J → ℝ) : ℝ := ∑ j ∈ S, |b j| ^ r

def E_norm_r (r : ℝ) (μ : Law I) (S : Finset J) (b : I → J → ℝ) : ℝ :=
  μ.ev fun i => bucketPower r S (b i) ^ (1/r)

def R_r (r : ℝ) (μ : Law I) (S : Finset J) (b : I → J → ℝ) : ℝ :=
  (μ.ev fun i => bucketPower r S (b i)) ^ (1/r)

theorem expected_outer_norm_le_rooted {r : ℝ} (hr : 1 ≤ r)
    (μ : Law I) (S : Finset J) (b : I → J → ℝ) :
    E_norm_r r μ S b ≤ R_r r μ S b := by
  have hp : 0 < r := by linarith
  have hc := Real.concaveOn_rpow (show 0 ≤ 1/r by positivity) ((div_le_one hp).2 hr)
  exact hc.le_map_sum (fun i _ => μ.nonneg i) μ.total
    (fun i _ => show 0 ≤ bucketPower r S (b i) from
      sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem outer_exponent_strictly_above_reciprocal {r x : ℝ} (hr : 1 ≤ r) (hx : 0 < x) :
    1/(r+1) < (1+x)/(r+1+x) ∧ (1+x)/(r+1+x) < 1 := by
  have hp : 0 < r+1+x := by linarith
  refine ⟨(div_lt_div_iff₀ (by linarith) hp).2 ?_, (div_lt_one hp).2 (by linarith)⟩
  nlinarith [mul_pos (show 0 < r by linarith) hx]

theorem outer_scaling_balance {g ρ p : ℝ} (hg : 1/2 < g) (_hg' : g < 1)
    (_hρ : 0 < ρ) (hρ' : ρ ≤ 2*g-1) (hp : 1 ≤ p) :
    let z := p*(2*g-1)-ρ
    let f := g/(1+(p-1)*g+z/(p+1))
    let G := p*f
    let α := 1-G
    let κ := G/(p+1)
    0 ≤ z ∧ p*f = (p+1)*κ ∧ p*f = 1-α ∧ p*f = g+(p-1)*g*α-z*κ := by
  dsimp only
  have hz : 0 ≤ p*(2*g-1)-ρ := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*g-1 by linarith)]
  have h1 : 0 < p+1 := by linarith
  have h2 : 0 < 1+(p-1)*g+(p*(2*g-1)-ρ)/(p+1) := by
    linarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ g by linarith), div_nonneg hz h1.le]
  set z := p*(2*g-1)-ρ
  set f := g/(1+(p-1)*g+z/(p+1))
  have hf : f*(1+(p-1)*g+z/(p+1)) = g := div_mul_cancel₀ _ h2.ne'
  refine ⟨hz, ?_, by ring, ?_⟩
  · rw [mul_comm (p+1), div_mul_cancel₀ _ h1.ne']
  · simp only [div_eq_mul_inv] at hf ⊢
    linear_combination p * hf

theorem outer_unweighted_vs_weighted_distinction (n : ℕ) (hn : 1 ≤ n) (b : ℝ) :
    |b|^2 = (n:ℝ) * (n * |b/n|^2) ∧ (n:ℝ) * |b/n|^2 = |b|^2/n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hp]
  constructor <;> field_simp <;> ring

end OuterNorms

/-- Even outside the pressure's intended domain a passing upper endpoint
cannot be negative. On unbounded sets the real conditional supremum is zero. -/
private theorem d_nonneg_all (s : ℝ) : 0 ≤ d s := by
  unfold d
  by_cases h : BddAbove (Set.range (fun n : {k : ℕ // 2 ≤ k} => rate s n.val))
  · apply le_ciSup_of_le h ⟨2, le_rfl⟩
    apply div_nonneg _ (alphabet_log_pos (n := 2) le_rfl).le
    by_cases k : BddAbove (Set.range (@Z 2 s))
    · exact Real.log_nonneg ((single_letter (0 : Fin 2) s).symm.trans_le (le_ciSup k _))
    · unfold D
      rw [iSup, Real.sSup_of_not_bddAbove k, Real.log_zero]
  · rw [iSup, Real.sSup_of_not_bddAbove h]

theorem effective_bisection_bracket {s₁ s₂ : ℝ} (_h₁ : 0 ≤ s₁) (_h₂ : s₂ ≤ 1)
    (lo : s₁ < d s₁) (hi : d s₂ ≤ s₂) : s₁ < sStar ∧ sStar ≤ s₂ := by
  exact ⟨lt_of_not_ge (fun h => (not_lt_of_ge
    ((d_antitone star_mem.1 h).trans (star_fixed.trans_le h))) lo),
    (pass_iff ((d_nonneg_all s₂).trans hi)).1 ((pass_iff_d ((d_nonneg_all s₂).trans hi)).2 hi)⟩

theorem effective_bisection_certificates {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁)
    (h₂ : 0 ≤ s₂) (lo : Violation s₁) (hi : Pass s₂) : s₁ < sStar ∧ sStar ≤ s₂ :=
  ⟨(violation_iff h₁).1 lo, (pass_iff h₂).1 hi⟩

theorem residual_split {s : ℝ} (hs : 0 ≤ s) :
    |d s-s| = |d s-d sStar| + |s-sStar| := by
  rcases le_total s sStar with h | h
  · have ha := d_antitone hs h
    rw [abs_of_nonneg (by linarith [star_fixed] : 0 ≤ d s-s),
      abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr h), star_fixed]
    ring
  · have ha := d_antitone star_mem.1 h
    rw [abs_of_nonpos (by linarith [star_fixed] : d s-s ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonneg (sub_nonneg.mpr h), star_fixed]
    ring

theorem effective_residual_bound {s δ : ℝ} (hs : 0 ≤ s) (h : |d s-s| ≤ δ) :
    |s-sStar| ≤ δ := by linarith [residual_split hs, abs_nonneg (d s-d sStar)]

theorem g_of_s_lipschitz_quarter {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |g_of_s_real s - g_of_s_real t| ≤ (1/4:ℝ)*|s-t| := by
  have h1 : 0 < 2+s := by linarith
  have h2 : 0 < 2+t := by linarith
  have he : g_of_s_real s - g_of_s_real t = (s-t)/((2+s)*(2+t)) := by
    unfold g_of_s_real
    field_simp; ring
  rw [he, abs_div, abs_of_pos (mul_pos h1 h2), div_le_iff₀ (mul_pos h1 h2)]
  have hm : 4 ≤ (2+s)*(2+t) := by nlinarith [mul_nonneg hs ht]
  nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg (s-t))]


/-- At s = -2 every emission has weight one, so the underlying supremum is
unbounded, and its real-valued default is zero. This is why Pass alone is
not a sound upper-endpoint certificate off the nonnegative domain. -/
theorem negative_pass_counterexample : Pass (-2) ∧ ¬ sStar ≤ -2 := by
  refine ⟨?_, by linarith [star_mem.1]⟩
  intro n hn
  have ha (m : ℕ) : ∃ w : Word n, Z (-2) w = (m:ℝ) := by
    induction m with
    | zero => exact ⟨.stop, by simp [Z, score]⟩
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨.emit ⟨0, by omega⟩ w, ?_⟩
      change (product _ w) ^ (1+(-2:ℝ)/2) + Z (-2) w = _
      rw [hw]; norm_num; ring
  have hu : ¬ BddAbove (Set.range (@Z n (-2))) := by
    rintro ⟨c, hc⟩
    obtain ⟨m, hm⟩ := exists_nat_gt c
    obtain ⟨w, hw⟩ := ha m
    exact not_le_of_gt hm (hc ⟨w, hw⟩)
  rw [D, iSup, Real.sSup_of_not_bddAbove hu]
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem exponent_residual_bound {s δ : ℝ} (hs : 0 ≤ s) (hd : |d s-s| ≤ δ) :
    |g_of_s_real s - g_of_s_real sStar| ≤ δ/4 :=
  (g_of_s_lipschitz_quarter hs star_mem.1).trans (by linarith [effective_residual_bound hs hd])

abbrev Simplex (K : ℕ) := {p : Fin K → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
abbrev OutcomeSeq (K T : ℕ) := Fin T → Fin K
abbrev NodeK (K T : ℕ) := Σ t : Fin T, Fin t.val → Fin K
abbrev PolicyK (K T : ℕ) := NodeK K T → Simplex K
variable {K T : ℕ}

def entryK (y : OutcomeSeq K T) (t : Fin T) : NodeK K T :=
  ⟨t, fun j => y ⟨j.val, j.isLt.trans t.isLt⟩⟩

def pathK (P : PolicyK K T) (y : OutcomeSeq K T) (t : Fin T) : Simplex K := P (entryK y t)

def ledgerK (y : OutcomeSeq K T) (p : Fin T → Simplex K) (a : Simplex K) (k : Fin K) : ℝ :=
  ∑ t ∈ univ.filter (fun t => p t = a), ((if y t = k then 1 else 0) - a.val k)

def l1 (b : Fin K → ℝ) : ℝ := ∑ k, |b k|

def calErrorK (y : OutcomeSeq K T) (p : Fin T → Simplex K) : ℝ :=
  ∑ a ∈ univ.image p, l1 (ledgerK y p a)

def lossK (P : PolicyK K T) (y : OutcomeSeq K T) := calErrorK y (pathK P y)

theorem simplex_collision_le (a b : Fin K → ℝ) : l1 (a+b) ≤ l1 a + l1 b := by
  unfold l1
  rw [← sum_add_distrib]
  exact sum_le_sum fun k _ => abs_add_le _ _

theorem ledger_collision_le (y : OutcomeSeq K T) (p : Fin T → Simplex K) (a b : Simplex K) :
    l1 (ledgerK y p a + ledgerK y p b) ≤ l1 (ledgerK y p a) + l1 (ledgerK y p b) :=
  simplex_collision_le _ _

theorem errorK_extend (y : OutcomeSeq K T) (p : Fin T → Simplex K)
    (S : Finset (Simplex K)) (h : ∀ t, p t ∈ S) :
    calErrorK y p = ∑ a ∈ S, l1 (ledgerK y p a) := by
  apply sum_subset
  · intro a ha; obtain ⟨t, _, rfl⟩ := mem_image.mp ha; exact h t
  · intro a _ ha
    have hn : ∀ t, p t ≠ a := by simpa using ha
    simp [ledgerK, l1, hn]

theorem lossK_nonneg (P : PolicyK K T) (y : OutcomeSeq K T) : 0 ≤ lossK P y := by
  unfold lossK calErrorK l1
  exact
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem coord_le_one (p : Simplex K) (k : Fin K) : p.val k ≤ 1 :=
  (single_le_sum (fun i _ => p.property.1 i) (mem_univ k)).trans_eq p.property.2

theorem lossK_bound (P : PolicyK K T) (y : OutcomeSeq K T) : lossK P y ≤ (T:ℝ)*K := by
  let p := pathK P y
  have hm : ∀ t ∈ (univ : Finset (Fin T)), p t ∈ univ.image p := fun t ht => mem_image_of_mem p ht
  change calErrorK y p ≤ _
  calc
    _ ≤ ∑ a ∈ univ.image p, ∑ k : Fin K, ∑ _t ∈ univ.filter (fun t => p t = a), (1:ℝ) := by
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro k _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum; intro t _
      rw [abs_le]; split <;> constructor <;> linarith [a.property.1 k, coord_le_one a k]
    _ = ∑ a ∈ univ.image p, ∑ _t ∈ univ.filter (fun t => p t = a), (K:ℝ) := by
      apply sum_congr rfl; intro a _; rw [sum_comm]; simp
    _ = _ := by rw [sum_fiberwise_of_maps_to hm]; simp

structure FractionalK (K T : ℕ) where
  support : Finset (Simplex K)
  mass : NodeK K T → Simplex K → ℝ
  nonneg : ∀ x a, 0 ≤ mass x a
  total : ∀ x, ∑ a ∈ support, mass x a = 1
  off : ∀ x a, a ∉ support → mass x a = 0

def fracLossK (z : FractionalK K T) (y : OutcomeSeq K T) : ℝ :=
  ∑ a ∈ z.support, ∑ k, |∑ t, z.mass (entryK y t) a * ((if y t = k then 1 else 0)-a.val k)|

/-- Union of prices at all nodes of all leaves of a finite lottery. -/
def prices : Lottery (PolicyK K T) → Finset (Simplex K)
  | .pure P => univ.image P
  | .mix _ L R => prices L ∪ prices R

private theorem avg_local (Q : Lottery (PolicyK K T)) (S : Finset (Simplex K))
    (hs : prices Q ⊆ S) (f g : PolicyK K T → ℝ)
    (h : ∀ P, (∀ x, P x ∈ S) → f P = g P) : Q.avg f = Q.avg g := by
  induction Q with
  | pure P => exact h P (fun x => hs (mem_image_of_mem P (mem_univ x)))
  | mix w L R hl hr =>
    rw [Lottery.avg, Lottery.avg, hl (Subset.trans subset_union_left hs),
      hr (Subset.trans subset_union_right hs)]

def marginalK (Q : Lottery (PolicyK K T)) : FractionalK K T where
  support := prices Q
  mass x a := Q.avg fun P => if P x = a then 1 else 0
  nonneg x a := le_avg Q (fun P => by split <;> norm_num)
  total x := by
    rw [← avg_finset]
    calc
      _ = Q.avg (fun _ => 1) := avg_local Q (prices Q) (by rfl) _ _ (fun P h => by simp [h x])
      _ = _ := avg_const _ _
  off x a ha := by
    calc
      _ = Q.avg (fun _ => 0) := avg_local Q (prices Q) (by rfl) _ _ (fun P h => by
        have hn : P x ≠ a := fun he => ha (he ▸ h x)
        simp [hn])
      _ = _ := avg_const _ _

theorem marginalK_bucket (Q : Lottery (PolicyK K T)) (y : OutcomeSeq K T) (a : Simplex K) (k : Fin K) :
    (∑ t, (marginalK Q).mass (entryK y t) a * ((if y t = k then 1 else 0)-a.val k)) =
       Q.avg (fun P => ledgerK y (pathK P y) a k) := by
  simp only [ledgerK, sum_filter, marginalK, pathK]
  rw [avg_finset Q univ (fun t P => if P (entryK y t) = a then
    (if y t = k then 1 else 0)-a.val k else 0)]
  apply sum_congr rfl; intro t _
  rw [mul_comm, ← avg_mul]
  simp

theorem simplex_marginal_jensen (Q : Lottery (PolicyK K T)) (y : OutcomeSeq K T) :
    fracLossK (marginalK Q) y ≤ Q.avg (fun P => lossK P y) := by
  have he := avg_local Q (prices Q) (by rfl) (fun P => lossK P y)
    (fun P => ∑ a ∈ prices Q, l1 (ledgerK y (pathK P y) a))
    (fun P h => errorK_extend y _ _ (fun t => h (entryK y t)))
  rw [he, avg_finset]
  unfold fracLossK
  simp only [marginalK_bucket]
  apply sum_le_sum; intro a _
  unfold l1
  rw [avg_finset]
  exact sum_le_sum fun k _ => avg_abs _ _



def F_K (K T : ℕ) : ℝ := ⨅ z : FractionalK K T, ⨆ y, fracLossK z y
def B_K (K T : ℕ) : ℝ := ⨆ μ : Law (OutcomeSeq K T), ⨅ P : PolicyK K T, μ.ev (lossK P)

def vertex (k : Fin K) : Simplex K := ⟨fun i => if i=k then 1 else 0,
  fun i => by dsimp only; split <;> norm_num, by simp⟩

private theorem fractional_upperK [NeZero K] (z : FractionalK K T) {c : ℝ}
    (h : ∀ y, fracLossK z y ≤ c) : F_K K T ≤ c := by
  have hb : BddBelow (Set.range (fun z : FractionalK K T => ⨆ y, fracLossK z y)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨z, rfl⟩
    apply le_ciSup_of_le (Finite.bddAbove_range _) (fun _ => (0:Fin K))
    unfold fracLossK
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  exact (ciInf_le hb z).trans (ciSup_le h)

private theorem bayes_lowerK [NeZero K] (μ : Law (OutcomeSeq K T)) {b : ℝ}
    (h : ∀ P, b ≤ μ.ev (lossK P)) : b ≤ B_K K T := by
  letI : Nonempty (PolicyK K T) := ⟨fun _ => vertex 0⟩
  let P₀ : PolicyK K T := fun _ => vertex 0
  have hb : BddAbove (Set.range (fun ν : Law (OutcomeSeq K T) => ⨅ P, ν.ev (lossK P))) := by
    refine ⟨(T:ℝ)*K, ?_⟩; rintro _ ⟨ν, rfl⟩
    have hl : BddBelow (Set.range (fun P => ν.ev (lossK P))) := by
      refine ⟨0, ?_⟩; rintro _ ⟨P, rfl⟩
      exact (ev_const ν 0).symm.trans_le (ev_mono ν (lossK_nonneg P))
    exact (ciInf_le hl P₀).trans ((ev_mono ν (lossK_bound P₀)).trans_eq (ev_const ν _))
  exact le_ciSup_of_le hb μ (le_ciInf h)

/-- Separation takes place in the finite outcome space; the set of all
simplex-valued policies need not be finite, compact, or discretized. -/
theorem simplex_fractional_le_bayes [NeZero K] : F_K K T ≤ B_K K T := by
  letI : Nonempty (PolicyK K T) := ⟨fun _ => vertex 0⟩
  by_contra! hn
  obtain ⟨r, hr, hr'⟩ := exists_between hn
  by_cases hm : ∃ Q : Lottery (PolicyK K T), ∀ y, Q.avg (fun P => lossK P y) < r
  · obtain ⟨Q,hQ⟩ := hm
    exact (not_le_of_gt hr') (fractional_upperK (marginalK Q)
      (fun y => (simplex_marginal_jensen Q y).trans (hQ y).le))
  · have hd : Disjoint (strictBox (OutcomeSeq K T) r) (payoffSet (@lossK K T)) := by
      rw [Set.disjoint_left]
      rintro _ h ⟨Q, rfl⟩
      exact hm ⟨Q,h⟩
    obtain ⟨L,u,hl,hu⟩ := geometric_hahn_banach_open (convex_box _ r) (open_box _ r)
      (convex_payoff _) hd
    obtain ⟨μ,b,hb,h⟩ := separation_law _ hr L.toLinearMap hl hu
    exact (not_le_of_gt hb) (bayes_lowerK μ h)

@[ext] structure TapeK (K T : ℕ) where
  law : Measure (PolicyK K T)
  prob : IsProbabilityMeasure law
attribute [instance] TapeK.prob

def fixedRiskK (q : TapeK K T) (y : OutcomeSeq K T) : ℝ := ∫ P, lossK P y ∂q.law
def O_K (K T : ℕ) : ℝ := ⨅ q : TapeK K T, ⨆ y, fixedRiskK q y

def visitsK (p : Fin T → Simplex K) (a : Simplex K) : ℝ := ∑ t, if p t=a then (1:ℝ) else 0

theorem errorK_per_visit (y : OutcomeSeq K T) (p : Fin T → Simplex K) :
    calErrorK y p = ∑ t, l1 (ledgerK y p (p t)) / visitsK p (p t) := by
  have hm : ∀ t ∈ (univ : Finset (Fin T)), p t ∈ univ.image p := fun t ht => mem_image_of_mem p ht
  rw [← sum_fiberwise_of_maps_to hm (fun t => l1 (ledgerK y p (p t)) / visitsK p (p t))]
  apply sum_congr rfl; intro a ha
  let A := univ.filter (fun t => p t=a)
  obtain ⟨i, hi, hir⟩ := mem_image.mp ha
  have hcard : 0 < A.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,hir⟩⟩
  have hv : visitsK p a = (A.card : ℝ) := by simp [visitsK,A]
  calc
    _ = ∑ _ ∈ A, l1 (ledgerK y p a) / visitsK p a := by
      rw [sum_const, nsmul_eq_mul, hv, mul_div_cancel₀ _ (by positivity)]
    _ = _ := sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2])

theorem simplex_loss_measurable (y : OutcomeSeq K T) : Measurable (fun P : PolicyK K T => lossK P y) := by
  have hx (i : Fin T) : Measurable (fun P : PolicyK K T => pathK P y i) := measurable_pi_apply _
  have he (i j : Fin T) : MeasurableSet {P : PolicyK K T | pathK P y i = pathK P y j} :=
    by simpa only [Function.comp_apply, Subtype.val_inj] using
         measurableSet_eq_fun (measurable_subtype_coe.comp (hx i)) (measurable_subtype_coe.comp (hx j))
  simp only [lossK,errorK_per_visit]
  apply Finset.measurable_sum; intro t _
  apply Measurable.div
  · unfold l1; apply Finset.measurable_sum; intro k _
    simp only [← Real.norm_eq_abs]; apply Measurable.norm
    simp only [ledgerK,sum_filter]
    apply Finset.measurable_sum; intro i _
    exact (measurable_const.sub ((measurable_pi_apply k).comp (measurable_subtype_coe.comp (hx t)))).ite
      (he i t) measurable_const
  · unfold visitsK
    exact Finset.measurable_sum _ (fun i _ => measurable_const.ite (he i t) measurable_const)

theorem simplex_loss_integrable (q : TapeK K T) (y : OutcomeSeq K T) :
    Integrable (fun P => lossK P y) q.law := by
  refine (integrable_const (μ := q.law) ((T:ℝ)*K)).mono' (simplex_loss_measurable y).aestronglyMeasurable ?_
  filter_upwards with P
  rw [Real.norm_eq_abs, abs_of_nonneg (lossK_nonneg P y)]
  exact lossK_bound P y

theorem simplex_bayes_le_oblivious [NeZero K] : B_K K T ≤ O_K K T := by
  letI : Nonempty (PolicyK K T) := ⟨fun _ => vertex 0⟩
  letI : Nonempty (TapeK K T) := ⟨⟨Measure.dirac (fun _ => vertex 0), inferInstance⟩⟩
  apply le_ciInf; intro q
  apply ciSup_le; intro μ
  have hi : ∀ y ∈ (univ : Finset (OutcomeSeq K T)), Integrable (fun P => μ.prob y * lossK P y) q.law :=
    fun y _ => (simplex_loss_integrable q y).const_mul _
  have he : (∫ P, μ.ev (lossK P) ∂q.law) = μ.ev (fixedRiskK q) := by
    unfold Law.ev fixedRiskK
    rw [integral_finset_sum univ hi]
    simp only [integral_const_mul]
  have hb : BddBelow (Set.range (fun P => μ.ev (lossK P))) := by
    refine ⟨0, ?_⟩; rintro _ ⟨P,rfl⟩
    exact (ev_const μ 0).symm.trans_le (ev_mono μ (lossK_nonneg P))
  calc
    _ = ∫ _P, (⨅ P, μ.ev (lossK P)) ∂q.law := by simp
    _ ≤ ∫ P, μ.ev (lossK P) ∂q.law := integral_mono (integrable_const _) (integrable_finset_sum _ hi)
      (fun P => ciInf_le hb P)
    _ = _ := he
    _ ≤ _ := (ev_mono μ (g := fun _ => ⨆ y, fixedRiskK q y)
      (fun y => le_ciSup (Finite.bddAbove_range _) y)).trans_eq (ev_const μ _)

theorem simplex_value_inequalities (hK : 2 ≤ K) : F_K K T ≤ O_K K T ∧ F_K K T ≤ B_K K T := by
  letI : NeZero K := ⟨by omega⟩
  exact ⟨simplex_fractional_le_bayes.trans simplex_bayes_le_oblivious, simplex_fractional_le_bayes⟩


/-- The first simplex coordinate corresponds to the scalar "true" outcome. -/
def binaryClass : Bool ≃ Fin 2 where
  toFun b := if b then 0 else 1
  invFun k := decide (k=0)
  left_inv b := by cases b <;> decide
  right_inv k := by fin_cases k <;> decide

def binaryForecast : Price ≃ᵐ Simplex 2 where
  toFun p := ⟨fun k => if k=0 then p.val else 1-p.val, by
    constructor
    · intro k; dsimp only; split
      · exact p.property.1
      · linarith [p.property.2]
    · simp [Fin.sum_univ_two]⟩
  invFun a := ⟨a.val 0, a.property.1 0, coord_le_one a 0⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv a := by
    apply Subtype.ext; funext k
    have ht := a.property.2
    rw [Fin.sum_univ_two] at ht
    fin_cases k <;> simp
    linarith
  measurable_toFun := by
    apply Measurable.subtype_mk
    apply measurable_pi_lambda; intro k
    by_cases hk : k=0 <;> simp only [hk, if_true, if_false]
    · exact measurable_subtype_coe
    · exact measurable_const.sub measurable_subtype_coe
  measurable_invFun := by
    apply Measurable.subtype_mk
    exact (measurable_pi_apply _).comp measurable_subtype_coe

def binSeq (T : ℕ) : BinarySequence T ≃ OutcomeSeq 2 T :=
  Equiv.piCongrRight fun _ => binaryClass

def binNode (T : ℕ) : Node T ≃ NodeK 2 T :=
  Equiv.sigmaCongrRight fun _ => Equiv.piCongrRight fun _ => binaryClass

def binPlan (T : ℕ) : Policy T ≃ᵐ PolicyK 2 T where
  toFun P x := binaryForecast (P ((binNode T).symm x))
  invFun P x := binaryForecast.symm (P (binNode T x))
  left_inv P := by funext x; simp
  right_inv P := by funext x; simp
  measurable_toFun := measurable_pi_lambda _ fun x => binaryForecast.measurable.comp (measurable_pi_apply _)
  measurable_invFun := measurable_pi_lambda _ fun x => binaryForecast.symm.measurable.comp (measurable_pi_apply _)

theorem binPath (P : Policy T) (y : BinarySequence T) (t : Fin T) :
    pathK (binPlan T P) (binSeq T y) t = binaryForecast (path P y t) := by
  have he : entryK (binSeq T y) t = binNode T (entry y t) := rfl
  change binaryForecast (P ((binNode T).symm (entryK (binSeq T y) t))) = _
  rw [he, Equiv.symm_apply_apply]; rfl

theorem binary_single_increment (y p : ℝ) : |y-p| + |(1-y)-(1-p)| = 2*|y-p| := by
  rw [show (1-y)-(1-p) = -(y-p) by ring, abs_neg]; ring

private theorem binary_bucket (y : BinarySequence T) (p : PriceSequence T) (a : Price) :
    l1 (ledgerK (binSeq T y) (fun t => binaryForecast (p t)) (binaryForecast a)) =
    2*|bucket y p a a.val| := by
  have h₀ (b : Bool) : ((if binaryClass b=0 then 1 else 0):ℝ) = bitValue b := by
    cases b <;> norm_num [binaryClass, bitValue]
  have h₁ (b : Bool) : ((if binaryClass b=1 then 1 else 0):ℝ) = 1-bitValue b := by
    cases b <;> norm_num [binaryClass, bitValue]
  change (∑ k : Fin 2, |∑ t ∈ univ.filter (fun t => binaryForecast (p t) = binaryForecast a),
    ((if binaryClass (y t) = k then 1 else 0) - (if k=0 then a.val else 1-a.val))|) = _
  simp only [Fin.sum_univ_two, binaryForecast.injective.eq_iff, h₀, h₁, if_true,
    one_ne_zero, if_false, bucket]
  have he (t : Fin T) : 1-bitValue (y t)-(1-a.val) = -(bitValue (y t)-a.val) := by ring
  simp only [he, sum_neg_distrib, abs_neg]; ring

theorem binary_simplex_factor_two (y : BinarySequence T) (p : PriceSequence T) :
    calErrorK (binSeq T y) (fun t => binaryForecast (p t)) = 2*calibrationError y p := by
  unfold calErrorK calibrationError
  rw [show univ.image (fun t => binaryForecast (p t)) = (univ.image p).image binaryForecast by
    rw [image_image]; rfl, sum_image binaryForecast.injective.injOn, mul_sum]
  exact sum_congr rfl (fun a _ => binary_bucket y p a)

@[ext] structure OpponentK (K T : ℕ) where
  play : PolicyK K T → OutcomeSeq K T
  causal : ∀ P Q t, (∀ i : Fin T, i < t → play P i = play Q i ∧
    pathK P (play P) i = pathK Q (play Q) i) → play P t = play Q t
  borel : ∀ y, MeasurableSet {P | play P = y}

def adaptiveRiskK (q : TapeK K T) (A : OpponentK K T) : ℝ :=
  ∫ P, lossK P (A.play P) ∂q.law

def V_K (K T : ℕ) : ℝ := ⨅ q : TapeK K T, ⨆ A : OpponentK K T, adaptiveRiskK q A

def binTape (T : ℕ) (q : Tape T) : TapeK 2 T :=
  ⟨q.law.map (binPlan T), isProbabilityMeasure_map (binPlan T).measurable.aemeasurable⟩

theorem binTape_surj : Function.Surjective (binTape T) := by
  intro q
  refine ⟨⟨q.law.map (binPlan T).symm, isProbabilityMeasure_map (binPlan T).symm.measurable.aemeasurable⟩, ?_⟩
  cases q with
  | mk μ h =>
    apply TapeK.ext
    exact MeasurableEquiv.map_map_symm (binPlan T)

/-- Both components of the past transcript, not the present price, are transported. -/
def binOpponent (T : ℕ) (A : Opponent T) : OpponentK 2 T where
  play U := binSeq T (A.play ((binPlan T).symm U))
  causal U W t h := by
    obtain ⟨P,rfl⟩ := (binPlan T).surjective U
    obtain ⟨Q,rfl⟩ := (binPlan T).surjective W
    simp only [MeasurableEquiv.symm_apply_apply] at h ⊢
    apply congrArg binaryClass
    apply A.causal
    intro i hi
    obtain ⟨hy,hp⟩ := h i hi
    exact ⟨binaryClass.injective hy, binaryForecast.injective (by simpa only [binPath] using hp)⟩
  borel y := by
    have he : {U : PolicyK 2 T | binSeq T (A.play ((binPlan T).symm U)) = y} =
        (binPlan T).symm ⁻¹' {P | A.play P = (binSeq T).symm y} := by
      ext U; exact (binSeq T).apply_eq_iff_eq_symm_apply
    rw [he]
    exact (binPlan T).symm.measurable (A.borel _)

def scalarOpponent (T : ℕ) (A : OpponentK 2 T) : Opponent T where
  play P := (binSeq T).symm (A.play (binPlan T P))
  causal P Q t h := by
    let y := (binSeq T).symm (A.play (binPlan T P))
    let z := (binSeq T).symm (A.play (binPlan T Q))
    have hy : binSeq T y = A.play (binPlan T P) := (binSeq T).apply_symm_apply _
    have hz : binSeq T z = A.play (binPlan T Q) := (binSeq T).apply_symm_apply _
    change y t = z t
    apply binaryClass.injective
    change binSeq T y t = binSeq T z t
    rw [hy,hz]
    apply A.causal
    intro i hi
    rw [←hy,←hz,binPath,binPath]
    exact ⟨congrArg binaryClass (h i hi).1, congrArg binaryForecast (h i hi).2⟩
  borel y := by
    have he : {P : Policy T | (binSeq T).symm (A.play (binPlan T P)) = y} =
        (binPlan T) ⁻¹' {U | A.play U = binSeq T y} := by
      ext P; exact (binSeq T).symm_apply_eq
    rw [he]; exact (binPlan T).measurable (A.borel _)

theorem binOpponent_surj : Function.Surjective (binOpponent T) := by
  intro A
  refine ⟨scalarOpponent T A, ?_⟩
  cases A with
  | mk play causal borel =>
    apply OpponentK.ext
    funext U
    change binSeq T ((binSeq T).symm (play (binPlan T ((binPlan T).symm U)))) = _
    simp

theorem binary_adaptiveRisk (q : Tape T) (A : Opponent T) :
    adaptiveRiskK (binTape T q) (binOpponent T A) = 2*adaptiveRisk q A := by
  unfold adaptiveRiskK binTape adaptiveRisk
  rw [integral_map_equiv, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with P
  change lossK (binPlan T P) (binSeq T (A.play ((binPlan T).symm (binPlan T P)))) = _
  rw [MeasurableEquiv.symm_apply_apply]
  unfold lossK
  simp_rw [show pathK (binPlan T P) (binSeq T (A.play P)) = fun t => binaryForecast (path P (A.play P) t)
    from funext (binPath P (A.play P))]
  exact binary_simplex_factor_two _ _

theorem binary_simplex_value_factor_two (T : ℕ) : V_K 2 T = 2 * OneExponent.V T := by
  unfold V_K OneExponent.V
  rw [← binTape_surj.iInf_comp (fun q : TapeK 2 T => ⨆ A, adaptiveRiskK q A),
    Real.mul_iInf_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  funext q
  rw [← binOpponent_surj.iSup_comp (adaptiveRiskK (binTape T q)), Real.mul_iSup_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  funext A
  exact binary_adaptiveRisk q A

/-- Push forward a finite family of balances along any many-to-one label map.
Balances are already formed: changing a historical forecast is not mere merging. -/
theorem simplex_merge_labels {A J : Type} (S : Finset A) (f : A → J) (b : A → Fin K → ℝ) :
    (∑ j ∈ S.image f, l1 (fun k => ∑ a ∈ S.filter (fun a => f a = j), b a k))
    ≤ ∑ a ∈ S, l1 (b a) := by
  have hm : ∀ a ∈ S, f a ∈ S.image f := fun a ha => mem_image_of_mem f ha
  rw [← sum_fiberwise_of_maps_to hm (fun a => l1 (b a))]
  apply sum_le_sum; intro j _
  unfold l1
  rw [sum_comm (s := S.filter _) (t := univ)]
  exact sum_le_sum fun k _ => abs_sum_le_sum_abs _ _

/-- The expression printed in Appendix H has a different numerator and
an extra factor of r. It also clears the reciprocal lower benchmark. -/
theorem appendixH_exponent_gap {r x : ℝ} (hr : 1 ≤ r) (hx : 0 < x) :
    (r+x)/(r*(r+1+x)) - 1/(r+1) = x/(r*(r+1+x)*(r+1)) ∧
    1/(r+1) < (r+x)/(r*(r+1+x)) := by
  have h₁ : 0 < r := by linarith
  have h₂ : 0 < r+1 := by linarith
  have h₃ : 0 < r+1+x := by linarith
  constructor
  · field_simp; ring
  · apply (div_lt_div_iff₀ h₂ (mul_pos h₁ h₃)).2
    nlinarith

/-- These two estimates distinguish the inverse residual bound with constant
one from the forward residual map, which only needs a constant of two. -/
theorem residual_two_sided {s : ℝ} (hs : 0 ≤ s) :
    |s-sStar| ≤ |d s-s| ∧ |d s-s| ≤ 2*|s-sStar| := by
  have hl := (lipschitzOnWith_iff_dist_le_mul.mp d_lipschitz) s hs sStar star_mem.1
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hl
  exact ⟨effective_residual_bound hs le_rfl, by linarith [residual_split hs]⟩

theorem exponent_interval_of_bracket {a b δ : ℝ} (ha : 0 ≤ a)
    (h₁ : a < sStar) (h₂ : sStar ≤ b) (hw : b-a ≤ δ) :
    g_of_s_real a < g_of_s_real sStar ∧ g_of_s_real sStar ≤ g_of_s_real b ∧
      g_of_s_real b - g_of_s_real a ≤ δ/4 := by
  have hb := star_mem.1.trans h₂
  have h₃ := g_real_strictMono ha star_mem.1 h₁
  have h₄ := g_real_strictMono.monotoneOn star_mem.1 hb h₂
  refine ⟨h₃, h₄, ?_⟩
  have hl := g_of_s_lipschitz_quarter hb ha
  rw [abs_of_nonneg (sub_nonneg.mpr (h₃.le.trans h₄)),
      abs_of_nonneg (sub_nonneg.mpr (h₁.le.trans h₂))] at hl
  linarith

theorem unrestricted_pass_bracket_false :
    ¬ (∀ a b : ℝ, 0 ≤ a → b ≤ 1 → Violation a → Pass b → a < sStar ∧ sStar ≤ b) := by
  intro h
  exact negative_pass_counterexample.2
    ((h 0 (-2) le_rfl (by norm_num) ((violation_iff le_rfl).2 star_pos) negative_pass_counterexample.1).2)

/-! Reproducible kernel dependency inventory. -/

end OneExponent.OuterSimplex
