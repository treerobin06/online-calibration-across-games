import OneExponent.FourGames

/-! # A finite grid upper bound against adaptive opponents -/
noncomputable section
namespace OneExponent

/-! Appendix B, removing the prior. A finite family of legal pure plans induces
only finitely many reply vectors. The opponent still sees the original prices. -/
section AdaptiveMinimax
open MeasureTheory
variable {T : ℕ} {H : Type} [Fintype H]

def traceSet (P : H → Policy T) := Set.range (fun A : Opponent T => fun i => A.play (P i))
abbrev Reply (P : H → Policy T) := ↥(traceSet P)

instance replyFintype (P : H → Policy T) : Fintype (Reply P) := Fintype.ofFinite _

def against (P : H → Policy T) (i : H) (Y : Reply P) := loss (P i) (Y.val i)

theorem adaptive_upper (q : Tape T) {r : ℝ} (h : ∀ A, adaptiveRisk q A ≤ r) : V T ≤ r := by
  have hb : BddBelow (Set.range (fun w : Tape T => ⨆ A, adaptiveRisk w A)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hs : BddAbove (Set.range (adaptiveRisk w)) := by
      refine ⟨(T:ℝ), ?_⟩
      rintro _ ⟨A, rfl⟩
      exact adaptive_le_horizon w A
    exact le_ciSup_of_le hs (fixed (fun _ => false))
      (integral_nonneg (fun _ => (error_bounds _ _).1))
  exact (ciInf_le hb q).trans (ciSup_le h)

theorem adaptive_minimax [Nonempty H] (P : H → Policy T) {c : ℝ}
    (h : ∀ μ : Law (Reply P), ∃ i, μ.ev (against P i) ≤ c) : V T ≤ c := by
  by_contra! hn
  obtain ⟨r, hr, hr'⟩ := exists_between hn
  obtain ⟨Q, hQ⟩ := finite_minimax (against P) hr (fun μ _ hb => by
    obtain ⟨i, hi⟩ := h μ
    exact (hb i).trans hi)
  obtain ⟨μ, hμ, hE⟩ := lottery_measure (Q.map P)
  let q : Tape T := ⟨μ, hμ⟩
  apply (not_le.mpr hr')
  apply adaptive_upper q
  intro A
  change (∫ p, loss p (A.play p) ∂μ) ≤ r
  rw [(hE _).2, avg_map]
  exact (hQ ⟨fun i => A.play (P i), A, rfl⟩).le

end AdaptiveMinimax

/-! Appendix B, real forecasts. A reply is allowed to change later outcomes
after observing a changed price. The current outcome remains fixed when the
forecast plan is modified only at or after the current round. -/
section ConditionalMean
open Finset
variable {T : ℕ}

theorem prefix_entry {y z : BinarySequence T} {t : Fin T} (h : ∀ i < t, y i = z i) :
    entry y t = entry z t := by
  unfold entry
  congr 1
  funext i
  exact h _ i.isLt

theorem entry_prefix {y z : BinarySequence T} {t : Fin T} (h : entry y t = entry z t) :
    ∀ i < t, y i = z i := by
  have he : (entry y t).2 = (entry z t).2 := eq_of_heq (Sigma.mk.inj h).2
  exact fun i hi => congrFun he ⟨i.val,hi⟩

theorem opponent_prefix (A : Opponent T) {P Q : Policy T} {t : Fin T}
    (h : ∀ x : Node T, x.1 < t → P x = Q x) :
    ∀ i ≤ t, A.play P i = A.play Q i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    apply A.causal
    intro j hj
    have hpre := prefix_entry (y := A.play P) (z := A.play Q) (t := j)
      (fun l hl => ih l (hl.trans hj) ((hl.trans hj).le.trans hi))
    refine ⟨ih j hj (hj.le.trans hi), ?_⟩
    rw [path, path, hpre, h _ (hj.trans_le hi)]

variable {Y X : Type} [Fintype Y] [DecidableEq X]

def cellMass (μ : Law Y) (a : Y → X) (x : X) := ∑ y ∈ univ.filter (fun y => a y = x), μ.prob y

def wetMass (μ : Law Y) (a : Y → X) (b : Y → Bool) (x : X) :=
  ∑ y ∈ univ.filter (fun y => a y = x), μ.prob y * bitValue (b y)

theorem cell_bounds (μ : Law Y) (a : Y → X) (b : Y → Bool) (x : X) :
    0 ≤ wetMass μ a b x ∧ wetMass μ a b x ≤ cellMass μ a x := by
  constructor
  · apply sum_nonneg
    intro y _
    unfold bitValue
    split <;> simp [μ.nonneg]
  · apply sum_le_sum
    intro y _
    unfold bitValue
    split <;> simp [μ.nonneg]

def conditionalMean (μ : Law Y) (a : Y → X) (b : Y → Bool) (x : X) : Price :=
  ⟨wetMass μ a b x / cellMass μ a x, by
    obtain ⟨h₁,h₂⟩ := cell_bounds μ a b x
    rcases (h₁.trans h₂).eq_or_lt with hz | hz
    · simp [← hz]
    exact ⟨div_nonneg h₁ hz.le, (div_le_one hz).mpr h₂⟩⟩

theorem conditional_total (μ : Law Y) (a : Y → X) (b : Y → Bool) (x : X) :
    cellMass μ a x * (conditionalMean μ a b x).val = wetMass μ a b x := by
  obtain ⟨h₁,h₂⟩ := cell_bounds μ a b x
  rcases (h₁.trans h₂).eq_or_lt with hz | hz
  · rw [← hz, zero_mul]
    linarith
  exact mul_div_cancel₀ _ hz.ne'

theorem conditional_centered [Fintype X] (μ : Law Y) (a : Y → X) (b : Y → Bool) (f : X → ℝ) :
    μ.ev (fun y => f (a y) * (bitValue (b y) - (conditionalMean μ a b (a y)).val)) = 0 := by
  rw [Law.ev, ← sum_fiberwise univ a]
  apply sum_eq_zero
  intro x _
  have he : ∀ y ∈ univ.filter (fun y => a y = x),
      μ.prob y * (f (a y) * (bitValue (b y) - (conditionalMean μ a b (a y)).val)) =
      f x * (μ.prob y * bitValue (b y) - μ.prob y * (conditionalMean μ a b x).val) := by
    intro y hy
    rw [(mem_filter.mp hy).2]
    ring
  rw [sum_congr rfl he, ← mul_sum, sum_sub_distrib, ← sum_mul]
  change f x * (wetMass μ a b x - cellMass μ a x * (conditionalMean μ a b x).val) = 0
  rw [conditional_total, sub_self, mul_zero]

end ConditionalMean

/-! Appendix B, the public price dictionary. For a prior on realizable reply
vectors, choose a forecast plan by induction on the round. Predictions are
quantized but the centered errors use the unrounded conditional means. -/
section OnlineVariance
open Finset
open scoped Classical

variable {T : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def toPrices (T : ℕ) (r : I → Price) (a : Node T → I) : Policy T := r ∘ a

def outcomePath (r : I → Price) (select : Price → I) (q : Policy T)
    (Y : Reply (toPrices T r)) := Y.val (select ∘ q)

def beforeSum (select : Price → I) (q : Policy T) (y : BinarySequence T) (k : ℕ) (i : I) :=
  ∑ j ∈ univ.filter (fun j : Fin T => j.val < k),
    if select (q (entry y j)) = i then bitValue (y j) - (q (entry y j)).val else 0

def energyAt (select : Price → I) (q : Policy T) (y : BinarySequence T) (k : ℕ) :=
  ∑ i, beforeSum select q y k i ^ 2

omit [Fintype I] [DecidableEq I] in
theorem reply_prefix (r : I → Price) (select : Price → I) {q q' : Policy T}
    (t : Fin T) (h : ∀ x : Node T, x.1 < t → q' x = q x) (Y : Reply (toPrices T r)) :
    ∀ i ≤ t, outcomePath r select q' Y i = outcomePath r select q Y i := by
  obtain ⟨y, A, rfl⟩ := Y
  apply opponent_prefix A (P := toPrices T r (select ∘ q')) (Q := toPrices T r (select ∘ q))
  intro x hx
  simp only [toPrices, Function.comp_apply, h x hx]

omit [Fintype I] in
theorem before_same (select : Price → I) {q q' : Policy T} {y y' : BinarySequence T}
    (t : Fin T) (hq : ∀ x : Node T, x.1 < t → q' x = q x)
    (hy : ∀ j < t, y' j = y j) (i : I) :
    beforeSum select q' y' t.val i = beforeSum select q y t.val i := by
  apply sum_congr rfl
  intro j hj
  have h : j < t := (mem_filter.mp hj).2
  rw [hy j h, prefix_entry (t := j) (fun u hu => hy u (hu.trans h)), hq _ h]

def padded (x : Node T) : BinarySequence T := fun j =>
  if h : j < x.1 then x.2 ⟨j.val,h⟩ else false

omit [Fintype I] in
theorem before_padded (select : Price → I) (q : Policy T) (y : BinarySequence T)
    (t : Fin T) (i : I) :
    beforeSum select q (padded (entry y t)) t.val i = beforeSum select q y t.val i := by
  apply before_same select t (fun _ _ => rfl)
  intro j hj
  rw [padded, dif_pos (show j < (entry y t).1 from hj)]
  rfl

omit [Fintype I] in
theorem before_succ (select : Price → I) (q : Policy T) (y : BinarySequence T)
    (t : Fin T) (i : I) :
    beforeSum select q y (t.val+1) i = beforeSum select q y t.val i +
      if select (q (entry y t)) = i then bitValue (y t) - (q (entry y t)).val else 0 := by
  have he : univ.filter (fun j : Fin T => j.val < t.val+1) =
      insert t (univ.filter (fun j : Fin T => j.val < t.val)) := by
    ext j
    simp
    omega
  rw [beforeSum, beforeSum, he, sum_insert (by simp), add_comm]

theorem unit_residual (p : Price) (b : Bool) : (bitValue b - p.val)^2 ≤ 1 := by
  have h₁ := p.property.1
  have h₂ := p.property.2
  unfold bitValue
  split <;> nlinarith

theorem energy_update (select : Price → I) (q : Policy T) (y : BinarySequence T)
    (t : Fin T) :
    energyAt select q y (t.val+1) ≤ energyAt select q y t.val + 1 +
      (2 * beforeSum select q y t.val (select (q (entry y t)))) *
        (bitValue (y t) - (q (entry y t)).val) := by
  let a := select (q (entry y t))
  let e := bitValue (y t) - (q (entry y t)).val
  let b := beforeSum select q y t.val
  have he (i : I) : beforeSum select q y (t.val+1) i ^ 2 =
      b i ^ 2 + (if a = i then e^2 + 2*b a*e else 0) := by
    rw [before_succ]
    change (b i + if a = i then e else 0)^2 = _
    by_cases h : a = i
    · rw [if_pos h, if_pos h, h]
      ring
    · rw [if_neg h, if_neg h, add_zero, add_zero]
  unfold energyAt
  simp only [he, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  have hh : e^2 ≤ 1 := unit_residual _ _
  change (∑ i, b i^2) + (e^2 + 2*b a*e) ≤ (∑ i, b i^2) + 1 + 2*b a*e
  linarith

theorem mean_plan_step (r : I → Price) (select : Price → I)
    (μ : Law (Reply (toPrices T r))) (t : Fin T) (q : Policy T) :
    ∃ q' : Policy T,
      μ.ev (fun Y => energyAt select q' (outcomePath r select q' Y) (t.val+1)) ≤
      μ.ev (fun Y => energyAt select q (outcomePath r select q Y) t.val) + 1 := by
  let y := outcomePath r select q
  let a := fun Y => entry (y Y) t
  let b := fun Y => y Y t
  let e := conditionalMean μ a b
  let q' : Policy T := fun x => if x.1 = t then e x else q x
  let f := fun x => 2 * beforeSum select q (padded x) t.val (select (e x))
  have hq : ∀ x : Node T, x.1 < t → q' x = q x := by
    intro x hx
    exact if_neg hx.ne
  have hs (Y : Reply (toPrices T r)) :
      energyAt select q' (outcomePath r select q' Y) (t.val+1) ≤
      energyAt select q (y Y) t.val + 1 + f (a Y)*(bitValue (b Y) - (e (a Y)).val) := by
    let y' := outcomePath r select q' Y
    have hy : ∀ i ≤ t, y' i = y Y i := reply_prefix r select t hq Y
    have he : q' (entry y' t) = e (a Y) := by
      rw [prefix_entry (t := t) (fun i hi => hy i hi.le)]
      exact if_pos rfl
    have hb := before_same select t hq (fun j hj => hy j hj.le)
    apply (energy_update select q' y' t).trans
    simp only [energyAt, he, hy t le_rfl, hb, f, a, b, before_padded, le_refl]
  refine ⟨q', (ev_mono μ hs).trans_eq ?_⟩
  have hz : μ.ev (fun Y => f (a Y)*(bitValue (b Y) - (e (a Y)).val)) = 0 :=
    conditional_centered μ a b f
  have hc := ev_const μ 1
  unfold Law.ev at hz hc ⊢
  simp only [mul_add, sum_add_distrib, hz, hc, add_zero]
  rfl

theorem mean_plan (r : I → Price) (select : Price → I)
    (μ : Law (Reply (toPrices T r))) {k : ℕ} (h : k ≤ T) :
    ∃ q : Policy T, μ.ev (fun Y => energyAt select q (outcomePath r select q Y) k) ≤ k := by
  induction k with
  | zero =>
    refine ⟨fun _ => zeroPrice, ?_⟩
    simp [energyAt, beforeSum, Law.ev]
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih (by omega)
    obtain ⟨q', hh⟩ := mean_plan_step r select μ ⟨k,h⟩ q
    exact ⟨q', hh.trans (by rw [Nat.cast_succ]; exact add_le_add hq le_rfl)⟩

end OnlineVariance

/-! A deterministic conversion from the centered variance to the actual
exact-price ledger on a fixed public dictionary. -/
section GridError
open Finset Real
open scoped Classical
variable {T K : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem absolute_quadratic {u : ℝ} (hu : 0 < u) (x : ℝ) : |x| ≤ x^2/(2*u) + u/2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  have h := sq_nonneg (|x|-u)
  rw [sub_sq, sq_abs] at h
  linarith

omit [Fintype I] in
theorem centered_bucket (r : I → Price) (hr : Function.Injective r) (select : Price → I)
    (q : Policy T) (y : BinarySequence T) (i : I) :
    bucket y (path (toPrices T r (select ∘ q)) y) (r i) (r i).val =
      beforeSum select q y T i +
      ∑ t, if select (q (entry y t)) = i then (q (entry y t)).val - (r i).val else 0 := by
  have he : univ.filter (fun j : Fin T => j.val < T) = univ :=
    filter_true_of_mem (fun j _ => j.isLt)
  rw [bucket, sum_filter, beforeSum, he, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [path, toPrices, Function.comp_apply, hr.eq_iff]
  split <;> ring

theorem ledger_estimate (r : I → Price) (hr : Function.Injective r) (select : Price → I)
    {δ u : ℝ} (hd : ∀ x : Price, |x.val - (r (select x)).val| ≤ δ) (hu : 0 < u)
    (q : Policy T) (y : BinarySequence T) :
    loss (toPrices T r (select ∘ q)) y ≤
    energyAt select q y T / (2*u) + (Fintype.card I:ℝ) * (u/2) + T*δ := by
  let z := select ∘ q
  have he : loss (toPrices T r (select ∘ q)) y =
      ∑ i, |bucket y (path (toPrices T r (select ∘ q)) y) (r i) (r i).val| := by
    have hc (t : Fin T) : path (toPrices T r (select ∘ q)) y t ∈ univ.image r :=
      mem_image_of_mem r (mem_univ (z (entry y t)))
    rw [loss, error_extend y (path (toPrices T r (select ∘ q)) y) (univ.image r) hc,
      sum_image hr.injOn]
  rw [he]
  calc
    _ ≤ ∑ i, (beforeSum select q y T i ^ 2 / (2*u) + u/2 +
        ∑ t, if select (q (entry y t)) = i then δ else 0) := by
      apply sum_le_sum
      intro i _
      rw [centered_bucket r hr]
      apply (abs_add_le _ _).trans
      refine add_le_add (absolute_quadratic hu _) ((abs_sum_le_sum_abs _ _).trans ?_)
      apply sum_le_sum
      intro t _
      split
      next hi => rw [← hi]; exact hd _
      next => exact abs_zero.le
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul,
        sum_comm (s := univ) (t := (univ : Finset (Fin T)))]
      simp [energyAt]

def meshPrice (hK : 0 < K) (i : Fin (K+1)) : Price :=
  ⟨(i.val:ℝ)/K, by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast (show i.val ≤ K by omega)⟩

def meshIndex (K : ℕ) (x : Price) : Fin (K+1) :=
  ⟨⌊x.val*K⌋₊, by
    have hh : x.val * K ≤ (K:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg K) x.property.2
    have h := Nat.floor_mono hh
    rw [Nat.floor_natCast] at h
    exact Nat.lt_succ_of_le h⟩

theorem mesh_injective (hK : 0 < K) : Function.Injective (meshPrice hK) := by
  intro i j e
  have he : (i.val:ℝ)/K = (j.val:ℝ)/K := congrArg Subtype.val e
  have hd : (i.val:ℝ) = j.val := (div_left_inj' (by positivity : (K:ℝ) ≠ 0)).mp he
  exact Fin.ext (by exact_mod_cast hd)

theorem mesh_error (hK : 0 < K) (x : Price) : |x.val - (meshPrice hK (meshIndex K x)).val| ≤ 1/K := by
  have hx := x.property.1
  have hp : 0 < (K:ℝ) := by positivity
  have hl := Nat.floor_le (show (0:ℝ) ≤ x.val*K by positivity)
  have hu := Nat.lt_floor_add_one (x.val*K)
  simp only [meshPrice, meshIndex]
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr hl)), sub_le_iff_le_add, ← add_div,
      le_div_iff₀ hp]
  linarith

end GridError

/-! A standalone public-grid guarantee. This uses conditional means and finite
minimax from Appendix B, without assuming the sharp request bound. -/
section FiniteUpper
open Finset Real
variable {K T : ℕ} {Y : Type} [Fintype Y]

theorem ev_affine (μ : Law Y) (f : Y → ℝ) (d a b : ℝ) :
    μ.ev (fun y => f y / d + a + b) = μ.ev f / d + a + b := by
  unfold Law.ev
  simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul,
    μ.total, one_mul]

theorem adaptive_mesh (T : ℕ) (hK : 0 < K) {u : ℝ} (hu : 0 < u) :
    V T ≤ (T:ℝ)/(2*u) + ((K:ℝ)+1)*(u/2) + T*(1/(K:ℝ)) := by
  apply adaptive_minimax (toPrices T (meshPrice hK))
  intro μ
  obtain ⟨q, hq⟩ := mean_plan (meshPrice hK) (meshIndex K) μ (le_refl T)
  refine ⟨meshIndex K ∘ q, ?_⟩
  let y := outcomePath (meshPrice hK) (meshIndex K) q
  have he := ev_mono μ (fun Y => ledger_estimate (meshPrice hK) (mesh_injective hK)
    (meshIndex K) (mesh_error hK) hu q (y Y))
  rw [ev_affine, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at he
  exact he.trans (add_le_add (add_le_add (div_le_div_of_nonneg_right hq (by positivity))
    le_rfl) le_rfl)

theorem mesh_scale {x : ℝ} (hx : 1 ≤ x) :
    x^3 / (2*x) + ((⌈x⌉₊:ℝ)+1) * (x/2) + x^3 * (1/(⌈x⌉₊:ℝ)) ≤ 3 * x^2 := by
  have hp : 0 < x := by linarith
  have hl := Nat.le_ceil x
  have hu := Nat.ceil_lt_add_one hp.le
  have he : x^3/(2*x) = x^2/2 := by field_simp; ring
  have h₁ : (⌈x⌉₊:ℝ) + 1 ≤ 3*x := by linarith
  have h₂ : x^3 * (1/(⌈x⌉₊:ℝ)) ≤ x^2 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (hp.trans_le hl)]
    nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg x)]
  rw [he]
  nlinarith only [h₂, mul_le_mul_of_nonneg_right h₁ hp.le]

theorem adaptive_two_thirds (hT : 1 ≤ T) :
    V T ≤ 3 * (T:ℝ)^((2:ℝ)/3) := by
  let x := (T:ℝ)^((1:ℝ)/3)
  have hn : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  have hx : 1 ≤ x := one_le_rpow hn (by norm_num)
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hK : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hp
  have h₃ : x^3 = (T:ℝ) := by
    unfold x
    rw [← rpow_natCast _ 3, ← rpow_mul (by positivity)]
    norm_num
  have h₂ : x^2 = (T:ℝ)^((2:ℝ)/3) := by
    unfold x
    rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]
    norm_num
  have h := mesh_scale hx
  rw [h₃, h₂] at h
  exact (adaptive_mesh T hK hp).trans h

end FiniteUpper

end OneExponent
