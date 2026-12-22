import OneExponent.HeatThreeFifths

/-!
# Unconditional Formalization of `VALLEY_PROOF` (`OneExponent/ValleyLowerHalf.lean`)

Formalizes the explicit valley slide-walk word tree `valleyWord H : Word (2 * H + 1)`
for every `H ≥ 1`, proves the exact closed-form `q = 1` identity
`Z 0 (valleyWord H) = 1 / 2 + (1 / 2) * (2 * H + 1) * Nat.choose (2 * H) H * (4 : ℝ) ^ (- (H : ℤ))`,
deduces the matching asymptotic lower bound `D 0 (2 * H + 1) ≥ c * √(2 * H + 1)`,
and combines it with `heat_pressure_zero_sqrt` to export `q1_exact_sharpness_sqrt`.
-/

noncomputable section

namespace OneExponent
namespace Valley

open Finset
open scoped Classical

/-! ## Section 1: Residual height profiles, peaks, lowering, and the valley word tree -/

structure ValidProf (H : ℕ) (h : ℕ → ℤ) : Prop where
  zero_eq : h 0 = 0
  end_eq : h (2 * H) = 0
  unit_step : ∀ j, j < 2 * H → h (j + 1) - h j = 1 ∨ h (j + 1) - h j = -1
  ge_neg_one : ∀ j, j ≤ 2 * H → -1 ≤ h j

structure IsPeak (H : ℕ) (h : ℕ → ℤ) (i : ℕ) : Prop where
  le_end : i ≤ 2 * H
  nonneg : 0 ≤ h i
  left_down : 0 < i → h (i - 1) = h i - 1
  right_down : i < 2 * H → h (i + 1) = h i - 1

def initProf (H : ℕ) (j : ℕ) : ℤ :=
  min (j : ℤ) ((2 * H : ℤ) - j)

theorem initProf_valid (H : ℕ) : ValidProf H (initProf H) where
  zero_eq := by simp [initProf]
  end_eq := by simp [initProf]
  unit_step j hj := by
    unfold initProf
    omega
  ge_neg_one j hj := by
    unfold initProf
    omega

theorem initProf_peak (H : ℕ) : IsPeak H (initProf H) H where
  le_end := by omega
  nonneg := by unfold initProf; omega
  left_down hi := by unfold initProf; omega
  right_down hi := by unfold initProf; omega

theorem ValidProf.parity {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) :
    ∀ j, j ≤ 2 * H → (h j - (j : ℤ)) % 2 = 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [hv.zero_eq]
  | succ k ih =>
    intro hk
    have hk' : k < 2 * H := by omega
    have hstep := hv.unit_step k hk'
    have hih := ih (by omega)
    omega

theorem ValidProf.lipschitz {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) :
    ∀ a b, a ≤ b → b ≤ 2 * H → |h b - h a| ≤ (b - a : ℤ) := by
  intro a b hab hb
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    simp
  | succ k ih =>
    by_cases hle : a ≤ k
    · have hstep := hv.unit_step k (by omega)
      have hih := ih hle (by omega)
      have h1 : |h (k + 1) - h k| = 1 := by
        rcases hstep with hs | hs <;> simp [hs]
      have htri : |h (k + 1) - h a| ≤ |h (k + 1) - h k| + |h k - h a| := by
        simpa [sub_add_sub_cancel] using abs_add_le (h (k + 1) - h k) (h k - h a)
      omega
    · have : a = k + 1 := by omega
      subst this
      simp

theorem ValidProf.abs_sub_le {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h)
    {a b : ℕ} (ha : a ≤ 2 * H) (hb : b ≤ 2 * H) :
    |h a - h b| ≤ |(a : ℤ) - (b : ℤ)| := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (h a) (h b), abs_sub_comm (a : ℤ) (b : ℤ),
      abs_of_nonneg (by omega : (0 : ℤ) ≤ (b : ℤ) - (a : ℤ))]
    exact hv.lipschitz a b hab hb
  · rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ))]
    exact hv.lipschitz b a hba ha

theorem ValidProf.even_nonneg {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h)
    {j : ℕ} (hj : j ≤ 2 * H) (heven : j % 2 = 0) : 0 ≤ h j := by
  have hp := hv.parity j hj
  have hg := hv.ge_neg_one j hj
  omega

def lowerProf (h : ℕ → ℤ) (i : ℕ) : ℕ → ℤ :=
  fun j => if j = i then h i - 2 else h j

theorem lowerProf_valid {H : ℕ} {h : ℕ → ℤ} {i : ℕ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) :
    ValidProf H (lowerProf h i) := by
  have hle := hp.le_end
  have hi0 : 0 < i := by
    by_contra hc
    have : i = 0 := by omega
    subst this
    linarith [hv.zero_eq]
  have hi2 : i < 2 * H := by
    by_contra hc
    have : i = 2 * H := by omega
    subst this
    linarith [hv.end_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [lowerProf, show 0 ≠ i by omega, hv.zero_eq]
  · simp [lowerProf, show 2 * H ≠ i by omega, hv.end_eq]
  · intro j hj
    unfold lowerProf
    by_cases h1 : j = i
    · subst h1
      have hr := hp.right_down hi2
      simp [show j + 1 ≠ j by omega]
      left; omega
    · by_cases h2 : j + 1 = i
      · have hl := hp.left_down hi0
        have hj' : j = i - 1 := by omega
        simp [h1, h2, hj', hl]
        right; omega
      · simp [h1, h2]
        exact hv.unit_step j hj
  · intro j hj
    unfold lowerProf
    split_ifs with hji
    · subst hji; omega
    · exact hv.ge_neg_one j hj

def pot (H : ℕ) (h : ℕ → ℤ) : ℕ :=
  ∑ j ∈ Finset.range (2 * H + 1), (h j + 1).toNat

theorem pot_lowerProf {H : ℕ} {h : ℕ → ℤ} {i : ℕ}
    (hi : i ≤ 2 * H) (hpos : 0 < h i) :
    pot H (lowerProf h i) + 2 = pot H h := by
  unfold pot
  have hmem : i ∈ Finset.range (2 * H + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun j => (h j + 1).toNat) hmem]
  have hsum :
      ∑ j ∈ (Finset.range (2 * H + 1)).erase i, (lowerProf h i j + 1).toNat =
      ∑ j ∈ (Finset.range (2 * H + 1)).erase i, (h j + 1).toNat := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [lowerProf, hne]
  rw [hsum]
  simp only [lowerProf, if_true]
  omega

def climbRight (H : ℕ) (h : ℕ → ℤ) (k : ℕ) : ℕ :=
  if hk : k < 2 * H then
    if h (k + 1) = h k + 1 then climbRight H h (k + 1) else k
  else k
termination_by 2 * H - k

def climbLeft (h : ℕ → ℤ) (k : ℕ) : ℕ :=
  if hk : 0 < k then
    if h (k - 1) = h k + 1 then climbLeft h (k - 1) else k
  else k
termination_by k

theorem climbRight_spec {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) :
    ∀ k, k ≤ 2 * H →
      k ≤ climbRight H h k ∧
      climbRight H h k ≤ 2 * H ∧
      (∀ j, k ≤ j → j < climbRight H h k → h (j + 1) = h j + 1) ∧
      (climbRight H h k < 2 * H → h (climbRight H h k + 1) = h (climbRight H h k) - 1) := by
  intro k hk
  induction hdiff : 2 * H - k generalizing k with
  | zero =>
    have hkeq : k = 2 * H := by omega
    subst hkeq
    rw [climbRight]
    simp only [lt_self_iff_false, ↓reduceDIte]
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · intro j h1 h2; omega
    · intro hlt; exact hlt.elim
  | succ d ih =>
    have hklt : k < 2 * H := by omega
    rw [climbRight]
    simp only [hklt, ↓reduceDIte]
    split_ifs with hup
    · obtain ⟨h1, h2, h3, h4⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨by omega, h2, ?_, h4⟩
      intro j hkj hjr
      by_cases hjk : j = k
      · subst hjk; exact hup
      · exact h3 j (by omega) hjr
    · refine ⟨le_rfl, hk, ?_, ?_⟩
      · intro j h1 h2; omega
      · intro _
        rcases hv.unit_step k hklt with hs | hs
        · exfalso; apply hup; omega
        · omega

theorem climbLeft_spec {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) :
    ∀ k, k ≤ 2 * H →
      climbLeft h k ≤ k ∧
      (∀ j, climbLeft h k < j → j ≤ k → h (j - 1) = h j + 1) ∧
      (0 < climbLeft h k → h (climbLeft h k - 1) = h (climbLeft h k) - 1) := by
  intro k hk
  induction k with
  | zero =>
    rw [climbLeft]
    simp only [lt_self_iff_false, ↓reduceDIte]
    refine ⟨le_rfl, ?_, ?_⟩
    · intro j h1 h2; omega
    · intro hlt; exact hlt.elim
  | succ k ih =>
    rw [climbLeft]
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    split_ifs with hup
    · obtain ⟨h1, h2, h3⟩ := ih (by omega)
      refine ⟨by omega, ?_, h3⟩
      intro j hlj hjk
      by_cases hje : j = k + 1
      · subst hje; simpa using hup
      · exact h2 j hlj (by omega)
    · refine ⟨le_rfl, ?_, ?_⟩
      · intro j h1 h2; omega
      · intro _
        simp only [Nat.add_sub_cancel]
        rcases hv.unit_step k (by omega) with hs | hs
        · omega
        · exfalso; apply hup; omega

theorem climbRight_lowerProf_peak {H : ℕ} {h : ℕ → ℤ} {i : ℕ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) :
    i < climbRight H (lowerProf h i) i ∧
    IsPeak H (lowerProf h i) (climbRight H (lowerProf h i) i) := by
  have hle_i := hp.le_end
  have hi2 : i < 2 * H := by
    by_contra hc
    have : i = 2 * H := by omega
    subst this; linarith [hv.end_eq]
  have hv' := lowerProf_valid hv hp hpos
  have hstep0 : lowerProf h i (i + 1) = lowerProf h i i + 1 := by
    have hr := hp.right_down hi2
    simp only [lowerProf, if_true, show i + 1 ≠ i by omega, if_false]
    omega
  obtain ⟨hle, hend, hasc, hdown⟩ := climbRight_spec hv' i hle_i
  have hgt : i < climbRight H (lowerProf h i) i := by
    by_contra hc
    have heq : climbRight H (lowerProf h i) i = i := by omega
    have hd := hdown (by omega)
    rw [heq] at hd
    omega
  refine ⟨hgt, ⟨hend, ?_, ?_, hdown⟩⟩
  · have hstep_prev := hasc (climbRight H (lowerProf h i) i - 1) (by omega) (by omega)
    have hge := hv'.ge_neg_one (climbRight H (lowerProf h i) i - 1) (by omega)
    have hsub : climbRight H (lowerProf h i) i - 1 + 1 = climbRight H (lowerProf h i) i := by omega
    rw [hsub] at hstep_prev
    omega
  · intro _
    have hstep_prev := hasc (climbRight H (lowerProf h i) i - 1) (by omega) (by omega)
    have hsub : climbRight H (lowerProf h i) i - 1 + 1 = climbRight H (lowerProf h i) i := by omega
    rw [hsub] at hstep_prev
    omega

theorem climbLeft_lowerProf_peak {H : ℕ} {h : ℕ → ℤ} {i : ℕ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) :
    climbLeft (lowerProf h i) i < i ∧
    IsPeak H (lowerProf h i) (climbLeft (lowerProf h i) i) := by
  have hle_i := hp.le_end
  have hi0 : 0 < i := by
    by_contra hc
    have : i = 0 := by omega
    subst this; linarith [hv.zero_eq]
  have hv' := lowerProf_valid hv hp hpos
  have hstep0 : lowerProf h i (i - 1) = lowerProf h i i + 1 := by
    have hl := hp.left_down hi0
    simp only [lowerProf, if_true, show i - 1 ≠ i by omega, if_false]
    omega
  obtain ⟨hle, hasc, hdown⟩ := climbLeft_spec hv' i hle_i
  have hlt : climbLeft (lowerProf h i) i < i := by
    by_contra hc
    have heq : climbLeft (lowerProf h i) i = i := by omega
    have hd := hdown (by omega)
    rw [heq] at hd
    omega
  refine ⟨hlt, ⟨by omega, ?_, hdown, ?_⟩⟩
  · have hstep_next := hasc (climbLeft (lowerProf h i) i + 1) (by omega) (by omega)
    have hge := hv'.ge_neg_one (climbLeft (lowerProf h i) i + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep_next
    omega
  · intro _
    have hstep_next := hasc (climbLeft (lowerProf h i) i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hstep_next
    omega

/-- Explicit finite valley slide-walk word tree starting from profile `h` and peak `i`. -/
def valleyWordOf (H : ℕ) (h : ℕ → ℤ) (i : ℕ) : Word (2 * H + 1) :=
  if hi : i ≤ 2 * H then
    if hpos : 0 < h i then
      let h' := lowerProf h i
      .emit ⟨i, by omega⟩
        (.mix halfPrice
          (valleyWordOf H h' (climbLeft h' i))
          (valleyWordOf H h' (climbRight H h' i)))
    else
      .emit ⟨i, by omega⟩ .stop
  else .stop
termination_by pot H h
decreasing_by
  all_goals
    have hdec := pot_lowerProf hi hpos
    omega

/-- The explicit valley slide-walk word tree `T_H` on alphabet `Fin (2 * H + 1)`. -/
def valleyWord (H : ℕ) : Word (2 * H + 1) :=
  valleyWordOf H (initProf H) H

theorem valleyWordOf_zero {H : ℕ} {h : ℕ → ℤ} {i : ℕ}
    (hi : i ≤ 2 * H) (hz : h i = 0) :
    valleyWordOf H h i = .emit ⟨i, by omega⟩ .stop := by
  rw [valleyWordOf]
  simp [hi, hz]

theorem valleyWordOf_pos {H : ℕ} {h : ℕ → ℤ} {i : ℕ}
    (hi : i ≤ 2 * H) (hpos : 0 < h i) :
    valleyWordOf H h i =
      .emit ⟨i, by omega⟩
        (.mix halfPrice
          (valleyWordOf H (lowerProf h i) (climbLeft (lowerProf h i) i))
          (valleyWordOf H (lowerProf h i) (climbRight H (lowerProf h i) i))) := by
  rw [valleyWordOf]
  simp [hi, hpos]

/-! ## Section 2: Auxiliary height walks `walkR` / `walkL` and closed-form initial potential -/

def walkR (H : ℕ) (h : ℕ → ℤ) (k : ℕ) (y : ℤ) : ℝ :=
  if y ≤ 0 then 1
  else if h k < y then 0
  else if hk : k < 2 * H then
    (walkR H h (k + 1) (y - 1) + walkR H h (k + 1) (y + 1)) / 2
  else 0
termination_by 2 * H - k

def walkL (h : ℕ → ℤ) (k : ℕ) (y : ℤ) : ℝ :=
  if y ≤ 0 then 1
  else if h k < y then 0
  else if hk : 0 < k then
    (walkL h (k - 1) (y - 1) + walkL h (k - 1) (y + 1)) / 2
  else 0
termination_by k

def revProf (H : ℕ) (h : ℕ → ℤ) (j : ℕ) : ℤ :=
  h (2 * H - j)

theorem revProf_valid {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) :
    ValidProf H (revProf H h) where
  zero_eq := by simp [revProf, hv.end_eq]
  end_eq := by simp [revProf, hv.zero_eq]
  unit_step j hj := by
    unfold revProf
    have hstep := hv.unit_step (2 * H - (j + 1)) (by omega)
    have heq : 2 * H - (j + 1) + 1 = 2 * H - j := by omega
    rw [heq] at hstep
    omega
  ge_neg_one j hj := hv.ge_neg_one (2 * H - j) (by omega)

theorem revProf_peak {H : ℕ} {h : ℕ → ℤ} {i : ℕ}
    (hp : IsPeak H h i) : IsPeak H (revProf H h) (2 * H - i) where
  le_end := by omega
  nonneg := by
    unfold revProf
    have hle := hp.le_end
    have heq : 2 * H - (2 * H - i) = i := by omega
    rw [heq]; exact hp.nonneg
  left_down hlt := by
    unfold revProf
    have hle := hp.le_end
    have heq1 : 2 * H - (2 * H - i - 1) = i + 1 := by omega
    have heq2 : 2 * H - (2 * H - i) = i := by omega
    rw [heq1, heq2]
    exact hp.right_down (by omega)
  right_down hlt := by
    unfold revProf
    have hle := hp.le_end
    have heq1 : 2 * H - (2 * H - i + 1) = i - 1 := by omega
    have heq2 : 2 * H - (2 * H - i) = i := by omega
    rw [heq1, heq2]
    exact hp.left_down (by omega)

theorem walkL_eq_walkR_revProf (H : ℕ) (h : ℕ → ℤ) :
    ∀ k ≤ 2 * H, ∀ y, walkL h k y = walkR H (revProf H h) (2 * H - k) y := by
  intro k hk
  induction k with
  | zero =>
    intro y
    rw [walkL, walkR]
    simp [revProf]
  | succ k ih =>
    intro y
    rw [walkL, walkR]
    have hlt : 2 * H - (k + 1) < 2 * H := by omega
    have heq1 : 2 * H - (2 * H - (k + 1)) = k + 1 := by omega
    have heq2 : 2 * H - (k + 1) + 1 = 2 * H - k := by omega
    simp only [Nat.succ_pos, ↓reduceDIte, hlt, Nat.add_sub_cancel, revProf, heq1, heq2]
    split_ifs
    · rfl
    · rfl
    · rw [ih (by omega) (y - 1), ih (by omega) (y + 1)]

/-- Unabsorbed survival probability of a simple symmetric random walk starting at height `y + 1`
    for `t` steps (absorbing at height `0`). -/
def survWalk : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, 0 => survWalk t 1 / 2
  | t + 1, y + 1 => (survWalk t y + survWalk t (y + 2)) / 2

theorem survWalk_of_le (t y : ℕ) (h : t ≤ y) : survWalk t y = 1 := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
    cases y with
    | zero => omega
    | succ y =>
      simp only [survWalk, ih y (by omega), ih (y + 2) (by omega)]
      norm_num

/-- Exact combinatorial count of length-`t` paths from `y + 1` staying `> 0`. -/
def survCount (t y : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1),
    if t ≤ 2 * j + y + 1 ∧ 2 * j ≤ t + y then Nat.choose t j else 0

theorem survCount_zero (y : ℕ) : survCount 0 y = 1 := by
  simp [survCount]

theorem survCount_succ_zero (t : ℕ) :
    survCount (t + 1) 0 = survCount t 1 := by
  unfold survCount
  have h1 :
      ∑ j ∈ Finset.range (t + 2),
        (if t + 1 ≤ 2 * j + 0 + 1 ∧ 2 * j ≤ t + 1 + 0 then Nat.choose (t + 1) j else 0) =
      ∑ j ∈ Finset.range (t + 1),
        (if t ≤ 2 * j ∧ 2 * j ≤ t + 1 then Nat.choose t j else 0) +
      ∑ j ∈ Finset.range (t + 1),
        (if t ≤ 2 * (j + 1) ∧ 2 * (j + 1) ≤ t + 1 then Nat.choose t j else 0) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, mul_zero, add_zero, zero_le, and_true]
    have h0 : (if t + 1 ≤ 1 then 1 else 0) =
        (if t ≤ 0 ∧ 0 ≤ t + 1 then Nat.choose t 0 else 0) := by
      by_cases ht : t = 0 <;> simp [ht]
    rw [h0]
    have hsplit :
        ∑ k ∈ Finset.range (t + 1),
          (if t + 1 ≤ 2 * (k + 1) + 0 + 1 ∧ 2 * (k + 1) ≤ t + 1 + 0
            then Nat.choose (t + 1) (k + 1) else 0) =
        ∑ k ∈ Finset.range (t + 1),
          ((if t ≤ 2 * (k + 1) ∧ 2 * (k + 1) ≤ t + 1 then Nat.choose t k else 0) +
           (if t ≤ 2 * (k + 1) ∧ 2 * (k + 1) ≤ t + 1 then Nat.choose t (k + 1) else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      have hcond : (t + 1 ≤ 2 * (k + 1) + 0 + 1 ∧ 2 * (k + 1) ≤ t + 1 + 0) ↔
          (t ≤ 2 * (k + 1) ∧ 2 * (k + 1) ≤ t + 1) := by omega
      simp only [hcond, Nat.choose_succ_succ, Nat.succ_eq_add_one]
      split_ifs <;> omega
    rw [hsplit, Finset.sum_add_distrib]
    have hshift :
        (∑ k ∈ Finset.range (t + 1),
          if t ≤ 2 * (k + 1) ∧ 2 * (k + 1) ≤ t + 1 then Nat.choose t (k + 1) else 0) +
        (if t ≤ 0 ∧ 0 ≤ t + 1 then Nat.choose t 0 else 0) =
        ∑ j ∈ Finset.range (t + 1),
          if t ≤ 2 * j ∧ 2 * j ≤ t + 1 then Nat.choose t j else 0 := by
      have htop : (if t ≤ 2 * (t + 1) ∧ 2 * (t + 1) ≤ t + 1 then Nat.choose t (t + 1) else 0) = 0 := by
        simp [Nat.choose_eq_zero_of_lt]
      have hr :
          ∑ j ∈ Finset.range (t + 2),
            (if t ≤ 2 * j ∧ 2 * j ≤ t + 1 then Nat.choose t j else 0) =
          ∑ j ∈ Finset.range (t + 1),
            (if t ≤ 2 * j ∧ 2 * j ≤ t + 1 then Nat.choose t j else 0) := by
        rw [Finset.sum_range_succ, htop, add_zero]
      rw [← hr]
      simpa using (Finset.sum_range_succ'
        (fun j => if t ≤ 2 * j ∧ 2 * j ≤ t + 1 then Nat.choose t j else 0) (t + 1)).symm
    omega
  rw [h1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : t ≤ 2 * j ∧ 2 * j ≤ t + 1 <;>
  by_cases hb : t ≤ 2 * (j + 1) ∧ 2 * (j + 1) ≤ t + 1 <;>
  by_cases hc : t ≤ 2 * j + 1 + 1 ∧ 2 * j ≤ t + 1 <;>
  simp [ha, hb, hc] <;> omega

theorem survCount_succ_succ (t y : ℕ) :
    survCount (t + 1) (y + 1) = survCount t y + survCount t (y + 2) := by
  unfold survCount
  have h1 :
      ∑ j ∈ Finset.range (t + 2),
        (if t + 1 ≤ 2 * j + (y + 1) + 1 ∧ 2 * j ≤ t + 1 + (y + 1)
          then Nat.choose (t + 1) j else 0) =
      ∑ j ∈ Finset.range (t + 1),
        (if t ≤ 2 * j + y + 1 ∧ 2 * j ≤ t + y + 2 then Nat.choose t j else 0) +
      ∑ j ∈ Finset.range (t + 1),
        (if t ≤ 2 * j + y + 3 ∧ 2 * j ≤ t + y then Nat.choose t j else 0) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, mul_zero, zero_add]
    have h0 :
        (if t + 1 ≤ y + 1 + 1 ∧ 0 ≤ t + 1 + (y + 1) then 1 else 0) =
        (if t ≤ 2 * 0 + y + 1 ∧ 2 * 0 ≤ t + y + 2 then Nat.choose t 0 else 0) := by
      have : (t + 1 ≤ y + 1 + 1 ∧ 0 ≤ t + 1 + (y + 1)) ↔
          (t ≤ 2 * 0 + y + 1 ∧ 2 * 0 ≤ t + y + 2) := by omega
      simp [this]
    rw [h0]
    have hsplit :
        ∑ k ∈ Finset.range (t + 1),
          (if t + 1 ≤ 2 * (k + 1) + (y + 1) + 1 ∧ 2 * (k + 1) ≤ t + 1 + (y + 1)
            then Nat.choose (t + 1) (k + 1) else 0) =
        ∑ k ∈ Finset.range (t + 1),
          ((if t ≤ 2 * k + y + 3 ∧ 2 * k ≤ t + y then Nat.choose t k else 0) +
           (if t ≤ 2 * (k + 1) + y + 1 ∧ 2 * (k + 1) ≤ t + y + 2 then Nat.choose t (k + 1) else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      have hca : (t + 1 ≤ 2 * (k + 1) + (y + 1) + 1 ∧ 2 * (k + 1) ≤ t + 1 + (y + 1)) ↔
          (t ≤ 2 * k + y + 3 ∧ 2 * k ≤ t + y) := by omega
      have hcb : (t + 1 ≤ 2 * (k + 1) + (y + 1) + 1 ∧ 2 * (k + 1) ≤ t + 1 + (y + 1)) ↔
          (t ≤ 2 * (k + 1) + y + 1 ∧ 2 * (k + 1) ≤ t + y + 2) := by omega
      simp only [Nat.choose_succ_succ]
      by_cases hcond : t + 1 ≤ 2 * (k + 1) + (y + 1) + 1 ∧ 2 * (k + 1) ≤ t + 1 + (y + 1)
      · rw [if_pos hcond, if_pos (hca.mp hcond), if_pos (hcb.mp hcond)]
      · rw [if_neg hcond, if_neg (fun h => hcond (hca.mpr h)), if_neg (fun h => hcond (hcb.mpr h))]
    rw [hsplit, Finset.sum_add_distrib]
    have hshift :
        (∑ k ∈ Finset.range (t + 1),
          if t ≤ 2 * (k + 1) + y + 1 ∧ 2 * (k + 1) ≤ t + y + 2 then Nat.choose t (k + 1) else 0) +
        (if t ≤ 2 * 0 + y + 1 ∧ 2 * 0 ≤ t + y + 2 then Nat.choose t 0 else 0) =
        ∑ j ∈ Finset.range (t + 1),
          if t ≤ 2 * j + y + 1 ∧ 2 * j ≤ t + y + 2 then Nat.choose t j else 0 := by
      have htop :
          (if t ≤ 2 * (t + 1) + y + 1 ∧ 2 * (t + 1) ≤ t + y + 2 then Nat.choose t (t + 1) else 0) = 0 := by
        simp [Nat.choose_eq_zero_of_lt]
      have hr :
          ∑ j ∈ Finset.range (t + 2),
            (if t ≤ 2 * j + y + 1 ∧ 2 * j ≤ t + y + 2 then Nat.choose t j else 0) =
          ∑ j ∈ Finset.range (t + 1),
            (if t ≤ 2 * j + y + 1 ∧ 2 * j ≤ t + y + 2 then Nat.choose t j else 0) := by
        rw [Finset.sum_range_succ, htop, add_zero]
      rw [← hr]
      exact (Finset.sum_range_succ'
        (fun j => if t ≤ 2 * j + y + 1 ∧ 2 * j ≤ t + y + 2 then Nat.choose t j else 0) (t + 1)).symm
    omega
  rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ha : t ≤ 2 * j + y + 1 ∧ 2 * j ≤ t + y + 2 <;>
  by_cases hb : t ≤ 2 * j + y + 3 ∧ 2 * j ≤ t + y <;>
  by_cases hc : t ≤ 2 * j + y + 1 ∧ 2 * j ≤ t + y <;>
  by_cases hd : t ≤ 2 * j + (y + 2) + 1 ∧ 2 * j ≤ t + (y + 2) <;>
  simp [ha, hb, hc, hd] <;> omega

theorem survWalk_eq_survCount (t y : ℕ) :
    survWalk t y = (survCount t y : ℝ) / (2 : ℝ) ^ t := by
  induction t generalizing y with
  | zero => simp [survWalk, survCount_zero]
  | succ t ih =>
    cases y with
    | zero =>
      simp only [survWalk, ih 1, survCount_succ_zero, pow_succ]
      ring
    | succ y =>
      simp only [survWalk, ih y, ih (y + 2), survCount_succ_succ, Nat.cast_add, pow_succ]
      ring

def centralBinomProb (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k

theorem survWalk_odd_zero (m : ℕ) (hm : 1 ≤ m) :
    survWalk (2 * m - 1) 0 = centralBinomProb m := by
  rw [survWalk_eq_survCount]
  have hcount : survCount (2 * m - 1) 0 = Nat.choose (2 * m - 1) (m - 1) := by
    unfold survCount
    rw [Finset.sum_eq_single (m - 1)]
    · simp only [add_zero]
      rw [if_pos (by omega)]
    · intro j _ hne
      rw [if_neg (by omega)]
    · intro hmem
      exfalso; apply hmem; exact Finset.mem_range.mpr (by omega)
  rw [hcount]
  unfold centralBinomProb
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  have hch : Nat.choose (2 * m) m = 2 * Nat.choose (2 * m - 1) (m - 1) := by
    have hsym : Nat.choose (2 * m - 1) m = Nat.choose (2 * m - 1) (m - 1) := by
      have := Nat.choose_symm (show m ≤ 2 * m - 1 by omega)
      have hsub : 2 * m - 1 - m = m - 1 := by omega
      rw [hsub] at this
      exact this.symm
    have hstep := Nat.choose_succ_succ (2 * m - 1) (m - 1)
    have hm1 : m - 1 + 1 = m := by omega
    simp only [Nat.succ_eq_add_one] at hstep
    rw [← h2m, hm1, hsym] at hstep
    omega
  rw [hch]
  have hpow : (4 : ℝ) ^ m = 2 * (2 : ℝ) ^ (2 * m - 1) := by
    have h42 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [h42]
    conv_lhs => rw [h2m]
    rw [pow_succ]
    ring
  rw [hpow]
  push_cast
  ring

theorem walkR_initProf_eq_one_sub_survWalk (H : ℕ) :
    ∀ k ≤ 2 * H, ∀ y : ℕ, 0 < y → (y : ℤ) ≤ initProf H k →
      walkR H (initProf H) k y = 1 - survWalk (2 * H - k) (y - 1) := by
  intro k hk
  induction hdiff : 2 * H - k generalizing k with
  | zero =>
    intro y hy hyh
    have hkeq : k = 2 * H := by omega
    subst hkeq
    unfold initProf at hyh
    omega
  | succ d ih =>
    intro y hy hyh
    have hklt : k < 2 * H := by omega
    rw [walkR]
    have hypos : ¬ ((y : ℤ) ≤ 0) := by omega
    have hyle : ¬ (initProf H k < (y : ℤ)) := by omega
    simp only [hypos, hyle, hklt, ↓reduceIte, ↓reduceDIte]
    cases y with
    | zero => omega
    | succ y0 =>
      cases y0 with
      | zero =>
        have hleft : walkR H (initProf H) (k + 1) (((1 : ℕ) : ℤ) - 1) = 1 := by
          rw [walkR]; simp
        have hright : walkR H (initProf H) (k + 1) (((1 : ℕ) : ℤ) + 1) =
            1 - survWalk d 1 := by
          by_cases h2 : (2 : ℤ) ≤ initProf H (k + 1)
          · have := ih (k + 1) (by omega) (by omega) 2 (by omega) h2
            simpa using this
          · have hdle : d ≤ 1 := by
              unfold initProf at hyh h2
              omega
            rw [walkR]
            have hlt : initProf H (k + 1) < (2 : ℤ) := by omega
            have hnpos : ¬ ((2 : ℤ) ≤ 0) := by omega
            have hval : (((1 : ℕ) : ℤ) + 1) = (2 : ℤ) := by norm_num
            rw [hval, if_neg hnpos, if_pos hlt, survWalk_of_le d 1 hdle, sub_self]
        rw [hleft, hright]
        simp only [Nat.sub_self, survWalk]
        ring
      | succ y1 =>
        have hle1 : ((y1 + 1 : ℕ) : ℤ) ≤ initProf H (k + 1) := by
          unfold initProf at hyh ⊢; omega
        have hleft := ih (k + 1) (by omega) (by omega) (y1 + 1) (by omega) hle1
        have hright : walkR H (initProf H) (k + 1) (((y1 + 2 : ℕ) : ℤ) + 1) =
            1 - survWalk d (y1 + 2) := by
          by_cases h2 : ((y1 + 3 : ℕ) : ℤ) ≤ initProf H (k + 1)
          · have := ih (k + 1) (by omega) (by omega) (y1 + 3) (by omega) h2
            simpa [Nat.cast_add, add_assoc] using this
          · have hdle : d ≤ y1 + 2 := by
              unfold initProf at hyh h2
              omega
            rw [walkR]
            have hnpos : ¬ ((((y1 + 2 : ℕ) : ℤ) + 1) ≤ 0) := by omega
            have hlt : initProf H (k + 1) < (((y1 + 2 : ℕ) : ℤ) + 1) := by omega
            rw [if_neg hnpos, if_pos hlt, survWalk_of_le d (y1 + 2) hdle, sub_self]
        have hsub1 : (((y1 + 2 : ℕ) : ℤ) - 1) = ((y1 + 1 : ℕ) : ℤ) := by omega
        rw [hsub1, hleft, hright]
        simp only [Nat.add_sub_cancel, survWalk]
        ring

def completedRuns (H : ℕ) (h : ℕ → ℤ) : ℝ :=
  (∑ r ∈ Finset.range H, walkR H h (2 * r + 1) 1) / 2

def valleyPot (H : ℕ) (h : ℕ → ℤ) : ℝ :=
  (H : ℝ) / 2 - completedRuns H h

theorem centralBinomProb_succ (k : ℕ) :
    (2 * k + 2 : ℝ) * centralBinomProb (k + 1) = (2 * k + 1 : ℝ) * centralBinomProb k := by
  unfold centralBinomProb
  have hch : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k := by
    have h1 := Nat.succ_mul_choose_eq (2 * k) k
    have h2 := Nat.choose_succ_succ (2 * k + 1) k
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have := Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)
      have hsub : 2 * k + 1 - (k + 1) = k := by omega
      rw [hsub] at this
      exact this.symm
    have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
    simp only [Nat.succ_eq_add_one] at h1 h2
    rw [h2k, h2, hsym]
    have h1' : (k + 1) * Nat.choose (2 * k + 1) k = (2 * k + 1) * Nat.choose (2 * k) k := by
      rw [← hsym]; linarith
    linarith
  have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast hch
  rw [pow_succ]
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h4]
  push_cast at hchR ⊢
  calc (2 * (k : ℝ) + 2) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * (4 : ℝ) ^ k
      = 2 * (((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) * (4 : ℝ) ^ k := by ring
    _ = 2 * (2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ)) * (4 : ℝ) ^ k := by rw [hchR]
    _ = (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) * ((4 : ℝ) ^ k * 4) := by ring

theorem sum_centralBinomProb (H : ℕ) :
    ∑ k ∈ Finset.range H, centralBinomProb (k + 1) =
      (2 * H + 1 : ℝ) * centralBinomProb H - 1 := by
  induction H with
  | zero => simp [centralBinomProb]
  | succ H ih =>
    rw [Finset.sum_range_succ, ih]
    have hrec := centralBinomProb_succ H
    push_cast
    linarith

theorem valleyPot_initProf (H : ℕ) :
    valleyPot H (initProf H) = ((2 * H + 1 : ℝ) * centralBinomProb H - 1) / 2 := by
  unfold valleyPot completedRuns
  have hsum :
      ∑ r ∈ Finset.range H, walkR H (initProf H) (2 * r + 1) 1 =
      ∑ r ∈ Finset.range H, (1 - centralBinomProb (H - r)) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrH : r < H := Finset.mem_range.mp hr
    have hle : (1 : ℤ) ≤ initProf H (2 * r + 1) := by
      unfold initProf; omega
    have hw := walkR_initProf_eq_one_sub_survWalk H (2 * r + 1) (by omega) 1 (by omega) hle
    have hsub : 2 * H - (2 * r + 1) = 2 * (H - r) - 1 := by omega
    simp only [Nat.cast_one, Nat.sub_self] at hw
    rw [hw, hsub, survWalk_odd_zero (H - r) (by omega)]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hrev :
      ∑ r ∈ Finset.range H, centralBinomProb (H - r) =
      ∑ k ∈ Finset.range H, centralBinomProb (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => centralBinomProb (k + 1)) H]
    apply Finset.sum_congr rfl
    intro r hr
    have hrH : r < H := Finset.mem_range.mp hr
    congr 1
    omega
  rw [hrev, sum_centralBinomProb]
  ring

theorem centralBinomProb_sq_lower (H : ℕ) (hH : 1 ≤ H) :
    (1 : ℝ) ≤ 4 * (H : ℝ) * (centralBinomProb H) ^ 2 := by
  induction H, hH using Nat.le_induction with
  | base =>
    unfold centralBinomProb
    norm_num [Nat.choose]
  | succ k hk ih =>
    have hrec := centralBinomProb_succ k
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h2k2 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by linarith
    have hnext : centralBinomProb (k + 1) = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * centralBinomProb k := by
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff h2k2.ne']
      linarith
    rw [hnext, Nat.cast_add, Nat.cast_one]
    have hratio : 4 * ((k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * centralBinomProb k) ^ 2 =
        ((2 * (k : ℝ) + 1) ^ 2 / (4 * (k : ℝ) * ((k : ℝ) + 1))) *
          (4 * (k : ℝ) * (centralBinomProb k) ^ 2) := by
      field_simp [hkpos.ne', h2k2.ne']
      ring
    rw [hratio]
    have hge1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * (k : ℝ) * ((k : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith

theorem centralBinomProb_lower (H : ℕ) (hH : 1 ≤ H) :
    1 / (2 * Real.sqrt (H : ℝ)) ≤ centralBinomProb H := by
  have hsq := centralBinomProb_sq_lower H hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hnonneg : 0 ≤ centralBinomProb H := by
    unfold centralBinomProb; positivity
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 : ℝ) ≤ (centralBinomProb H * (2 * Real.sqrt (H : ℝ))) ^ 2 := by
    have : (centralBinomProb H * (2 * Real.sqrt (H : ℝ))) ^ 2 =
        4 * (H : ℝ) * (centralBinomProb H) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hHpos.le]
      ring
    linarith
  nlinarith [mul_nonneg hnonneg (show (0 : ℝ) ≤ 2 * Real.sqrt (H : ℝ) by positivity)]


/-! ## Section 3: Directional probabilities (`up` = `walkR`, `down` = `walkL`) -/

section Directional

theorem IsPeak.pos_gt_zero {H : ℕ} {h : ℕ → ℤ} {i : ℕ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) : 0 < i := by
  by_contra hc
  have h0 : i = 0 := by omega
  subst h0
  linarith [hv.zero_eq]

theorem IsPeak.pos_lt_end {H : ℕ} {h : ℕ → ℤ} {i : ℕ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) : i < 2 * H := by
  have hle := hp.le_end
  by_contra hc
  have h2 : i = 2 * H := by omega
  subst h2
  linarith [hv.end_eq]

theorem climbLeft_congr {H : ℕ} {h1 h2 : ℕ → ℤ} (heq : ∀ j ≤ 2 * H, h1 j = h2 j) :
    ∀ k ≤ 2 * H, climbLeft h1 k = climbLeft h2 k := by
  intro k hk
  induction k with
  | zero => simp [climbLeft]
  | succ k ih =>
    conv_lhs => rw [climbLeft]
    conv_rhs => rw [climbLeft]
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, heq k (by omega), heq (k + 1) hk]
    split_ifs
    · exact ih (by omega)
    · rfl

theorem climbRight_congr {H : ℕ} {h1 h2 : ℕ → ℤ} (heq : ∀ j ≤ 2 * H, h1 j = h2 j) :
    ∀ k ≤ 2 * H, climbRight H h1 k = climbRight H h2 k := by
  intro k hk
  induction hd : 2 * H - k generalizing k with
  | zero =>
    have hkeq : k = 2 * H := by omega
    subst hkeq; simp [climbRight]
  | succ d ih =>
    have hklt : k < 2 * H := by omega
    conv_lhs => rw [climbRight]
    conv_rhs => rw [climbRight]
    simp only [hklt, ↓reduceDIte, heq k hk, heq (k + 1) (by omega)]
    split_ifs
    · exact ih (k + 1) (by omega) (by omega)
    · rfl

theorem valleyWordOf_congr {H : ℕ} {h1 h2 : ℕ → ℤ} (heq : ∀ j ≤ 2 * H, h1 j = h2 j) :
    ∀ k, valleyWordOf H h1 k = valleyWordOf H h2 k := by
  induction hp1 : pot H h1 using Nat.strong_induction_on generalizing h1 h2 with
  | h q ih =>
    intro k
    conv_lhs => rw [valleyWordOf]
    conv_rhs => rw [valleyWordOf]
    by_cases hk : k ≤ 2 * H
    · simp only [hk, ↓reduceDIte, heq k hk]
      by_cases hpos : 0 < h2 k
      · simp only [hpos, ↓reduceDIte]
        have h1pos : 0 < h1 k := by rw [heq k hk]; exact hpos
        have hdec := pot_lowerProf hk h1pos
        have heq' : ∀ j ≤ 2 * H, lowerProf h1 k j = lowerProf h2 k j := by
          intro j hj
          unfold lowerProf
          split_ifs with hjk
          · rw [heq k hk]
          · exact heq j hj
        rw [climbLeft_congr heq' k hk, climbRight_congr heq' k hk]
        rw [ih (pot H (lowerProf h1 k)) (by omega) heq' rfl,
          ih (pot H (lowerProf h1 k)) (by omega) heq' rfl]
      · simp only [hpos, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]

/-- Uniform probability of a Boolean event on a finite type. -/
def probBool {α : Type*} [Fintype α] (f : α → Bool) : ℝ :=
  (∑ x : α, if f x then (1 : ℝ) else 0) / (Fintype.card α : ℝ)

theorem probBool_const_true {α : Type*} [Fintype α] [Nonempty α] :
    probBool (fun _ : α => true) = 1 := by
  unfold probBool
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  exact div_self hpos.ne'

theorem probBool_const_false {α : Type*} [Fintype α] :
    probBool (fun _ : α => false) = 0 := by
  unfold probBool
  simp

theorem probBool_congr {α : Type*} [Fintype α] {f g : α → Bool} (h : ∀ x, f x = g x) :
    probBool f = probBool g := by
  unfold probBool
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [h x]

/-- Finite table of per-site coins. -/
abbrev Coins (n M : ℕ) := Fin n → Fin M → Bool

def updateCoin {n M : ℕ} (c : Coins n M) (k : Fin n) (r : Fin M) (b : Bool) : Coins n M :=
  Function.update c k (Function.update (c k) r b)

theorem updateCoin_self {n M : ℕ} (c : Coins n M) (k : Fin n) (r : Fin M) (b : Bool) :
    updateCoin c k r b k r = b := by
  simp [updateCoin]

theorem updateCoin_of_ne {n M : ℕ} (c : Coins n M) (k k' : Fin n) (r r' : Fin M) (b : Bool)
    (hne : k' ≠ k ∨ r' ≠ r) :
    updateCoin c k r b k' r' = c k' r' := by
  unfold updateCoin
  by_cases hk : k' = k
  · subst hk
    have hr : r' ≠ r := hne.resolve_left (not_not.mpr rfl)
    simp [hr]
  · simp [hk]

theorem updateCoin_idem {n M : ℕ} (c : Coins n M) (k : Fin n) (r : Fin M) (b b' : Bool) :
    updateCoin (updateCoin c k r b) k r b' = updateCoin c k r b' := by
  funext k' r'
  by_cases h : k' = k ∧ r' = r
  · rcases h with ⟨rfl, rfl⟩; simp [updateCoin]
  · have hne : k' ≠ k ∨ r' ≠ r := by tauto
    simp only [updateCoin_of_ne _ _ _ _ _ _ hne]

theorem updateCoin_same {n M : ℕ} (c : Coins n M) (k : Fin n) (r : Fin M) :
    updateCoin c k r (c k r) = c := by
  funext k' r'
  by_cases h : k' = k ∧ r' = r
  · rcases h with ⟨rfl, rfl⟩; simp [updateCoin]
  · have hne : k' ≠ k ∨ r' ≠ r := by tauto
    rw [updateCoin_of_ne _ _ _ _ _ _ hne]

/-- Conditioning on a single fresh coin splits `probBool` into the average of the two branches. -/
theorem probBool_cond_coin {n M : ℕ} (k : Fin n) (r : Fin M)
    (f g0 g1 : Coins n M → Bool)
    (hsplit : ∀ c, f c = if c k r then g1 c else g0 c)
    (hg0 : ∀ c b, g0 (updateCoin c k r b) = g0 c)
    (hg1 : ∀ c b, g1 (updateCoin c k r b) = g1 c) :
    probBool f = (probBool g0 + probBool g1) / 2 := by
  have hsum : ∀ h : Coins n M → Bool,
      (∀ c b, h (updateCoin c k r b) = h c) →
      2 * (∑ c : Coins n M, if c k r = true ∧ h c = true then (1 : ℝ) else 0) =
        ∑ c : Coins n M, if h c = true then (1 : ℝ) else 0 := by
    intro h hh
    have hpart :
        (∑ c : Coins n M, if h c = true then (1 : ℝ) else 0) =
        (∑ c : Coins n M, if c k r = true ∧ h c = true then (1 : ℝ) else 0) +
        (∑ c : Coins n M, if c k r = false ∧ h c = true then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      cases c k r <;> cases h c <;> simp
    have hbij :
        (∑ c : Coins n M, if c k r = false ∧ h c = true then (1 : ℝ) else 0) =
        (∑ c : Coins n M, if c k r = true ∧ h c = true then (1 : ℝ) else 0) := by
      refine Finset.sum_bij (fun c _ => updateCoin c k r (!(c k r))) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_univ _
      · intro c1 _ c2 _ heq
        have hb : !(c1 k r) = !(c2 k r) := by
          have := congr_fun (congr_fun heq k) r
          simpa [updateCoin_self] using this
        have hck : c1 k r = c2 k r := by cases h1 : c1 k r <;> cases h2 : c2 k r <;> simp_all
        funext k' r'
        by_cases hkr : k' = k ∧ r' = r
        · rcases hkr with ⟨rfl, rfl⟩; exact hck
        · have hne : k' ≠ k ∨ r' ≠ r := by tauto
          have := congr_fun (congr_fun heq k') r'
          simpa [updateCoin_of_ne _ _ _ _ _ _ hne] using this
      · intro c _
        refine ⟨updateCoin c k r (!(c k r)), Finset.mem_univ _, ?_⟩
        dsimp only
        rw [updateCoin_self, Bool.not_not, updateCoin_idem, updateCoin_same]
      · intro c _
        dsimp only
        rw [updateCoin_self, hh c]
        cases c k r <;> simp
    linarith
  have hsum_f :
      (∑ c : Coins n M, if f c = true then (1 : ℝ) else 0) =
      (∑ c : Coins n M, if c k r = true ∧ g1 c = true then (1 : ℝ) else 0) +
      (∑ c : Coins n M, if c k r = false ∧ g0 c = true then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [hsplit c]
    cases c k r <;> cases g0 c <;> cases g1 c <;> simp
  have h0_eq :
      2 * (∑ c : Coins n M, if c k r = false ∧ g0 c = true then (1 : ℝ) else 0) =
        ∑ c : Coins n M, if g0 c = true then (1 : ℝ) else 0 := by
    have h1 := hsum g0 hg0
    have hpart :
        (∑ c : Coins n M, if g0 c = true then (1 : ℝ) else 0) =
        (∑ c : Coins n M, if c k r = true ∧ g0 c = true then (1 : ℝ) else 0) +
        (∑ c : Coins n M, if c k r = false ∧ g0 c = true then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      cases c k r <;> cases g0 c <;> simp
    linarith
  have h1_eq := hsum g1 hg1
  have h2sum :
      2 * (∑ c : Coins n M, if f c = true then (1 : ℝ) else 0) =
      (∑ c : Coins n M, if g0 c = true then (1 : ℝ) else 0) +
      (∑ c : Coins n M, if g1 c = true then (1 : ℝ) else 0) := by
    linarith
  unfold probBool
  rw [← add_div, div_div, mul_comm (Fintype.card (Coins n M) : ℝ) 2, ← div_div, ← h2sum]
  ring

def coinSlots (H : ℕ) : ℕ := (2 * H + 1) * (2 * H + 1) + 1

theorem two_mul_lt_coinSlots (H : ℕ) : 2 * H < coinSlots H := by
  unfold coinSlots
  nlinarith

theorem pot_le_bound {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) :
    pot H h ≤ (2 * H + 1) * (2 * H + 1) := by
  unfold pot
  have hterm : ∀ j ∈ Finset.range (2 * H + 1), (h j + 1).toNat ≤ 2 * H + 1 := by
    intro j hj
    have hjle : j ≤ 2 * H := by
      have := Finset.mem_range.mp hj; omega
    have hlip := hv.lipschitz 0 j (Nat.zero_le j) hjle
    rw [hv.zero_eq, sub_zero] at hlip
    have hle : h j ≤ (j : ℤ) := (abs_le.mp hlip).2
    omega
  calc
    ∑ j ∈ Finset.range (2 * H + 1), (h j + 1).toNat
        ≤ ∑ _j ∈ Finset.range (2 * H + 1), (2 * H + 1) := Finset.sum_le_sum hterm
    _ = (2 * H + 1) * (2 * H + 1) := by simp

/-- Deterministic evaluation of `up i (valleyWordOf H h k)` using per-site coins `c`. -/
def evalUp (H i : ℕ) (h : ℕ → ℤ) (k : ℕ) (c : Coins (2 * H + 1) (coinSlots H)) (u : ℕ → ℕ) : Bool :=
  if hk : k ≤ 2 * H then
    if k ≤ i then false
    else if hpos : 0 < h k then
      let b := if hu : u k < coinSlots H then c ⟨k, by omega⟩ ⟨u k, hu⟩ else false
      let h' := lowerProf h k
      let u' := Function.update u k (u k + 1)
      if b then evalUp H i h' (climbRight H h' k) c u'
      else evalUp H i h' (climbLeft h' k) c u'
    else true
  else true
termination_by pot H h
decreasing_by
  all_goals
    have hdec := pot_lowerProf hk hpos
    omega

theorem evalUp_indep (H i : ℕ) (h : ℕ → ℤ) (k : ℕ)
    (c1 c2 : Coins (2 * H + 1) (coinSlots H)) (u : ℕ → ℕ)
    (hagree : ∀ (j : Fin (2 * H + 1)) (r : Fin (coinSlots H)), u j.val ≤ r.val → c1 j r = c2 j r) :
    evalUp H i h k c1 u = evalUp H i h k c2 u := by
  induction hpot : pot H h using Nat.strong_induction_on generalizing h k u with
  | h p ih =>
    conv_lhs => rw [evalUp]
    conv_rhs => rw [evalUp]
    by_cases hk : k ≤ 2 * H
    · simp only [hk, ↓reduceDIte]
      by_cases hki : k ≤ i
      · simp only [hki, ↓reduceIte]
      · simp only [hki, ↓reduceIte]
        by_cases hpos : 0 < h k
        · simp only [hpos, ↓reduceDIte]
          have hb :
              (if hu : u k < coinSlots H then c1 ⟨k, by omega⟩ ⟨u k, hu⟩ else false) =
              (if hu : u k < coinSlots H then c2 ⟨k, by omega⟩ ⟨u k, hu⟩ else false) := by
            by_cases hu : u k < coinSlots H
            · simp only [hu, ↓reduceDIte]
              exact hagree ⟨k, by omega⟩ ⟨u k, hu⟩ le_rfl
            · simp only [hu, ↓reduceDIte]
          rw [hb]
          have hdec := pot_lowerProf hk hpos
          have hagree' : ∀ (j : Fin (2 * H + 1)) (r : Fin (coinSlots H)),
              Function.update u k (u k + 1) j.val ≤ r.val → c1 j r = c2 j r := by
            intro j r hr
            apply hagree j r
            by_cases hjk : j.val = k
            · rw [hjk, Function.update_self] at hr
              rw [hjk]; omega
            · rw [Function.update_of_ne hjk] at hr; exact hr
          cases (if hu : u k < coinSlots H then c2 ⟨k, by omega⟩ ⟨u k, hu⟩ else false)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih (pot H (lowerProf h k)) (by omega) (lowerProf h k)
              (climbLeft (lowerProf h k) k) (Function.update u k (u k + 1)) hagree' rfl
          · simp only [↓reduceIte]
            exact ih (pot H (lowerProf h k)) (by omega) (lowerProf h k)
              (climbRight H (lowerProf h k) k) (Function.update u k (u k + 1)) hagree' rfl
        · simp only [hpos, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]

theorem probBool_evalUp (H i : ℕ) (hi : i ≤ 2 * H) :
    ∀ (h : ℕ → ℤ) (k : ℕ) (u : ℕ → ℕ),
      ValidProf H h → IsPeak H h k →
      (∀ j, j ≤ 2 * H → u j + pot H h < coinSlots H) →
      probBool (fun c => evalUp H i h k c u) = up ⟨i, by omega⟩ (valleyWordOf H h k) := by
  intro h k u hv hp hu_bound
  induction hpot : pot H h using Nat.strong_induction_on generalizing h k u with
  | h p ih =>
    have hk : k ≤ 2 * H := hp.le_end
    by_cases hki : k ≤ i
    · have heval : ∀ c, evalUp H i h k c u = false := by
        intro c; rw [evalUp]; simp [hk, hki]
      rw [probBool_congr heval, probBool_const_false]
      by_cases hpos : 0 < h k
      · rw [valleyWordOf_pos hk hpos]
        simp [up, surv, Fin.lt_def, show ¬ (i < k) by omega]
      · have hz : h k = 0 := by have := hp.nonneg; omega
        rw [valleyWordOf_zero hk hz]
        simp [up, surv, Fin.lt_def, show ¬ (i < k) by omega]
    · by_cases hpos : 0 < h k
      · have huk : u k < coinSlots H := by
          have := hu_bound k hk; omega
        have hdec := pot_lowerProf hk hpos
        have hsplit : ∀ c, evalUp H i h k c u =
            if c ⟨k, by omega⟩ ⟨u k, huk⟩
            then evalUp H i (lowerProf h k) (climbRight H (lowerProf h k) k) c (Function.update u k (u k + 1))
            else evalUp H i (lowerProf h k) (climbLeft (lowerProf h k) k) c (Function.update u k (u k + 1)) := by
          intro c
          conv_lhs => rw [evalUp]
          simp only [hk, hki, hpos, huk, ↓reduceDIte, ↓reduceIte]
        have hcond := probBool_cond_coin ⟨k, by omega⟩ ⟨u k, huk⟩
          (fun c => evalUp H i h k c u)
          (fun c => evalUp H i (lowerProf h k) (climbLeft (lowerProf h k) k) c (Function.update u k (u k + 1)))
          (fun c => evalUp H i (lowerProf h k) (climbRight H (lowerProf h k) k) c (Function.update u k (u k + 1)))
          hsplit
          (fun c b => by
            apply evalUp_indep
            intro j r hr
            apply updateCoin_of_ne
            by_cases hjk : j.val = k
            · right
              rw [hjk, Function.update_self] at hr
              intro heq
              have : r.val = u k := congrArg Fin.val heq
              omega
            · left
              intro heq
              exact hjk (congrArg Fin.val heq))
          (fun c b => by
            apply evalUp_indep
            intro j r hr
            apply updateCoin_of_ne
            by_cases hjk : j.val = k
            · right
              rw [hjk, Function.update_self] at hr
              intro heq
              have : r.val = u k := congrArg Fin.val heq
              omega
            · left
              intro heq
              exact hjk (congrArg Fin.val heq))
        rw [hcond]
        have hv' := lowerProf_valid hv hp hpos
        have hpL := (climbLeft_lowerProf_peak hv hp hpos).2
        have hpR := (climbRight_lowerProf_peak hv hp hpos).2
        have hu'_bound : ∀ j, j ≤ 2 * H →
            Function.update u k (u k + 1) j + pot H (lowerProf h k) < coinSlots H := by
          intro j hj
          have hb := hu_bound j hj
          by_cases hjk : j = k
          · subst hjk; simp only [Function.update_self]; omega
          · simp only [Function.update_of_ne hjk]; omega
        rw [ih (pot H (lowerProf h k)) (by omega) (lowerProf h k) _ _ hv' hpL hu'_bound rfl,
          ih (pot H (lowerProf h k)) (by omega) (lowerProf h k) _ _ hv' hpR hu'_bound rfl]
        rw [valleyWordOf_pos hk hpos]
        simp only [up, surv, Fin.lt_def, show i < k by omega, ↓reduceIte, halfPrice]
        ring
      · have hz : h k = 0 := by have := hp.nonneg; omega
        have heval : ∀ c, evalUp H i h k c u = true := by
          intro c; rw [evalUp]; simp [hk, hki, hz]
        rw [probBool_congr heval, probBool_const_true, valleyWordOf_zero hk hz]
        simp [up, surv, Fin.lt_def, show i < k by omega]

/-- Fictitious excursion state for the right-side directional probability proof. -/
structure FictState where
  prof : ℕ → ℤ
  pos : ℕ
  used : ℕ → ℕ
  hitZero : Bool

def fictStep (H i : ℕ) (c : Coins (2 * H + 1) (coinSlots H)) (st : FictState) : FictState :=
  if _hle : st.pos ≤ i then st
  else
    let hit' := st.hitZero || decide (st.prof st.pos ≤ 0)
    let prof' := lowerProf st.prof st.pos
    let used' := Function.update st.used st.pos (st.used st.pos + 1)
    let pos' :=
      if _hlt : st.pos < 2 * H then
        let b := if hu : st.used st.pos < coinSlots H then c ⟨st.pos, by omega⟩ ⟨st.used st.pos, hu⟩ else false
        if b then climbRight H prof' st.pos else climbLeft prof' st.pos
      else
        climbLeft prof' st.pos
    ⟨prof', pos', used', hit'⟩

def fictRun (H i : ℕ) (c : Coins (2 * H + 1) (coinSlots H)) : ℕ → FictState → FictState
  | 0, st => st
  | n + 1, st => fictRun H i c n (fictStep H i c st)

theorem climbRight_fict_spec {H : ℕ} {prof : ℕ → ℤ}
    (hunit : ∀ j, j < 2 * H → prof (j + 1) - prof j = 1 ∨ prof (j + 1) - prof j = -1) :
    ∀ k, k ≤ 2 * H →
      k ≤ climbRight H prof k ∧
      climbRight H prof k ≤ 2 * H ∧
      (∀ j, k ≤ j → j < climbRight H prof k → prof (j + 1) = prof j + 1) ∧
      (climbRight H prof k < 2 * H → prof (climbRight H prof k + 1) = prof (climbRight H prof k) - 1) := by
  intro k hk
  induction hdiff : 2 * H - k generalizing k with
  | zero =>
    have hkeq : k = 2 * H := by omega
    subst hkeq
    rw [climbRight]
    simp only [lt_self_iff_false, ↓reduceDIte]
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · intro j h1 h2; omega
    · intro hlt; exact hlt.elim
  | succ d ih =>
    have hklt : k < 2 * H := by omega
    rw [climbRight]
    simp only [hklt, ↓reduceDIte]
    split_ifs with hup
    · obtain ⟨h1, h2, h3, h4⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨by omega, h2, ?_, h4⟩
      intro j hkj hjr
      by_cases hjk : j = k
      · subst hjk; exact hup
      · exact h3 j (by omega) hjr
    · refine ⟨le_rfl, hk, ?_, ?_⟩
      · intro j h1 h2; omega
      · intro _
        rcases hunit k hklt with hs | hs
        · exfalso; apply hup; omega
        · omega

theorem climbLeft_fict_spec {H : ℕ} {prof : ℕ → ℤ}
    (hunit : ∀ j, j < 2 * H → prof (j + 1) - prof j = 1 ∨ prof (j + 1) - prof j = -1) :
    ∀ k, k ≤ 2 * H →
      climbLeft prof k ≤ k ∧
      (∀ j, climbLeft prof k < j → j ≤ k → prof (j - 1) = prof j + 1) ∧
      (0 < climbLeft prof k → prof (climbLeft prof k - 1) = prof (climbLeft prof k) - 1) := by
  intro k hk
  induction k with
  | zero =>
    rw [climbLeft]
    simp only [lt_self_iff_false, ↓reduceDIte]
    refine ⟨le_rfl, ?_, ?_⟩
    · intro j h1 h2; omega
    · intro hlt; exact hlt.elim
  | succ k ih =>
    rw [climbLeft]
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    split_ifs with hup
    · obtain ⟨h1, h2, h3⟩ := ih (by omega)
      refine ⟨by omega, ?_, h3⟩
      intro j hlj hjk
      by_cases hje : j = k + 1
      · subst hje; simpa using hup
      · exact h2 j hlj (by omega)
    · refine ⟨le_rfl, ?_, ?_⟩
      · intro j h1 h2; omega
      · intro _
        simp only [Nat.add_sub_cancel]
        rcases hunit k (by omega) with hs | hs
        · omega
        · exfalso; apply hup; omega

structure FictInv (H i : ℕ) (h0 : ℕ → ℤ) (c : Coins (2 * H + 1) (coinSlots H)) (st : FictState) : Prop where
  unit : ∀ j, j < 2 * H → st.prof (j + 1) - st.prof j = 1 ∨ st.prof (j + 1) - st.prof j = -1
  pos_le : st.pos ≤ 2 * H
  peak_left : 0 < st.pos → st.prof (st.pos - 1) = st.prof st.pos - 1
  peak_right : st.pos < 2 * H → st.prof (st.pos + 1) = st.prof st.pos - 1
  used_le_i : ∀ k, k ≤ i → st.used k = 0
  prof_eq : ∀ k, k ≤ 2 * H → st.prof k = h0 k - 2 * (st.used k : ℤ)
  used_bound : ∀ k, i ≤ k → k ≤ 2 * H → st.used k ≤ k - i
  done_slope : st.pos ≤ i → st.prof (i + 1) - st.prof i = -1
  slope_lt : ∀ k, i < k → (hk2 : k < 2 * H) → st.pos < k →
    (st.used k = 0 → st.used (k + 1) = 0) ∧
    (0 < st.used k →
      ∃ hu : st.used k - 1 < coinSlots H,
        st.prof (k + 1) - st.prof k = if c ⟨k, by omega⟩ ⟨st.used k - 1, hu⟩ then -1 else 1)
  slope_gt : ∀ k, i < k → (hk2 : k < 2 * H) → k < st.pos →
    (st.used k = 0 ∨ ∃ hu : st.used k - 1 < coinSlots H, c ⟨k, by omega⟩ ⟨st.used k - 1, hu⟩ = false) →
    st.prof k - st.prof (k - 1) = 1
  hit_iff : st.hitZero = true ↔ ∃ k, i < k ∧ k ≤ 2 * H ∧
    0 < st.used k ∧ h0 k - 2 * ((st.used k - 1 : ℕ) : ℤ) ≤ 0

theorem FictInv.init {H i : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i)
    (c : Coins (2 * H + 1) (coinSlots H)) :
    FictInv H i (lowerProf h i) c
      ⟨lowerProf h i, climbRight H (lowerProf h i) i, fun _ => 0, false⟩ := by
  have hv0 := lowerProf_valid hv hp hpos
  obtain ⟨hgt, hpR⟩ := climbRight_lowerProf_peak hv hp hpos
  obtain ⟨_, _, hasc, _⟩ := climbRight_spec hv0 i hp.le_end
  refine ⟨hv0.unit_step, hpR.le_end, hpR.left_down, hpR.right_down, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; rfl
  · intro k _; simp
  · intro _ _ _; exact Nat.zero_le _
  · intro hle'; dsimp only at hle' ⊢; omega
  · intro k _ _ _
    exact ⟨fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  · intro k hik _ hkpos _
    dsimp only at hkpos ⊢
    have hstep := hasc (k - 1) (by omega) (by omega)
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub] at hstep
    omega
  · constructor
    · intro h; exact absurd h Bool.false_ne_true
    · rintro ⟨_, _, _, huz, _⟩; dsimp only at huz; omega

theorem FictInv.step {H i : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i)
    (c : Coins (2 * H + 1) (coinSlots H)) {st : FictState}
    (hinv : FictInv H i (lowerProf h i) c st) :
    FictInv H i (lowerProf h i) c (fictStep H i c st) := by
  have hi2 : i < 2 * H := hp.pos_lt_end hv hpos
  have hv0 := lowerProf_valid hv hp hpos
  have h0_slope_i : lowerProf h i (i + 1) - lowerProf h i i = 1 := by
    have hr := hp.right_down hi2
    simp only [lowerProf, if_true, show i + 1 ≠ i by omega, if_false]
    omega
  unfold fictStep
  by_cases hle : st.pos ≤ i
  · simp only [hle, ↓reduceDIte]; exact hinv
  · simp only [hle, ↓reduceDIte]
    have hp_gt : i < st.pos := by omega
    have hp_le : st.pos ≤ 2 * H := hinv.pos_le
    set prof' := lowerProf st.prof st.pos with hprof'_def
    set used' := Function.update st.used st.pos (st.used st.pos + 1) with hused'_def
    have hunit' : ∀ j, j < 2 * H → prof' (j + 1) - prof' j = 1 ∨ prof' (j + 1) - prof' j = -1 := by
      intro j hj
      rw [hprof'_def]; unfold lowerProf
      by_cases h1 : j = st.pos
      · have hr := hinv.peak_right (by omega)
        simp only [h1, if_true, show st.pos + 1 ≠ st.pos by omega, if_false]
        left; omega
      · by_cases h2 : j + 1 = st.pos
        · have hl := hinv.peak_left (by omega)
          have hj' : j = st.pos - 1 := by omega
          simp only [h1, h2, if_true, if_false]
          rw [hj', hl]; right; omega
        · simp only [h1, h2, if_false]
          exact hinv.unit j hj
    have hused_le_i' : ∀ k, k ≤ i → used' k = 0 := by
      intro k hk
      rw [hused'_def, Function.update_of_ne (show k ≠ st.pos by omega)]
      exact hinv.used_le_i k hk
    have hprof_eq' : ∀ k, k ≤ 2 * H → prof' k = lowerProf h i k - 2 * (used' k : ℤ) := by
      intro k hk
      rw [hprof'_def, hused'_def]
      by_cases hkp : k = st.pos
      · subst hkp
        have hlp : lowerProf st.prof st.pos st.pos = st.prof st.pos - 2 := by
          simp [lowerProf]
        rw [hlp, Function.update_self]
        have hpe := hinv.prof_eq st.pos hp_le
        push_cast
        omega
      · simp only [lowerProf, hkp, if_false, Function.update_of_ne hkp]
        exact hinv.prof_eq k hk
    have hused_bound' : ∀ k, i ≤ k → k ≤ 2 * H → used' k ≤ k - i := by
      intro k hik hk
      induction k, hik using Nat.le_induction with
      | base =>
        rw [hused_le_i' i le_rfl]; exact Nat.zero_le _
      | succ m him ih =>
        have hih := ih (by omega)
        have hm_lt : m < 2 * H := by omega
        have hstep' := hunit' m hm_lt
        have hstep0 := hv0.unit_step m hm_lt
        have hm1 := hprof_eq' m (by omega)
        have hm2 := hprof_eq' (m + 1) hk
        by_cases hmi : m = i
        · subst hmi
          have hui : used' m = 0 := hused_le_i' m le_rfl
          omega
        · omega
    have hhit' : (st.hitZero || decide (st.prof st.pos ≤ 0)) = true ↔
        ∃ k, i < k ∧ k ≤ 2 * H ∧ 0 < used' k ∧
          lowerProf h i k - 2 * ((used' k - 1 : ℕ) : ℤ) ≤ 0 := by
      rw [Bool.or_eq_true, decide_eq_true_eq, hinv.hit_iff]
      constructor
      · rintro (⟨k, hik, hke, huz, hle0⟩ | hple0)
        · refine ⟨k, hik, hke, ?_, ?_⟩
          · by_cases hkp : k = st.pos
            · subst hkp; simp [hused'_def]
            · simp [hused'_def, hkp]; exact huz
          · by_cases hkp : k = st.pos
            · subst hkp
              simp only [hused'_def, Function.update_self, Nat.add_sub_cancel]
              omega
            · simp only [hused'_def, Function.update_of_ne hkp]
              exact hle0
        · refine ⟨st.pos, hp_gt, hp_le, by simp [hused'_def], ?_⟩
          simp only [hused'_def, Function.update_self, Nat.add_sub_cancel]
          have := hinv.prof_eq st.pos hp_le
          omega
      · rintro ⟨k, hik, hke, huz, hle0⟩
        by_cases hkp : k = st.pos
        · subst hkp
          simp only [hused'_def, Function.update_self, Nat.add_sub_cancel] at hle0
          have := hinv.prof_eq st.pos hp_le
          right; omega
        · simp only [hused'_def, Function.update_of_ne hkp] at huz hle0
          left; exact ⟨k, hik, hke, huz, hle0⟩
    have hup_lt : st.used st.pos < coinSlots H := by
      have hb := hinv.used_bound st.pos (by omega) hp_le
      have hcs := two_mul_lt_coinSlots H
      omega
    have hstep_left_base : prof' (st.pos - 1) = prof' st.pos + 1 := by
      have hl := hinv.peak_left (by omega)
      rw [hprof'_def]
      simp only [lowerProf, if_true, show st.pos - 1 ≠ st.pos by omega, if_false]
      omega
    have hleft_branch :
        (st.pos < 2 * H → c ⟨st.pos, by omega⟩ ⟨st.used st.pos, hup_lt⟩ = false) →
        FictInv H i (lowerProf h i) c
          ⟨prof', climbLeft prof' st.pos, used', st.hitZero || decide (st.prof st.pos ≤ 0)⟩ := by
      intro hcoin_false
      obtain ⟨hpos_le_p, hasc, hdown⟩ := climbLeft_fict_spec hunit' st.pos hp_le
      have hpos_lt_p : climbLeft prof' st.pos < st.pos := by
        by_contra hc
        have heq : climbLeft prof' st.pos = st.pos := Nat.le_antisymm hpos_le_p (Nat.not_lt.mp hc)
        have hd := hdown (by omega)
        rw [heq] at hd; omega
      have hpeak_r' : climbLeft prof' st.pos < 2 * H →
          prof' (climbLeft prof' st.pos + 1) = prof' (climbLeft prof' st.pos) - 1 := by
        intro _
        have hs := hasc (climbLeft prof' st.pos + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        omega
      refine ⟨hunit', by dsimp only; omega, hdown, hpeak_r', hused_le_i', hprof_eq', hused_bound', ?_, ?_, ?_, hhit'⟩
      · intro hpos_le_i
        dsimp only at hpos_le_i ⊢
        have hs := hasc (i + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        omega
      · intro k hik hk2 hpos_lt_k
        dsimp only at hpos_lt_k ⊢
        by_cases hkp : k = st.pos
        · subst hkp
          have hr := hinv.peak_right hk2
          have hcf := hcoin_false hk2
          refine ⟨fun h => by simp [hused'_def] at h, fun _ => ⟨by simp [hused'_def, hup_lt], ?_⟩⟩
          simp only [hused'_def, Function.update_self, Nat.add_sub_cancel, hcf, Bool.false_eq_true, ↓reduceIte]
          rw [hprof'_def]
          simp only [lowerProf, if_true, show st.pos + 1 ≠ st.pos by omega, if_false]
          omega
        · by_cases hlt : st.pos < k
          · have hprof_k : prof' k = st.prof k := by rw [hprof'_def]; simp [lowerProf, hkp]
            have hprof_k1 : prof' (k + 1) = st.prof (k + 1) := by
              rw [hprof'_def]; simp [lowerProf, show k + 1 ≠ st.pos by omega]
            have hused_k : used' k = st.used k := by rw [hused'_def, Function.update_of_ne hkp]
            have hused_k1 : used' (k + 1) = st.used (k + 1) := by
              rw [hused'_def, Function.update_of_ne (show k + 1 ≠ st.pos by omega)]
            rw [hprof_k, hprof_k1, hused_k, hused_k1]
            exact hinv.slope_lt k hik hk2 hlt
          · have hk_lt_p : k < st.pos := by omega
            have hused_k : used' k = st.used k := by rw [hused'_def, Function.update_of_ne hkp]
            have hprof_k : prof' k = st.prof k := by rw [hprof'_def]; simp [lowerProf, hkp]
            have hprof_km1 : prof' (k - 1) = st.prof (k - 1) := by
              rw [hprof'_def]; simp [lowerProf, show k - 1 ≠ st.pos by omega]
            have hasc_k := hasc k (by omega) (by omega)
            have hasc_k1 := hasc (k + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at hasc_k1
            have hslope_km1 : st.prof k - st.prof (k - 1) = -1 := by omega
            have hnot_zero : st.used k ≠ 0 := by
              intro hz
              have := hinv.slope_gt k hik hk2 hk_lt_p (Or.inl hz)
              omega
            have hu_k : st.used k - 1 < coinSlots H := by
              have hb := hinv.used_bound k (by omega) (by omega)
              have hcs := two_mul_lt_coinSlots H
              omega
            have hcoin_true : c ⟨k, by omega⟩ ⟨st.used k - 1, hu_k⟩ = true := by
              cases hb : c ⟨k, by omega⟩ ⟨st.used k - 1, hu_k⟩
              · exfalso
                have := hinv.slope_gt k hik hk2 hk_lt_p (Or.inr ⟨hu_k, hb⟩)
                omega
              · rfl
            rw [hused_k]
            refine ⟨fun hz => absurd hz hnot_zero, fun _ => ⟨hu_k, ?_⟩⟩
            rw [hcoin_true]; simp only [↓reduceIte]; omega
      · intro k hik hk2 hk_lt_pos' hcond
        dsimp only at hk_lt_pos' hcond ⊢
        have hk_lt_p : k < st.pos := by omega
        have hused_k : used' k = st.used k := by
          rw [hused'_def, Function.update_of_ne (show k ≠ st.pos by omega)]
        have hprof_k : prof' k = st.prof k := by
          rw [hprof'_def]; simp [lowerProf, show k ≠ st.pos by omega]
        have hprof_km1 : prof' (k - 1) = st.prof (k - 1) := by
          rw [hprof'_def]; simp [lowerProf, show k - 1 ≠ st.pos by omega]
        rw [hprof_k, hprof_km1]
        rw [hused_k] at hcond
        exact hinv.slope_gt k hik hk2 hk_lt_p hcond
    by_cases hlt : st.pos < 2 * H
    · simp only [hlt, hup_lt, ↓reduceDIte]
      cases hcb : c ⟨st.pos, by omega⟩ ⟨st.used st.pos, hup_lt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hleft_branch (fun _ => hcb)
      · simp only [↓reduceIte]
        obtain ⟨hp_le_pos', hpos'_le, hasc, hdown⟩ := climbRight_fict_spec hunit' st.pos hp_le
        have hstep_r0 : prof' (st.pos + 1) = prof' st.pos + 1 := by
          have hr := hinv.peak_right hlt
          rw [hprof'_def]
          simp only [lowerProf, if_true, show st.pos + 1 ≠ st.pos by omega, if_false]
          omega
        have hp_lt_pos' : st.pos < climbRight H prof' st.pos := by
          by_contra hc
          have heq : climbRight H prof' st.pos = st.pos := Nat.le_antisymm (Nat.not_lt.mp hc) hp_le_pos'
          have hd := hdown (by omega)
          rw [heq] at hd; omega
        have hpeak_l' : 0 < climbRight H prof' st.pos →
            prof' (climbRight H prof' st.pos - 1) = prof' (climbRight H prof' st.pos) - 1 := by
          intro _
          have hs := hasc (climbRight H prof' st.pos - 1) (by omega) (by omega)
          have hsub : climbRight H prof' st.pos - 1 + 1 = climbRight H prof' st.pos := by omega
          rw [hsub] at hs; omega
        refine ⟨hunit', hpos'_le, hpeak_l', hdown, hused_le_i', hprof_eq', hused_bound', ?_, ?_, ?_, hhit'⟩
        · intro hle'; dsimp only at hle' ⊢; omega
        · intro k hik hk2 hpos'_lt_k
          dsimp only at hpos'_lt_k ⊢
          have hp_lt_k : st.pos < k := by omega
          have hprof_k : prof' k = st.prof k := by
            rw [hprof'_def]; simp [lowerProf, show k ≠ st.pos by omega]
          have hprof_k1 : prof' (k + 1) = st.prof (k + 1) := by
            rw [hprof'_def]; simp [lowerProf, show k + 1 ≠ st.pos by omega]
          have hused_k : used' k = st.used k := by
            rw [hused'_def, Function.update_of_ne (show k ≠ st.pos by omega)]
          have hused_k1 : used' (k + 1) = st.used (k + 1) := by
            rw [hused'_def, Function.update_of_ne (show k + 1 ≠ st.pos by omega)]
          rw [hprof_k, hprof_k1, hused_k, hused_k1]
          exact hinv.slope_lt k hik hk2 hp_lt_k
        · intro k hik hk2 hk_lt_pos' hcond
          dsimp only at hk_lt_pos' hcond ⊢
          by_cases hkp : k = st.pos
          · subst hkp
            rcases hcond with hz | ⟨hu', hf⟩
            · simp [hused'_def] at hz
            · exfalso
              have heq : used' st.pos - 1 = st.used st.pos := by simp [hused'_def]
              have hfin : (⟨used' st.pos - 1, hu'⟩ : Fin (coinSlots H)) = ⟨st.used st.pos, hup_lt⟩ := Fin.ext heq
              rw [hfin, hcb] at hf
              simp at hf
          · by_cases hk_lt_p : k < st.pos
            · have hused_k : used' k = st.used k := by rw [hused'_def, Function.update_of_ne hkp]
              have hprof_k : prof' k = st.prof k := by rw [hprof'_def]; simp [lowerProf, hkp]
              have hprof_km1 : prof' (k - 1) = st.prof (k - 1) := by
                rw [hprof'_def]; simp [lowerProf, show k - 1 ≠ st.pos by omega]
              rw [hprof_k, hprof_km1]
              rw [hused_k] at hcond
              exact hinv.slope_gt k hik hk2 hk_lt_p hcond
            · have hp_lt_k : st.pos < k := by omega
              have hs := hasc (k - 1) (by omega) (by omega)
              have hsub : k - 1 + 1 = k := by omega
              rw [hsub] at hs; omega
    · simp only [hlt, ↓reduceDIte]
      exact hleft_branch (fun h => absurd h hlt)

theorem FictInv.run {H i : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i)
    (c : Coins (2 * H + 1) (coinSlots H)) :
    ∀ n st, FictInv H i (lowerProf h i) c st →
      FictInv H i (lowerProf h i) c (fictRun H i c n st) := by
  intro n
  induction n with
  | zero => intro st hinv; exact hinv
  | succ n ih =>
    intro st hinv
    exact ih _ (hinv.step hv hp hpos c)

def usedSum (H : ℕ) (st : FictState) : ℕ :=
  ∑ k ∈ Finset.range (2 * H + 1), st.used k

theorem usedSum_le {H i : ℕ} {h0 : ℕ → ℤ} {c : Coins (2 * H + 1) (coinSlots H)} {st : FictState}
    (hinv : FictInv H i h0 c st) :
    usedSum H st ≤ (2 * H + 1) * (2 * H) := by
  unfold usedSum
  calc
    ∑ k ∈ Finset.range (2 * H + 1), st.used k
        ≤ ∑ _k ∈ Finset.range (2 * H + 1), (2 * H) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkle : k ≤ 2 * H := by have := Finset.mem_range.mp hk; omega
          by_cases hki : k ≤ i
          · rw [hinv.used_le_i k hki]; exact Nat.zero_le _
          · have := hinv.used_bound k (by omega) hkle; omega
    _ = (2 * H + 1) * (2 * H) := by simp

theorem usedSum_fictStep_of_gt {H i : ℕ} {c : Coins (2 * H + 1) (coinSlots H)} {st : FictState}
    (hpos_le : st.pos ≤ 2 * H) (hgt : i < st.pos) :
    usedSum H (fictStep H i c st) = usedSum H st + 1 := by
  unfold fictStep
  have hnot : ¬ (st.pos ≤ i) := by omega
  simp only [hnot, ↓reduceDIte]
  unfold usedSum
  have hmem : st.pos ∈ Finset.range (2 * H + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ st.used hmem]
  have hsum :
      ∑ k ∈ (Finset.range (2 * H + 1)).erase st.pos, Function.update st.used st.pos (st.used st.pos + 1) k =
      ∑ k ∈ (Finset.range (2 * H + 1)).erase st.pos, st.used k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
  dsimp only
  rw [hsum, Function.update_self]
  omega

theorem fictRun_terminates {H i : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i)
    (c : Coins (2 * H + 1) (coinSlots H)) :
    ∀ n st, FictInv H i (lowerProf h i) c st →
      (2 * H + 1) * (2 * H) - usedSum H st < n →
      (fictRun H i c n st).pos ≤ i := by
  intro n
  induction n with
  | zero => intro _ _ hlt; omega
  | succ n ih =>
    intro st hinv hlt
    by_cases hle : st.pos ≤ i
    · have hfix : fictStep H i c st = st := by unfold fictStep; simp [hle]
      rw [fictRun, hfix]
      clear ih hlt
      induction n with
      | zero => exact hle
      | succ m ihm => rw [fictRun, hfix]; exact ihm
    · have hgt : i < st.pos := by omega
      have hinc := usedSum_fictStep_of_gt (i := i) (c := c) hinv.pos_le hgt
      have hinv' := hinv.step hv hp hpos c
      have hle_bound := usedSum_le hinv'
      exact ih (fictStep H i c st) hinv' (by omega)

theorem fictRun_hitZero_of_true {H i : ℕ} {c : Coins (2 * H + 1) (coinSlots H)} :
    ∀ n st, st.hitZero = true → (fictRun H i c n st).hitZero = true := by
  intro n
  induction n with
  | zero => intro st h; exact h
  | succ n ih =>
    intro st h
    apply ih
    unfold fictStep
    by_cases hle : st.pos ≤ i
    · simp [hle, h]
    · simp [hle, h]

theorem evalUp_eq_fictRun_hitZero {H i : ℕ} (hi : i ≤ 2 * H)
    (c : Coins (2 * H + 1) (coinSlots H)) :
    ∀ n st,
      st.hitZero = false →
      ValidProf H st.prof →
      IsPeak H st.prof st.pos →
      (fictRun H i c n st).pos ≤ i →
      evalUp H i st.prof st.pos c st.used = (fictRun H i c n st).hitZero := by
  intro n
  induction n with
  | zero =>
    intro st hhit _ _ hterm
    simp only [fictRun] at hterm ⊢
    rw [evalUp]
    have hpos_le : st.pos ≤ 2 * H := by omega
    simp [hpos_le, hterm, hhit]
  | succ n ih =>
    intro st hhit hv hp hterm
    rw [fictRun] at hterm ⊢
    by_cases hle : st.pos ≤ i
    · have hfix : fictStep H i c st = st := by unfold fictStep; simp [hle]
      rw [hfix] at hterm ⊢
      exact ih st hhit hv hp hterm
    · have hk : st.pos ≤ 2 * H := hp.le_end
      by_cases hpos : 0 < st.prof st.pos
      · have hpos_lt_2H : st.pos < 2 * H := hp.pos_lt_end hv hpos
        have hv' := lowerProf_valid hv hp hpos
        rw [evalUp]
        simp only [hk, hle, hpos, ↓reduceDIte, ↓reduceIte]
        set b := if hu : st.used st.pos < coinSlots H then c ⟨st.pos, by omega⟩ ⟨st.used st.pos, hu⟩ else false with hb_def
        have hstep_eq : fictStep H i c st =
            ⟨lowerProf st.prof st.pos,
             if b then climbRight H (lowerProf st.prof st.pos) st.pos
             else climbLeft (lowerProf st.prof st.pos) st.pos,
             Function.update st.used st.pos (st.used st.pos + 1),
             false⟩ := by
          unfold fictStep
          simp only [hle, hpos_lt_2H, ↓reduceDIte, hhit, Bool.false_or,
            show ¬ (st.prof st.pos ≤ 0) by omega, decide_false, hb_def]
        rw [hstep_eq] at hterm ⊢
        cases hb : b
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hterm ⊢
          have hpL := (climbLeft_lowerProf_peak hv hp hpos).2
          exact ih _ rfl hv' hpL hterm
        · simp only [hb, ↓reduceIte] at hterm ⊢
          have hpR := (climbRight_lowerProf_peak hv hp hpos).2
          exact ih _ rfl hv' hpR hterm
      · have hz : st.prof st.pos = 0 := by have := hp.nonneg; omega
        rw [evalUp]
        simp only [hk, hle, hz, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
        have hhit_next : (fictStep H i c st).hitZero = true := by
          unfold fictStep
          simp only [hle, ↓reduceDIte, hz, le_refl, decide_true, Bool.or_true]
        exact (fictRun_hitZero_of_true n _ hhit_next).symm

/-- Sequential walk event on the same coin table `c` matching `walkR H h k y`. -/
def walkEvent (H : ℕ) (h : ℕ → ℤ) (c : Coins (2 * H + 1) (coinSlots H)) (k : ℕ) (y : ℤ) : Bool :=
  if y ≤ 0 then true
  else if h k < y then false
  else if hk : k < 2 * H then
    let idx := ((h k - y) / 2).toNat
    let b := if hu : idx < coinSlots H then c ⟨k, by omega⟩ ⟨idx, hu⟩ else false
    walkEvent H h c (k + 1) (if b then y - 1 else y + 1)
  else false
termination_by 2 * H - k

theorem walkEvent_indep (H : ℕ) (h : ℕ → ℤ)
    (c1 c2 : Coins (2 * H + 1) (coinSlots H)) :
    ∀ k ≤ 2 * H, ∀ y,
      (∀ (j : Fin (2 * H + 1)) (r : Fin (coinSlots H)), k ≤ j.val → c1 j r = c2 j r) →
      walkEvent H h c1 k y = walkEvent H h c2 k y := by
  intro k hk
  induction hdiff : 2 * H - k generalizing k with
  | zero =>
    intro y _
    have hkeq : k = 2 * H := by omega
    subst hkeq
    conv_lhs => rw [walkEvent]
    conv_rhs => rw [walkEvent]
    simp
  | succ d ih =>
    intro y hagree
    have hklt : k < 2 * H := by omega
    conv_lhs => rw [walkEvent]
    conv_rhs => rw [walkEvent]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte]
    · simp only [hy, ↓reduceIte]
      by_cases hlt : h k < y
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, hklt, ↓reduceIte, ↓reduceDIte]
        have hb :
            (if hu : ((h k - y) / 2).toNat < coinSlots H
              then c1 ⟨k, by omega⟩ ⟨((h k - y) / 2).toNat, hu⟩ else false) =
            (if hu : ((h k - y) / 2).toNat < coinSlots H
              then c2 ⟨k, by omega⟩ ⟨((h k - y) / 2).toNat, hu⟩ else false) := by
          by_cases hu : ((h k - y) / 2).toNat < coinSlots H
          · simp only [hu, ↓reduceDIte]
            exact hagree ⟨k, by omega⟩ ⟨((h k - y) / 2).toNat, hu⟩ le_rfl
          · simp only [hu, ↓reduceDIte]
        rw [hb]
        apply ih (k + 1) (by omega) (by omega)
        intro j r hj
        exact hagree j r (by omega)

theorem probBool_walkEvent (H : ℕ) (h : ℕ → ℤ) (hv : ValidProf H h) :
    ∀ k ≤ 2 * H, ∀ y : ℤ,
      probBool (fun c => walkEvent H h c k y) = walkR H h k y := by
  intro k hk
  induction hdiff : 2 * H - k generalizing k with
  | zero =>
    intro y
    have hkeq : k = 2 * H := by omega
    subst hkeq
    rw [walkR]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte]
      have hcongr : ∀ c, walkEvent H h c (2 * H) y = true := fun c => by rw [walkEvent]; simp [hy]
      rw [probBool_congr hcongr, probBool_const_true]
    · by_cases hlt : h (2 * H) < y
      · simp only [hy, hlt, ↓reduceIte]
        have hcongr : ∀ c, walkEvent H h c (2 * H) y = false := fun c => by rw [walkEvent]; simp [hy, hlt]
        rw [probBool_congr hcongr, probBool_const_false]
      · simp only [hy, hlt, lt_self_iff_false, ↓reduceIte, ↓reduceDIte]
        have hcongr : ∀ c, walkEvent H h c (2 * H) y = false := fun c => by rw [walkEvent]; simp [hy, hlt]
        rw [probBool_congr hcongr, probBool_const_false]
  | succ d ih =>
    intro y
    have hklt : k < 2 * H := by omega
    rw [walkR]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte]
      have hcongr : ∀ c, walkEvent H h c k y = true := fun c => by rw [walkEvent]; simp [hy]
      rw [probBool_congr hcongr, probBool_const_true]
    · by_cases hlt : h k < y
      · simp only [hy, hlt, ↓reduceIte]
        have hcongr : ∀ c, walkEvent H h c k y = false := fun c => by rw [walkEvent]; simp [hy, hlt]
        rw [probBool_congr hcongr, probBool_const_false]
      · simp only [hy, hlt, hklt, ↓reduceIte, ↓reduceDIte]
        have hidx_lt : ((h k - y) / 2).toNat < coinSlots H := by
          have hlip := hv.lipschitz 0 k (Nat.zero_le k) hk
          rw [hv.zero_eq, sub_zero] at hlip
          have hhk : h k ≤ (k : ℤ) := (abs_le.mp hlip).2
          have htoNat : ((h k - y) / 2).toNat ≤ 2 * H := by omega
          have hcs := two_mul_lt_coinSlots H
          omega
        have hsplit : ∀ c, walkEvent H h c k y =
            if c ⟨k, by omega⟩ ⟨((h k - y) / 2).toNat, hidx_lt⟩
            then walkEvent H h c (k + 1) (y - 1)
            else walkEvent H h c (k + 1) (y + 1) := by
          intro c
          conv_lhs => rw [walkEvent]
          simp only [hy, hlt, hklt, hidx_lt, ↓reduceIte, ↓reduceDIte]
          cases c ⟨k, by omega⟩ ⟨((h k - y) / 2).toNat, hidx_lt⟩ <;> rfl
        have hcond := probBool_cond_coin ⟨k, by omega⟩ ⟨((h k - y) / 2).toNat, hidx_lt⟩
          (fun c => walkEvent H h c k y)
          (fun c => walkEvent H h c (k + 1) (y + 1))
          (fun c => walkEvent H h c (k + 1) (y - 1))
          hsplit
          (fun c b => by
            apply walkEvent_indep H h _ _ (k + 1) (by omega)
            intro j r hj
            apply updateCoin_of_ne
            left; intro heq
            have : j.val = k := congrArg Fin.val heq; omega)
          (fun c b => by
            apply walkEvent_indep H h _ _ (k + 1) (by omega)
            intro j r hj
            apply updateCoin_of_ne
            left; intro heq
            have : j.val = k := congrArg Fin.val heq; omega)
        rw [hcond, ih (k + 1) (by omega) (by omega) (y + 1),
          ih (k + 1) (by omega) (by omega) (y - 1)]
        ring

theorem fictTerm_hitZero_eq_walkEvent {H i : ℕ} {h : ℕ → ℤ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i)
    (c : Coins (2 * H + 1) (coinSlots H)) {st : FictState}
    (hinv : FictInv H i (lowerProf h i) c st) (hd : st.pos ≤ i) :
    st.hitZero = walkEvent H h c (i + 1) (h i - 1) := by
  have hle_i := hp.le_end
  have hi2 : i < 2 * H := hp.pos_lt_end hv hpos
  have hN1 : st.used (i + 1) = 1 := by
    have hds := hinv.done_slope hd
    have hp1 := hinv.prof_eq (i + 1) (by omega)
    have hp0 := hinv.prof_eq i hle_i
    have hui := hinv.used_le_i i le_rfl
    have hr := hp.right_down hi2
    simp only [lowerProf, if_true, show i + 1 ≠ i by omega, if_false] at hp1 hp0
    omega
  have hy_step : ∀ k, i < k → (hk2 : k < 2 * H) → 0 < st.used k →
      ∃ hu : st.used k - 1 < coinSlots H,
        (h (k + 1) - 2 * (st.used (k + 1) : ℤ) + 2) - (h k - 2 * (st.used k : ℤ) + 2) =
          if c ⟨k, by omega⟩ ⟨st.used k - 1, hu⟩ then -1 else 1 := by
    intro k hik hk2 huz
    obtain ⟨_, hpos_sl⟩ := hinv.slope_lt k hik hk2 (by omega)
    obtain ⟨hu, hsl⟩ := hpos_sl huz
    refine ⟨hu, ?_⟩
    have hpk := hinv.prof_eq k (by omega)
    have hpk1 := hinv.prof_eq (k + 1) (by omega)
    simp only [lowerProf, show k ≠ i by omega, show k + 1 ≠ i by omega, if_false] at hpk hpk1
    omega
  have hwalk_from : ∀ k, i < k → k ≤ 2 * H →
      walkEvent H h c k (h k - 2 * (st.used k : ℤ) + 2) =
        decide (∃ j, k ≤ j ∧ j ≤ 2 * H ∧ 0 < st.used j ∧ h j - 2 * (st.used j : ℤ) + 2 ≤ 0) := by
    intro k hik hk
    induction hdiff : 2 * H - k generalizing k with
    | zero =>
      have hkeq : k = 2 * H := by omega
      subst hkeq
      rw [walkEvent]
      have hend := hv.end_eq
      by_cases huz : 0 < st.used (2 * H)
      · have hle0 : h (2 * H) - 2 * (st.used (2 * H) : ℤ) + 2 ≤ 0 := by omega
        rw [if_pos hle0]
        symm; rw [decide_eq_true_eq]
        exact ⟨2 * H, le_rfl, le_rfl, huz, hle0⟩
      · have hu0 : st.used (2 * H) = 0 := by omega
        have hgt0 : ¬ (h (2 * H) - 2 * (st.used (2 * H) : ℤ) + 2 ≤ 0) := by omega
        have hgt_h : h (2 * H) < h (2 * H) - 2 * (st.used (2 * H) : ℤ) + 2 := by omega
        rw [if_neg hgt0, if_pos hgt_h]
        symm; rw [decide_eq_false_iff_not]
        rintro ⟨j, hj1, hj2, hjpos, _⟩
        have : j = 2 * H := by omega
        subst this; omega
    | succ d ih =>
      have hklt : k < 2 * H := by omega
      rw [walkEvent]
      by_cases hle0 : h k - 2 * (st.used k : ℤ) + 2 ≤ 0
      · rw [if_pos hle0]
        have huz : 0 < st.used k := by
          have hg := hv.ge_neg_one k hk
          omega
        symm; rw [decide_eq_true_eq]
        exact ⟨k, le_rfl, hk, huz, hle0⟩
      · by_cases hu0 : st.used k = 0
        · have hgt_h : h k < h k - 2 * (st.used k : ℤ) + 2 := by omega
          rw [if_neg hle0, if_pos hgt_h]
          have hall0 : ∀ j, k ≤ j → j ≤ 2 * H → st.used j = 0 := by
            intro j hkj hj2
            induction j, hkj using Nat.le_induction with
            | base => exact hu0
            | succ m hkm ihm =>
              have hum := ihm (by omega)
              exact (hinv.slope_lt m (by omega) (by omega) (by omega)).1 hum
          symm; rw [decide_eq_false_iff_not]
          rintro ⟨j, hj1, hj2, hjpos, _⟩
          have := hall0 j hj1 hj2; omega
        · have huz : 0 < st.used k := by omega
          have hle_h : ¬ (h k < h k - 2 * (st.used k : ℤ) + 2) := by omega
          rw [if_neg hle0, if_neg hle_h, dif_pos hklt]
          obtain ⟨hu_lt, hstep⟩ := hy_step k hik hklt huz
          have hidx_eq : ((h k - (h k - 2 * (st.used k : ℤ) + 2)) / 2).toNat = st.used k - 1 := by omega
          simp only [hidx_eq, hu_lt, ↓reduceDIte]
          have hy_next :
              (if c ⟨k, by omega⟩ ⟨st.used k - 1, hu_lt⟩
                then (h k - 2 * (st.used k : ℤ) + 2) - 1
                else (h k - 2 * (st.used k : ℤ) + 2) + 1) =
              h (k + 1) - 2 * (st.used (k + 1) : ℤ) + 2 := by
            cases hb : c ⟨k, by omega⟩ ⟨st.used k - 1, hu_lt⟩ <;> simp [hb] at hstep ⊢ <;> omega
          rw [hy_next, ih (k + 1) (by omega) (by omega) (by omega)]
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨j, hj1, hj2, hjpos, hjle⟩
            exact ⟨j, by omega, hj2, hjpos, hjle⟩
          · rintro ⟨j, hj1, hj2, hjpos, hjle⟩
            have hne : j ≠ k := by intro heq; subst heq; omega
            exact ⟨j, by omega, hj2, hjpos, hjle⟩
  have h1 := hwalk_from (i + 1) (by omega) (by omega)
  have hy1 : h (i + 1) - 2 * (st.used (i + 1) : ℤ) + 2 = h i - 1 := by
    have hr := hp.right_down hi2
    omega
  rw [hy1] at h1
  rw [h1]
  rw [Bool.eq_iff_iff, hinv.hit_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hij, hj2, hjpos, hjle⟩
    simp only [lowerProf, show j ≠ i by omega, if_false] at hjle
    exact ⟨j, by omega, hj2, hjpos, by omega⟩
  · rintro ⟨j, hj1, hj2, hjpos, hjle⟩
    refine ⟨j, by omega, hj2, hjpos, ?_⟩
    simp only [lowerProf, show j ≠ i by omega, if_false]
    omega

theorem up_valleyWordOf_right {H i : ℕ} {h : ℕ → ℤ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) :
    up ⟨i, by have := hp.le_end; omega⟩
      (valleyWordOf H (lowerProf h i) (climbRight H (lowerProf h i) i)) =
      walkR H h (i + 1) (h i - 1) := by
  have hle_i := hp.le_end
  have hv0 := lowerProf_valid hv hp hpos
  obtain ⟨_, hpR⟩ := climbRight_lowerProf_peak hv hp hpos
  let N := (2 * H + 1) * (2 * H) + 1
  have hu_bound : ∀ j, j ≤ 2 * H → (0 : ℕ) + pot H (lowerProf h i) < coinSlots H := by
    intro _ _
    have hp_le := pot_le_bound hv0
    unfold coinSlots; omega
  rw [← probBool_evalUp H i hle_i (lowerProf h i) (climbRight H (lowerProf h i) i) (fun _ => 0)
    hv0 hpR hu_bound]
  rw [← probBool_walkEvent H h hv (i + 1) (by have := hp.pos_lt_end hv hpos; omega) (h i - 1)]
  apply probBool_congr
  intro c
  let st0 : FictState := ⟨lowerProf h i, climbRight H (lowerProf h i) i, fun _ => 0, false⟩
  have hinv0 := FictInv.init hv hp hpos c
  have hinvN := FictInv.run hv hp hpos c N st0 hinv0
  have hterm : (fictRun H i c N st0).pos ≤ i := by
    apply fictRun_terminates hv hp hpos c N st0 hinv0
    have hz : usedSum H st0 = 0 := by simp [usedSum, st0]
    rw [hz]; omega
  rw [evalUp_eq_fictRun_hitZero hle_i c N st0 rfl hv0 hpR hterm]
  exact fictTerm_hitZero_eq_walkEvent hv hp hpos c hinvN hterm

theorem up_valleyWordOf_tail {H i : ℕ} {h : ℕ → ℤ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) :
    up ⟨i, by have := hp.le_end; omega⟩
      (.mix halfPrice
        (valleyWordOf H (lowerProf h i) (climbLeft (lowerProf h i) i))
        (valleyWordOf H (lowerProf h i) (climbRight H (lowerProf h i) i))) =
      walkR H h i (h i) := by
  have hle_i := hp.le_end
  have hi2 : i < 2 * H := hp.pos_lt_end hv hpos
  obtain ⟨hL_lt, hpL⟩ := climbLeft_lowerProf_peak hv hp hpos
  have hup_left :
      up ⟨i, by omega⟩ (valleyWordOf H (lowerProf h i) (climbLeft (lowerProf h i) i)) = 0 := by
    by_cases hpL_pos : 0 < lowerProf h i (climbLeft (lowerProf h i) i)
    · rw [valleyWordOf_pos hpL.le_end hpL_pos]
      simp [up, surv, Fin.lt_def, show ¬ (i < climbLeft (lowerProf h i) i) by omega]
    · have hz : lowerProf h i (climbLeft (lowerProf h i) i) = 0 := by have := hpL.nonneg; omega
      rw [valleyWordOf_zero hpL.le_end hz]
      simp [up, surv, Fin.lt_def, show ¬ (i < climbLeft (lowerProf h i) i) by omega]
  change (1 - halfPrice.val) * up ⟨i, by omega⟩ _ + halfPrice.val * up ⟨i, by omega⟩ _ = _
  rw [hup_left, up_valleyWordOf_right hv hp hpos]
  conv_rhs => rw [walkR]
  have hnpos : ¬ (h i ≤ 0) := by omega
  have hnlt : ¬ (h i < h i) := lt_irrefl _
  simp [hnpos, hnlt, hi2]
  have hright0 : walkR H h (i + 1) (h i + 1) = 0 := by
    rw [walkR]
    have hr := hp.right_down hi2
    have h1 : ¬ (h i + 1 ≤ 0) := by omega
    have h2 : h (i + 1) < h i + 1 := by omega
    simp [h1, h2]
  rw [hright0]
  have hhp : halfPrice.val = (1 : ℝ) / 2 := rfl
  rw [hhp]
  ring

/-! Reflection symmetry of `valleyWordOf` to deduce `down` from `up`. -/

theorem climbRight_revProf {H : ℕ} {h : ℕ → ℤ} :
    ∀ k ≤ 2 * H, climbRight H (revProf H h) (2 * H - k) = 2 * H - climbLeft h k := by
  intro k hk
  induction k with
  | zero =>
    rw [climbLeft, climbRight]
    simp
  | succ k ih =>
    conv_lhs => rw [climbRight]
    conv_rhs => rw [climbLeft]
    have hlt : 2 * H - (k + 1) < 2 * H := by omega
    have heq1 : 2 * H - (2 * H - (k + 1)) = k + 1 := by omega
    have heq2 : 2 * H - (k + 1) + 1 = 2 * H - k := by omega
    have heq3 : 2 * H - (2 * H - k) = k := by omega
    simp only [Nat.succ_pos, ↓reduceDIte, hlt, Nat.add_sub_cancel, revProf, heq1, heq2, heq3]
    split_ifs with hup
    · exact ih (by omega)
    · rfl

theorem climbLeft_revProf {H : ℕ} {h : ℕ → ℤ} :
    ∀ k ≤ 2 * H, climbLeft (revProf H h) (2 * H - k) = 2 * H - climbRight H h k := by
  intro k hk
  have hrev_rev : ∀ j ≤ 2 * H, revProf H (revProf H h) j = h j := by
    intro j hj
    simp [revProf, show 2 * H - (2 * H - j) = j by omega]
  have h1 := climbRight_revProf (H := H) (h := revProf H h) (2 * H - k) (by omega)
  rw [show 2 * H - (2 * H - k) = k by omega, climbRight_congr hrev_rev k hk] at h1
  have hle : climbLeft (revProf H h) (2 * H - k) ≤ 2 * H - k := by
    induction (2 * H - k) with
    | zero => rw [climbLeft]; simp
    | succ m ihm =>
      rw [climbLeft]
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      split_ifs <;> omega
  omega

theorem surv_valleyWordOf_revProf (H : ℕ) :
    ∀ (h : ℕ → ℤ) (i : ℕ) (P : Fin (2 * H + 1) → Prop),
      ValidProf H h → IsPeak H h i →
      surv P (valleyWordOf H (revProf H h) (2 * H - i)) =
        surv (fun j => P ⟨2 * H - j.val, by omega⟩) (valleyWordOf H h i) := by
  intro h i P hv hp
  induction hpot : pot H h using Nat.strong_induction_on generalizing h i with
  | h p ih =>
    have hi : i ≤ 2 * H := hp.le_end
    have hrev_hi : 2 * H - i ≤ 2 * H := by omega
    have hrev_val : revProf H h (2 * H - i) = h i := by
      simp [revProf, show 2 * H - (2 * H - i) = i by omega]
    by_cases hpos : 0 < h i
    · have hrev_pos : 0 < revProf H h (2 * H - i) := by omega
      rw [valleyWordOf_pos hi hpos, valleyWordOf_pos hrev_hi hrev_pos]
      have hlower_rev :
          ∀ j ≤ 2 * H, lowerProf (revProf H h) (2 * H - i) j = revProf H (lowerProf h i) j := by
        intro j hj
        unfold lowerProf revProf
        by_cases hji : j = 2 * H - i
        · subst hji; simp [show 2 * H - (2 * H - i) = i by omega]
        · simp [hji, show 2 * H - j ≠ i by omega]
      have hvw_eq_L :
          valleyWordOf H (lowerProf (revProf H h) (2 * H - i))
            (climbLeft (lowerProf (revProf H h) (2 * H - i)) (2 * H - i)) =
          valleyWordOf H (revProf H (lowerProf h i)) (2 * H - climbRight H (lowerProf h i) i) := by
        rw [climbLeft_congr hlower_rev (2 * H - i) hrev_hi, climbLeft_revProf i hi]
        exact valleyWordOf_congr hlower_rev _
      have hvw_eq_R :
          valleyWordOf H (lowerProf (revProf H h) (2 * H - i))
            (climbRight H (lowerProf (revProf H h) (2 * H - i)) (2 * H - i)) =
          valleyWordOf H (revProf H (lowerProf h i)) (2 * H - climbLeft (lowerProf h i) i) := by
        rw [climbRight_congr hlower_rev (2 * H - i) hrev_hi, climbRight_revProf i hi]
        exact valleyWordOf_congr hlower_rev _
      simp only [surv, halfPrice]
      split_ifs with hP
      · rw [hvw_eq_L, hvw_eq_R]
        have hv' := lowerProf_valid hv hp hpos
        have hpL := (climbLeft_lowerProf_peak hv hp hpos).2
        have hpR := (climbRight_lowerProf_peak hv hp hpos).2
        have hdec := pot_lowerProf hi hpos
        rw [ih (pot H (lowerProf h i)) (by omega) (lowerProf h i) _ hv' hpR rfl,
          ih (pot H (lowerProf h i)) (by omega) (lowerProf h i) _ hv' hpL rfl]
        ring
      · rfl
    · have hz : h i = 0 := by have := hp.nonneg; omega
      have hrev_hz : revProf H h (2 * H - i) = 0 := by omega
      rw [valleyWordOf_zero hi hz, valleyWordOf_zero hrev_hi hrev_hz]
      simp [surv]

theorem down_valleyWordOf_left {H i : ℕ} {h : ℕ → ℤ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) :
    down ⟨i, by have := hp.le_end; omega⟩
      (valleyWordOf H (lowerProf h i) (climbLeft (lowerProf h i) i)) =
      walkL h (i - 1) (h i - 1) := by
  have hi : i ≤ 2 * H := hp.le_end
  have hi0 : 0 < i := hp.pos_gt_zero hv hpos
  have hv_rev := revProf_valid hv
  have hp_rev := revProf_peak hp
  have hpos_rev : 0 < revProf H h (2 * H - i) := by
    simp [revProf, show 2 * H - (2 * H - i) = i by omega]; exact hpos
  have hup := up_valleyWordOf_right hv_rev hp_rev hpos_rev
  have hrev_h : revProf H h (2 * H - i) = h i := by
    simp [revProf, show 2 * H - (2 * H - i) = i by omega]
  rw [hrev_h] at hup
  rw [walkL_eq_walkR_revProf H h (i - 1) (by omega) (h i - 1)]
  have heq_idx : 2 * H - (i - 1) = 2 * H - i + 1 := by omega
  rw [heq_idx, ← hup]
  have hv' := lowerProf_valid hv hp hpos
  have hpL := (climbLeft_lowerProf_peak hv hp hpos).2
  have hsurv := surv_valleyWordOf_revProf H (lowerProf h i) (climbLeft (lowerProf h i) i)
    (fun j => (⟨2 * H - i, by omega⟩ : Fin (2 * H + 1)) < j) hv' hpL
  have hpred : (fun j : Fin (2 * H + 1) =>
      (⟨2 * H - i, by omega⟩ : Fin (2 * H + 1)) < ⟨2 * H - j.val, by omega⟩) =
      (fun j : Fin (2 * H + 1) => j < ⟨i, by omega⟩) := by
    funext j; apply propext; simp only [Fin.lt_def]; omega
  rw [hpred] at hsurv
  change surv (fun j => j < ⟨i, by omega⟩) _ = up _ _
  rw [← hsurv]
  unfold up
  congr 1
  have hlower_rev :
      ∀ j ≤ 2 * H, lowerProf (revProf H h) (2 * H - i) j = revProf H (lowerProf h i) j := by
    intro j hj
    unfold lowerProf revProf
    by_cases hji : j = 2 * H - i
    · subst hji; simp [show 2 * H - (2 * H - i) = i by omega]
    · simp [hji, show 2 * H - j ≠ i by omega]
  rw [climbRight_congr hlower_rev (2 * H - i) (by omega), climbRight_revProf i hi]
  exact (valleyWordOf_congr hlower_rev _).symm

theorem down_valleyWordOf_tail {H i : ℕ} {h : ℕ → ℤ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) :
    down ⟨i, by have := hp.le_end; omega⟩
      (.mix halfPrice
        (valleyWordOf H (lowerProf h i) (climbLeft (lowerProf h i) i))
        (valleyWordOf H (lowerProf h i) (climbRight H (lowerProf h i) i))) =
      walkL h i (h i) := by
  have hle_i := hp.le_end
  have hi0 : 0 < i := hp.pos_gt_zero hv hpos
  obtain ⟨hR_gt, hpR⟩ := climbRight_lowerProf_peak hv hp hpos
  have hdown_right :
      down ⟨i, by omega⟩ (valleyWordOf H (lowerProf h i) (climbRight H (lowerProf h i) i)) = 0 := by
    by_cases hpR_pos : 0 < lowerProf h i (climbRight H (lowerProf h i) i)
    · rw [valleyWordOf_pos hpR.le_end hpR_pos]
      simp [down, surv, Fin.lt_def, show ¬ (climbRight H (lowerProf h i) i < i) by omega]
    · have hz : lowerProf h i (climbRight H (lowerProf h i) i) = 0 := by have := hpR.nonneg; omega
      rw [valleyWordOf_zero hpR.le_end hz]
      simp [down, surv, Fin.lt_def, show ¬ (climbRight H (lowerProf h i) i < i) by omega]
  change (1 - halfPrice.val) * down ⟨i, by omega⟩ _ + halfPrice.val * down ⟨i, by omega⟩ _ = _
  rw [hdown_right, down_valleyWordOf_left hv hp hpos]
  conv_rhs => rw [walkL]
  have hnpos : ¬ (h i ≤ 0) := by omega
  have hnlt : ¬ (h i < h i) := lt_irrefl _
  simp [hnpos, hnlt, hi0]
  have hright0 : walkL h (i - 1) (h i + 1) = 0 := by
    rw [walkL]
    have hl := hp.left_down hi0
    have h1 : ¬ (h i + 1 ≤ 0) := by omega
    have h2 : h (i - 1) < h i + 1 := by omega
    simp [h1, h2]
  rw [hright0]
  have hhp : halfPrice.val = (1 : ℝ) / 2 := rfl
  rw [hhp]
  ring

end Directional

/-! ## Section 4: Slope-Space Counting, Potential Step, Mark Accounting & Exact Score -/

section Accounting

/-- Finite slope space: `2 * H` independent fair ±1 steps. -/
abbrev Slopes (H : ℕ) := Fin (2 * H) → Bool

/-- Cumulative simple symmetric walk starting at `0`. -/
def walkPos (H : ℕ) (σ : Slopes H) : ℕ → ℤ
  | 0 => 0
  | j + 1 => walkPos H σ j + if hj : j < 2 * H then (if σ ⟨j, hj⟩ then 1 else -1) else 0

theorem walkPos_step {H : ℕ} (σ : Slopes H) {j : ℕ} (hj : j < 2 * H) :
    walkPos H σ (j + 1) - walkPos H σ j = if σ ⟨j, hj⟩ then 1 else -1 := by
  simp [walkPos, hj]

theorem walkPos_parity (H : ℕ) (σ : Slopes H) :
    ∀ j ≤ 2 * H, (walkPos H σ j - (j : ℤ)) % 2 = 0 := by
  intro j hj
  induction j with
  | zero => simp [walkPos]
  | succ j ih =>
    have hjlt : j < 2 * H := by omega
    have hprev := ih (by omega)
    have hst := walkPos_step σ hjlt
    cases h : σ ⟨j, hjlt⟩ <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hst <;> omega

theorem validProf_parity {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) :
    ∀ j ≤ 2 * H, (h j - (j : ℤ)) % 2 = 0 := by
  intro j hj
  induction j with
  | zero => simp [hv.zero_eq]
  | succ j ih =>
    have hjlt : j < 2 * H := by omega
    have hprev := ih (by omega)
    rcases hv.unit_step j hjlt with hup | hdn <;> omega

theorem validProf_lipschitz {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) :
    ∀ a b, a ≤ b → b ≤ 2 * H → |h b - h a| ≤ (b - a : ℤ) := by
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hprev := ih (by omega)
    rcases hv.unit_step m (by omega) with hup | hdn
    · rw [abs_le] at hprev ⊢; omega
    · rw [abs_le] at hprev ⊢; omega

theorem walkPos_lipschitz {H : ℕ} (σ : Slopes H) :
    ∀ a b, a ≤ b → b ≤ 2 * H → |walkPos H σ b - walkPos H σ a| ≤ (b - a : ℤ) := by
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hprev := ih (by omega)
    have hst := walkPos_step σ (by omega : m < 2 * H)
    cases h : σ ⟨m, by omega⟩ <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hst
    · rw [abs_le] at hprev ⊢; omega
    · rw [abs_le] at hprev ⊢; omega

theorem walkPos_diff_congr {H : ℕ} {σ1 σ2 : Slopes H} {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ 2 * H)
    (hagree : ∀ t : Fin (2 * H), a ≤ t.val → t.val < b → σ1 t = σ2 t) :
    walkPos H σ1 b - walkPos H σ1 a = walkPos H σ2 b - walkPos H σ2 a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hprev := ih (by omega) (fun t ht1 ht2 => hagree t ht1 (by omega))
    have hst1 := walkPos_step σ1 (by omega : m < 2 * H)
    have hst2 := walkPos_step σ2 (by omega : m < 2 * H)
    have hm_eq := hagree ⟨m, by omega⟩ hm (by simp)
    rw [hm_eq] at hst1
    omega

/-- Conditioning on a single slope coordinate in `Slopes H`. -/
theorem probBool_cond_slope {H : ℕ} (idx : Fin (2 * H))
    (f g0 g1 : Slopes H → Bool)
    (hsplit : ∀ σ, f σ = if σ idx then g1 σ else g0 σ)
    (hg0 : ∀ σ b, g0 (Function.update σ idx b) = g0 σ)
    (hg1 : ∀ σ b, g1 (Function.update σ idx b) = g1 σ) :
    probBool f = (probBool g0 + probBool g1) / 2 := by
  have hsum : ∀ h : Slopes H → Bool,
      (∀ σ b, h (Function.update σ idx b) = h σ) →
      ∀ b : Bool,
        (∑ σ : Slopes H, if σ idx = b ∧ h σ = true then (1 : ℝ) else 0) =
        (∑ σ : Slopes H, if h σ = true then (1 : ℝ) else 0) / 2 := by
    intro h hh b
    have hbij :
        (∑ σ : Slopes H, if σ idx = b ∧ h σ = true then (1 : ℝ) else 0) =
        (∑ σ : Slopes H, if σ idx = (!b) ∧ h σ = true then (1 : ℝ) else 0) := by
      refine Fintype.sum_equiv
        { toFun := fun σ => Function.update σ idx (!σ idx)
          invFun := fun σ => Function.update σ idx (!σ idx)
          left_inv := fun σ => by
            funext t
            by_cases ht : t = idx
            · subst ht; simp
            · simp [ht]
          right_inv := fun σ => by
            funext t
            by_cases ht : t = idx
            · subst ht; simp
            · simp [ht] } _ _ ?_
      intro σ
      have hupd : h (Function.update σ idx (!σ idx)) = h σ := hh σ (!σ idx)
      simp only [Equiv.coe_fn_mk, Function.update_self, hupd]
      cases hσ : σ idx <;> cases b <;> simp
    have htot :
        (∑ σ : Slopes H, if σ idx = b ∧ h σ = true then (1 : ℝ) else 0) +
        (∑ σ : Slopes H, if σ idx = (!b) ∧ h σ = true then (1 : ℝ) else 0) =
        ∑ σ : Slopes H, if h σ = true then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      cases hσ : σ idx <;> cases b <;> cases hhσ : h σ <;> simp
    linarith
  unfold probBool
  have hsplit_sum :
      (∑ σ : Slopes H, if f σ = true then (1 : ℝ) else 0) =
      (∑ σ : Slopes H, if σ idx = false ∧ g0 σ = true then (1 : ℝ) else 0) +
      (∑ σ : Slopes H, if σ idx = true ∧ g1 σ = true then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [hsplit σ]
    cases hσ : σ idx <;> simp
  rw [hsplit_sum, hsum g0 hg0 false, hsum g1 hg1 true]
  ring

/-- Independence of events depending on `< i` vs `≥ i` in `Slopes H`. -/
theorem probBool_and_split {H i : ℕ} (hi : i ≤ 2 * H)
    (fL fR : Slopes H → Bool)
    (hfL : ∀ σ1 σ2, (∀ t : Fin (2 * H), t.val < i → σ1 t = σ2 t) → fL σ1 = fL σ2)
    (hfR : ∀ σ1 σ2, (∀ t : Fin (2 * H), i ≤ t.val → σ1 t = σ2 t) → fR σ1 = fR σ2) :
    probBool (fun σ => fL σ && fR σ) = probBool fL * probBool fR := by
  let splitEquiv : Slopes H ≃ (Fin i → Bool) × (Fin (2 * H - i) → Bool) :=
    { toFun := fun σ => (fun a => σ ⟨a.val, by omega⟩, fun b => σ ⟨i + b.val, by omega⟩)
      invFun := fun p t =>
        if ht : t.val < i then p.1 ⟨t.val, ht⟩ else p.2 ⟨t.val - i, by omega⟩
      left_inv := fun σ => by
        funext t
        by_cases ht : t.val < i
        · simp only [ht, ↓reduceDIte]
        · simp only [ht, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun p => by
        ext a
        · simp only [a.isLt, ↓reduceDIte]
        · have hnot : ¬ (i + a.val < i) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left] }
  let gL : (Fin i → Bool) → Bool := fun a => fL (splitEquiv.symm (a, fun _ => false))
  let gR : (Fin (2 * H - i) → Bool) → Bool := fun b => fR (splitEquiv.symm (fun _ => false, b))
  have hL : ∀ σ, fL σ = gL (splitEquiv σ).1 := by
    intro σ
    apply hfL
    intro t ht
    simp [splitEquiv, ht]
  have hR : ∀ σ, fR σ = gR (splitEquiv σ).2 := by
    intro σ
    apply hfR
    intro t ht
    have hnot : ¬ (t.val < i) := by omega
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  have hcard : (Fintype.card (Slopes H) : ℝ) =
      (Fintype.card (Fin i → Bool) : ℝ) * (Fintype.card (Fin (2 * H - i) → Bool) : ℝ) := by
    have := Fintype.card_congr splitEquiv
    rw [Fintype.card_prod] at this
    exact_mod_cast this
  have hsumL : (∑ σ : Slopes H, if fL σ = true then (1 : ℝ) else 0) =
      (∑ a : Fin i → Bool, if gL a = true then (1 : ℝ) else 0) *
      (Fintype.card (Fin (2 * H - i) → Bool) : ℝ) := by
    calc (∑ σ : Slopes H, if fL σ = true then (1 : ℝ) else 0)
        = ∑ p : (Fin i → Bool) × (Fin (2 * H - i) → Bool), if gL p.1 = true then (1 : ℝ) else 0 := by
          refine Fintype.sum_equiv splitEquiv _ _ (fun σ => by rw [hL σ])
      _ = ∑ a : Fin i → Bool, ∑ _b : Fin (2 * H - i) → Bool, if gL a = true then (1 : ℝ) else 0 :=
          Fintype.sum_prod_type _
      _ = (∑ a : Fin i → Bool, if gL a = true then (1 : ℝ) else 0) *
          (Fintype.card (Fin (2 * H - i) → Bool) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _; ring
  have hsumR : (∑ σ : Slopes H, if fR σ = true then (1 : ℝ) else 0) =
      (Fintype.card (Fin i → Bool) : ℝ) *
      (∑ b : Fin (2 * H - i) → Bool, if gR b = true then (1 : ℝ) else 0) := by
    calc (∑ σ : Slopes H, if fR σ = true then (1 : ℝ) else 0)
        = ∑ p : (Fin i → Bool) × (Fin (2 * H - i) → Bool), if gR p.2 = true then (1 : ℝ) else 0 := by
          refine Fintype.sum_equiv splitEquiv _ _ (fun σ => by rw [hR σ])
      _ = ∑ _a : Fin i → Bool, ∑ b : Fin (2 * H - i) → Bool, if gR b = true then (1 : ℝ) else 0 :=
          Fintype.sum_prod_type _
      _ = (Fintype.card (Fin i → Bool) : ℝ) *
          (∑ b : Fin (2 * H - i) → Bool, if gR b = true then (1 : ℝ) else 0) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsumLR : (∑ σ : Slopes H, if (fL σ && fR σ) = true then (1 : ℝ) else 0) =
      (∑ a : Fin i → Bool, if gL a = true then (1 : ℝ) else 0) *
      (∑ b : Fin (2 * H - i) → Bool, if gR b = true then (1 : ℝ) else 0) := by
    calc (∑ σ : Slopes H, if (fL σ && fR σ) = true then (1 : ℝ) else 0)
        = ∑ p : (Fin i → Bool) × (Fin (2 * H - i) → Bool),
            (if gL p.1 = true then (1 : ℝ) else 0) * (if gR p.2 = true then (1 : ℝ) else 0) := by
          refine Fintype.sum_equiv splitEquiv _ _ (fun σ => by
            rw [hL σ, hR σ]
            cases gL (splitEquiv σ).1 <;> cases gR (splitEquiv σ).2 <;> simp)
      _ = ∑ a : Fin i → Bool, ∑ b : Fin (2 * H - i) → Bool,
            (if gL a = true then (1 : ℝ) else 0) * (if gR b = true then (1 : ℝ) else 0) :=
          Fintype.sum_prod_type _
      _ = (∑ a : Fin i → Bool, if gL a = true then (1 : ℝ) else 0) *
          (∑ b : Fin (2 * H - i) → Bool, if gR b = true then (1 : ℝ) else 0) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
  unfold probBool
  rw [hsumLR, hsumL, hsumR, hcard]
  have hc1 : (Fintype.card (Fin i → Bool) : ℝ) ≠ 0 := by positivity
  have hc2 : (Fintype.card (Fin (2 * H - i) → Bool) : ℝ) ≠ 0 := by positivity
  field_simp [hc1, hc2]
  ring

/-- Right-moving walk event on `Slopes H`. -/
def walkREv (H : ℕ) (h : ℕ → ℤ) (k : ℕ) (y : ℤ) (σ : Slopes H) : Bool :=
  if y ≤ 0 then true
  else if h k < y then false
  else if hlt : k < 2 * H then
    walkREv H h (k + 1) (if σ ⟨k, hlt⟩ then y + 1 else y - 1) σ
  else false
termination_by 2 * H - k

/-- Left-moving walk event on `Slopes H`, consistent with `walkPos H σ`. -/
def walkLEv (H : ℕ) (h : ℕ → ℤ) (k : ℕ) (y : ℤ) (σ : Slopes H) : Bool :=
  if y ≤ 0 then true
  else if h k < y then false
  else if hpos : 0 < k then
    if hlt : k - 1 < 2 * H then
      walkLEv H h (k - 1) (if σ ⟨k - 1, hlt⟩ then y - 1 else y + 1) σ
    else false
  else false
termination_by k

theorem walkREv_congr {H : ℕ} {h : ℕ → ℤ} {k : ℕ} {y : ℤ} {σ1 σ2 : Slopes H}
    (hagree : ∀ t : Fin (2 * H), k ≤ t.val → σ1 t = σ2 t) :
    walkREv H h k y σ1 = walkREv H h k y σ2 := by
  induction hd : 2 * H - k generalizing k y with
  | zero =>
    conv_lhs => rw [walkREv]
    conv_rhs => rw [walkREv]
    have hnot : ¬ (k < 2 * H) := by omega
    simp [hnot]
  | succ d ih =>
    conv_lhs => rw [walkREv]
    conv_rhs => rw [walkREv]
    have hklt : k < 2 * H := by omega
    by_cases hy : y ≤ 0
    · simp [hy]
    · by_cases hlt : h k < y
      · simp [hy, hlt]
      · simp only [hy, hlt, hklt, ↓reduceIte, ↓reduceDIte]
        rw [hagree ⟨k, hklt⟩ (by simp)]
        exact ih (k := k + 1) (fun t ht => hagree t (by omega)) (by omega)

theorem walkLEv_congr {H : ℕ} {h : ℕ → ℤ} {k : ℕ} {y : ℤ} {σ1 σ2 : Slopes H}
    (hagree : ∀ t : Fin (2 * H), t.val < k → σ1 t = σ2 t) :
    walkLEv H h k y σ1 = walkLEv H h k y σ2 := by
  induction k generalizing y with
  | zero =>
    conv_lhs => rw [walkLEv]
    conv_rhs => rw [walkLEv]
    simp
  | succ k ih =>
    conv_lhs => rw [walkLEv]
    conv_rhs => rw [walkLEv]
    by_cases hy : y ≤ 0
    · simp [hy]
    · by_cases hlt : h (k + 1) < y
      · simp [hy, hlt]
      · simp only [hy, hlt, Nat.succ_pos, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel]
        by_cases hk2 : k < 2 * H
        · simp only [hk2, ↓reduceDIte]
          rw [hagree ⟨k, hk2⟩ (by simp)]
          exact ih (fun t ht => hagree t (by omega))
        · simp only [hk2, ↓reduceDIte]

theorem probBool_walkREv (H : ℕ) (h : ℕ → ℤ) :
    ∀ k y, probBool (walkREv H h k y) = walkR H h k y := by
  intro k y
  induction hd : 2 * H - k generalizing k y with
  | zero =>
    have hnot : ¬ (k < 2 * H) := by omega
    rw [walkR]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte]
      rw [probBool_congr (g := fun _ => true) (fun σ => by rw [walkREv]; simp [hy]), probBool_const_true]
    · by_cases hlt : h k < y
      · simp only [hy, hlt, ↓reduceIte]
        rw [probBool_congr (g := fun _ => false) (fun σ => by rw [walkREv]; simp [hy, hlt]), probBool_const_false]
      · simp only [hy, hlt, hnot, ↓reduceIte, ↓reduceDIte]
        rw [probBool_congr (g := fun _ => false) (fun σ => by rw [walkREv]; simp [hy, hlt, hnot]), probBool_const_false]
  | succ d ih =>
    have hklt : k < 2 * H := by omega
    rw [walkR]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte]
      rw [probBool_congr (g := fun _ => true) (fun σ => by rw [walkREv]; simp [hy]), probBool_const_true]
    · by_cases hlt : h k < y
      · simp only [hy, hlt, ↓reduceIte]
        rw [probBool_congr (g := fun _ => false) (fun σ => by rw [walkREv]; simp [hy, hlt]), probBool_const_false]
      · simp only [hy, hlt, hklt, ↓reduceIte, ↓reduceDIte]
        rw [probBool_cond_slope ⟨k, hklt⟩ (walkREv H h k y)
          (walkREv H h (k + 1) (y - 1)) (walkREv H h (k + 1) (y + 1))]
        · rw [ih (k + 1) (y - 1) (by omega), ih (k + 1) (y + 1) (by omega)]
        · intro σ; rw [walkREv]; simp only [hy, hlt, hklt, ↓reduceIte, ↓reduceDIte]
          cases σ ⟨k, hklt⟩ <;> simp
        · intro σ b
          exact walkREv_congr (fun t ht => Function.update_of_ne (by intro heq; subst heq; simp at ht) _ _)
        · intro σ b
          exact walkREv_congr (fun t ht => Function.update_of_ne (by intro heq; subst heq; simp at ht) _ _)

theorem probBool_walkLEv (H : ℕ) (h : ℕ → ℤ) :
    ∀ k ≤ 2 * H, ∀ y, probBool (walkLEv H h k y) = walkL h k y := by
  intro k hk y
  induction k generalizing y with
  | zero =>
    rw [walkL]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte]
      rw [probBool_congr (g := fun _ => true) (fun σ => by rw [walkLEv]; simp [hy]), probBool_const_true]
    · by_cases hlt : h 0 < y
      · simp only [hy, hlt, ↓reduceIte]
        rw [probBool_congr (g := fun _ => false) (fun σ => by rw [walkLEv]; simp [hy, hlt]), probBool_const_false]
      · simp only [hy, hlt, lt_irrefl, ↓reduceIte, ↓reduceDIte]
        rw [probBool_congr (g := fun _ => false) (fun σ => by rw [walkLEv]; simp [hy, hlt]), probBool_const_false]
  | succ k ih =>
    have hklt : k < 2 * H := by omega
    rw [walkL]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte]
      rw [probBool_congr (g := fun _ => true) (fun σ => by rw [walkLEv]; simp [hy]), probBool_const_true]
    · by_cases hlt : h (k + 1) < y
      · simp only [hy, hlt, ↓reduceIte]
        rw [probBool_congr (g := fun _ => false) (fun σ => by rw [walkLEv]; simp [hy, hlt]), probBool_const_false]
      · simp only [hy, hlt, Nat.succ_pos, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel]
        rw [probBool_cond_slope ⟨k, hklt⟩ (walkLEv H h (k + 1) y)
          (walkLEv H h k (y + 1)) (walkLEv H h k (y - 1))]
        · rw [ih (by omega) (y + 1), ih (by omega) (y - 1)]; ring
        · intro σ; rw [walkLEv]
          simp only [hy, hlt, Nat.succ_pos, hklt, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel]
          cases σ ⟨k, hklt⟩ <;> simp
        · intro σ b
          exact walkLEv_congr (fun t ht => Function.update_of_ne (by intro heq; subst heq; simp at ht) _ _)
        · intro σ b
          exact walkLEv_congr (fun t ht => Function.update_of_ne (by intro heq; subst heq; simp at ht) _ _)

/-- Explicit path characterization of `walkREv`. -/
theorem walkREv_iff (H : ℕ) (h : ℕ → ℤ) :
    ∀ k ≤ 2 * H, ∀ y σ,
      walkREv H h k y σ = true ↔
        ∃ t, k ≤ t ∧ t ≤ 2 * H ∧
          y + (walkPos H σ t - walkPos H σ k) ≤ 0 ∧
          ∀ j, k ≤ j → j < t →
            0 < y + (walkPos H σ j - walkPos H σ k) ∧
            y + (walkPos H σ j - walkPos H σ k) ≤ h j := by
  intro k hk y σ
  induction hd : 2 * H - k generalizing k y with
  | zero =>
    have hkeq : k = 2 * H := by omega
    subst hkeq
    rw [walkREv]
    simp only [lt_irrefl, ↓reduceDIte]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte, true_iff]
      exact ⟨2 * H, le_rfl, le_rfl, by omega, fun j hj1 hj2 => by omega⟩
    · by_cases hlt : h (2 * H) < y
      · simp only [hy, hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨t, ht1, ht2, ht0, _⟩
        have : t = 2 * H := by omega
        subst this; omega
      · simp only [hy, hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨t, ht1, ht2, ht0, _⟩
        have : t = 2 * H := by omega
        subst this; omega
  | succ d ih =>
    have hklt : k < 2 * H := by omega
    rw [walkREv]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte, true_iff]
      exact ⟨k, le_rfl, hk, by omega, fun j hj1 hj2 => by omega⟩
    · by_cases hlt : h k < y
      · simp only [hy, hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨t, ht1, _, ht0, hmid⟩
        by_cases htk : t = k
        · subst htk; omega
        · have := (hmid k le_rfl (by omega)).2; omega
      · simp only [hy, hlt, hklt, ↓reduceIte, ↓reduceDIte]
        rw [ih (k + 1) (by omega) _ (by omega)]
        have hst := walkPos_step σ hklt
        cases hσ : σ ⟨k, hklt⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hst ⊢
        · constructor
          · rintro ⟨t, ht1, ht2, ht0, hmid⟩
            refine ⟨t, by omega, ht2, by omega, fun j hj1 hj2 => ?_⟩
            by_cases hjk : j = k
            · subst hjk; omega
            · have := hmid j (by omega) hj2; omega
          · rintro ⟨t, ht1, ht2, ht0, hmid⟩
            have htk : k < t := by
              by_contra hc
              have : t = k := Nat.le_antisymm (Nat.not_lt.mp hc) ht1
              subst this; omega
            refine ⟨t, by omega, ht2, by omega, fun j hj1 hj2 => ?_⟩
            have := hmid j (by omega) hj2; omega
        · constructor
          · rintro ⟨t, ht1, ht2, ht0, hmid⟩
            refine ⟨t, by omega, ht2, by omega, fun j hj1 hj2 => ?_⟩
            by_cases hjk : j = k
            · subst hjk; omega
            · have := hmid j (by omega) hj2; omega
          · rintro ⟨t, ht1, ht2, ht0, hmid⟩
            have htk : k < t := by
              by_contra hc
              have : t = k := Nat.le_antisymm (Nat.not_lt.mp hc) ht1
              subst this; omega
            refine ⟨t, by omega, ht2, by omega, fun j hj1 hj2 => ?_⟩
            have := hmid j (by omega) hj2; omega

/-- Explicit path characterization of `walkLEv`. -/
theorem walkLEv_iff (H : ℕ) (h : ℕ → ℤ) :
    ∀ k ≤ 2 * H, ∀ y σ,
      walkLEv H h k y σ = true ↔
        ∃ s, s ≤ k ∧
          y + (walkPos H σ s - walkPos H σ k) ≤ 0 ∧
          ∀ j, s < j → j ≤ k →
            0 < y + (walkPos H σ j - walkPos H σ k) ∧
            y + (walkPos H σ j - walkPos H σ k) ≤ h j := by
  intro k hk y σ
  induction k generalizing y with
  | zero =>
    rw [walkLEv]
    simp only [lt_irrefl, ↓reduceDIte]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte, true_iff]
      exact ⟨0, le_rfl, by omega, fun j hj1 hj2 => by omega⟩
    · by_cases hlt : h 0 < y
      · simp only [hy, hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨s, hs, hs0, _⟩
        have : s = 0 := by omega
        subst this; omega
      · simp only [hy, hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨s, hs, hs0, _⟩
        have : s = 0 := by omega
        subst this; omega
  | succ k ih =>
    have hklt : k < 2 * H := by omega
    rw [walkLEv]
    by_cases hy : y ≤ 0
    · simp only [hy, ↓reduceIte, true_iff]
      exact ⟨k + 1, le_rfl, by omega, fun j hj1 hj2 => by omega⟩
    · by_cases hlt : h (k + 1) < y
      · simp only [hy, hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨s, hs, hs0, hmid⟩
        by_cases hsk : s = k + 1
        · subst hsk; omega
        · have := (hmid (k + 1) (by omega) le_rfl).2; omega
      · simp only [hy, hlt, Nat.succ_pos, hklt, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel]
        rw [ih (by omega) _]
        have hst := walkPos_step σ hklt
        cases hσ : σ ⟨k, hklt⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hst ⊢
        · constructor
          · rintro ⟨s, hs, hs0, hmid⟩
            refine ⟨s, by omega, by omega, fun j hj1 hj2 => ?_⟩
            by_cases hjk : j = k + 1
            · subst hjk; omega
            · have := hmid j hj1 (by omega); omega
          · rintro ⟨s, hs, hs0, hmid⟩
            have hsk : s < k + 1 := by
              by_contra hc
              have : s = k + 1 := Nat.le_antisymm hs (Nat.not_lt.mp hc)
              subst this; omega
            refine ⟨s, by omega, by omega, fun j hj1 hj2 => ?_⟩
            have := hmid j hj1 (by omega); omega
        · constructor
          · rintro ⟨s, hs, hs0, hmid⟩
            refine ⟨s, by omega, by omega, fun j hj1 hj2 => ?_⟩
            by_cases hjk : j = k + 1
            · subst hjk; omega
            · have := hmid j hj1 (by omega); omega
          · rintro ⟨s, hs, hs0, hmid⟩
            have hsk : s < k + 1 := by
              by_contra hc
              have : s = k + 1 := Nat.le_antisymm hs (Nat.not_lt.mp hc)
              subst this; omega
            refine ⟨s, by omega, by omega, fun j hj1 hj2 => ?_⟩
            have := hmid j hj1 (by omega); omega

/-- Completed run event starting at even site `2 * r` (`r < H`). -/
def runEv (H : ℕ) (h : ℕ → ℤ) (r : ℕ) (σ : Slopes H) : Bool :=
  if hr : 2 * r < 2 * H then
    σ ⟨2 * r, hr⟩ && walkREv H h (2 * r + 1) 1 σ
  else false

theorem probBool_runEv (H : ℕ) (h : ℕ → ℤ) {r : ℕ} (hr : r < H) :
    probBool (runEv H h r) = walkR H h (2 * r + 1) 1 / 2 := by
  have h2r : 2 * r < 2 * H := by omega
  rw [probBool_cond_slope ⟨2 * r, h2r⟩ (runEv H h r) (fun _ => false) (walkREv H h (2 * r + 1) 1)]
  · rw [probBool_const_false, probBool_walkREv, zero_add]
  · intro σ; unfold runEv; simp only [h2r, ↓reduceDIte]; cases σ ⟨2 * r, h2r⟩ <;> simp
  · intro _ _; rfl
  · intro σ b
    exact walkREv_congr (fun t ht => Function.update_of_ne (by intro heq; subst heq; simp at ht) _ _)

theorem completedRuns_eq_sum_probBool (H : ℕ) (h : ℕ → ℤ) :
    completedRuns H h = ∑ r ∈ Finset.range H, probBool (runEv H h r) := by
  unfold completedRuns
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  exact (probBool_runEv H h (Finset.mem_range.mp hr)).symm

/-- Explicit characterization of `runEv H h r σ = true`. -/
theorem runEv_iff {H : ℕ} {h : ℕ → ℤ} {r : ℕ} (hr : r < H) (σ : Slopes H) :
    runEv H h r σ = true ↔
      ∃ t, 2 * r + 1 < t ∧ t ≤ 2 * H ∧
        walkPos H σ t - walkPos H σ (2 * r) ≤ 0 ∧
        ∀ j, 2 * r < j → j < t →
          0 < walkPos H σ j - walkPos H σ (2 * r) ∧
          walkPos H σ j - walkPos H σ (2 * r) ≤ h j := by
  have h2r : 2 * r < 2 * H := by omega
  unfold runEv
  simp only [h2r, ↓reduceDIte, Bool.and_eq_true]
  rw [walkREv_iff H h (2 * r + 1) (by omega) 1 σ]
  have hst := walkPos_step σ h2r
  constructor
  · rintro ⟨hσ, t, ht1, ht2, ht0, hmid⟩
    simp only [hσ, ↓reduceIte] at hst
    have ht_gt : 2 * r + 1 < t := lt_of_le_of_ne ht1 (fun heq => by subst heq; omega)
    refine ⟨t, ht_gt, ht2, by omega, fun j hj1 hj2 => ?_⟩
    have := hmid j (by omega) hj2
    omega
  · rintro ⟨t, ht1, ht2, ht0, hmid⟩
    have h1 : 0 < walkPos H σ (2 * r + 1) - walkPos H σ (2 * r) :=
      (hmid (2 * r + 1) (by omega) ht1).1
    have hσ : σ ⟨2 * r, h2r⟩ = true := by
      cases h : σ ⟨2 * r, h2r⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hst; omega
      · rfl
    simp only [hσ, ↓reduceIte] at hst
    refine ⟨hσ, t, by omega, ht2, by omega, fun j hj1 hj2 => ?_⟩
    have := hmid j (by omega) hj2; omega

/-- Pointwise potential step on `Slopes H`: lowering peak `i` removes at most 1 run per `σ`,
and removes 1 iff both left and right walks from `(i, h i)` reach `0` under `h`. -/
theorem runEv_lowerProf_diff {H i : ℕ} {h : ℕ → ℤ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) (σ : Slopes H) :
    (∑ r ∈ Finset.range H, if runEv H h r σ = true then (1 : ℝ) else 0) -
    (∑ r ∈ Finset.range H, if runEv H (lowerProf h i) r σ = true then (1 : ℝ) else 0) =
    if (walkLEv H h i (h i) σ && walkREv H h i (h i) σ) = true then 1 else 0 := by
  have hi2 : i < 2 * H := hp.pos_lt_end hv hpos
  have hi0 : 0 < i := hp.pos_gt_zero hv hpos
  have hle_imp : ∀ r < H, runEv H (lowerProf h i) r σ = true → runEv H h r σ = true := by
    intro r hr hlow
    rw [runEv_iff hr] at hlow ⊢
    rcases hlow with ⟨t, ht1, ht2, ht0, hmid⟩
    refine ⟨t, ht1, ht2, ht0, fun j hj1 hj2 => ?_⟩
    have ⟨h1, h2⟩ := hmid j hj1 hj2
    refine ⟨h1, le_trans h2 ?_⟩
    unfold lowerProf
    split_ifs with hji
    · subst hji; omega
    · exact le_rfl
  -- Rewrite LHS as sum of indicators of (runEv h r ∧ ¬ runEv lowerProf r)
  have hdiff :
      (∑ r ∈ Finset.range H, if runEv H h r σ = true then (1 : ℝ) else 0) -
      (∑ r ∈ Finset.range H, if runEv H (lowerProf h i) r σ = true then (1 : ℝ) else 0) =
      ∑ r ∈ Finset.range H,
        if (runEv H h r σ = true ∧ runEv H (lowerProf h i) r σ = false) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hrH := Finset.mem_range.mp hr
    cases h1 : runEv H h r σ <;> cases h2 : runEv H (lowerProf h i) r σ
    · simp
    · exfalso; have := hle_imp r hrH h2; rw [h1] at this; exact Bool.false_ne_true this
    · simp
    · simp
  rw [hdiff]
  -- Helper: any r in the diff set corresponds to s = 2*r witnessing walkLEv and t witnessing walkREv
  have hchar : ∀ r < H,
      (runEv H h r σ = true ∧ runEv H (lowerProf h i) r σ = false) ↔
      (2 * r < i ∧
        walkPos H σ i - walkPos H σ (2 * r) = h i ∧
        (∀ j, 2 * r < j → j ≤ i →
          0 < walkPos H σ j - walkPos H σ (2 * r) ∧
          walkPos H σ j - walkPos H σ (2 * r) ≤ h j) ∧
        walkREv H h i (h i) σ = true) := by
    intro r hr
    constructor
    · rintro ⟨hrun, hnot⟩
      rw [runEv_iff hr] at hrun
      rcases hrun with ⟨t, ht1, ht2, ht0, hmid⟩
      have hbad : ∃ j, 2 * r < j ∧ j < t ∧ ¬ (walkPos H σ j - walkPos H σ (2 * r) ≤ lowerProf h i j) := by
        refine Classical.byContradiction (fun hall => ?_)
        push_neg at hall
        have hlow : runEv H (lowerProf h i) r σ = true := by
          rw [runEv_iff hr]
          exact ⟨t, ht1, ht2, ht0, fun j hj1 hj2 => ⟨(hmid j hj1 hj2).1, hall j hj1 hj2⟩⟩
        rw [hlow] at hnot; exact Bool.false_ne_true hnot.symm
      rcases hbad with ⟨j0, hj0_1, hj0_2, hj0_gt⟩
      have hj0_eq : j0 = i := by
        by_cases hne : j0 = i
        · exact hne
        · exfalso
          have hle := (hmid j0 hj0_1 hj0_2).2
          unfold lowerProf at hj0_gt
          simp only [hne, ↓reduceIte] at hj0_gt
          exact hj0_gt hle
      rw [hj0_eq] at hj0_1 hj0_2 hj0_gt
      have hle_i := (hmid i hj0_1 hj0_2).2
      simp only [lowerProf, ↓reduceIte] at hj0_gt
      have hpar_i := validProf_parity hv i (by omega)
      have hpar_wi := walkPos_parity H σ i (by omega)
      have hpar_wr := walkPos_parity H σ (2 * r) (by omega)
      have heq_i : walkPos H σ i - walkPos H σ (2 * r) = h i := by omega
      refine ⟨hj0_1, heq_i, fun j hj1 hj2 => hmid j hj1 (by omega), ?_⟩
      rw [walkREv_iff H h i (by omega) (h i) σ]
      refine ⟨t, by omega, ht2, by omega, fun j hj1 hj2 => ?_⟩
      have := hmid j (by omega) hj2; omega
    · rintro ⟨h2r_lt, heq_i, hleft, hright⟩
      rw [walkREv_iff H h i (by omega) (h i) σ] at hright
      rcases hright with ⟨t, ht1, ht2, ht0, hmidR⟩
      have ht_gt : i < t := lt_of_le_of_ne ht1 (fun heq => by subst heq; omega)
      constructor
      · rw [runEv_iff hr]
        refine ⟨t, by omega, ht2, by omega, fun j hj1 hj2 => ?_⟩
        by_cases hji : j ≤ i
        · exact hleft j hj1 hji
        · have := hmidR j (by omega) hj2; omega
      · cases hlow : runEv H (lowerProf h i) r σ
        · rfl
        · exfalso
          rw [runEv_iff hr] at hlow
          rcases hlow with ⟨t', ht'1, ht'2, ht'0, hmid'⟩
          by_cases hit' : i < t'
          · have hle' := (hmid' i h2r_lt hit').2
            simp only [lowerProf, ↓reduceIte] at hle'
            omega
          · have hpos' := (hleft t' (by omega) (by omega)).1
            omega
  cases hLR : (walkLEv H h i (h i) σ && walkREv H h i (h i) σ)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r hr
    have hrH := Finset.mem_range.mp hr
    split_ifs with hcond
    · exfalso
      obtain ⟨h2r_lt, heq_i, hleft, hright⟩ := (hchar r hrH).mp hcond
      have hL : walkLEv H h i (h i) σ = true := by
        rw [walkLEv_iff H h i (by omega) (h i) σ]
        exact ⟨2 * r, by omega, by omega, fun j hj1 hj2 => by
          have := hleft j hj1 hj2; omega⟩
      rw [hL, hright] at hLR
      simp at hLR
    · rfl
  · simp only [↓reduceIte]
    rw [Bool.and_eq_true] at hLR
    rcases hLR with ⟨hL, hR⟩
    rw [walkLEv_iff H h i (by omega) (h i) σ] at hL
    rcases hL with ⟨s, hsi, hs0, hmidL⟩
    have hs_lt : s < i := lt_of_le_of_ne hsi (fun heq => by subst heq; omega)
    have hs_eq0 : h i + (walkPos H σ s - walkPos H σ i) = 0 := by
      have hpos1 := (hmidL (s + 1) (by omega) (by omega)).1
      have hst := walkPos_step σ (by omega : s < 2 * H)
      cases h : σ ⟨s, by omega⟩ <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hst <;> omega
    have hs_even : s % 2 = 0 := by
      have hpar_i := validProf_parity hv i (by omega)
      have hpar_wi := walkPos_parity H σ i (by omega)
      have hpar_ws := walkPos_parity H σ s (by omega)
      omega
    let r0 := s / 2
    have hr0_eq : 2 * r0 = s := by omega
    have hr0_mem : r0 ∈ Finset.range H := Finset.mem_range.mpr (by omega)
    have hr0_cond : runEv H h r0 σ = true ∧ runEv H (lowerProf h i) r0 σ = false := by
      rw [hchar r0 (by omega), hr0_eq]
      refine ⟨by omega, by omega, fun j hj1 hj2 => ?_, hR⟩
      have := hmidL j hj1 hj2; omega
    have huniq : ∀ r ∈ Finset.range H,
        (runEv H h r σ = true ∧ runEv H (lowerProf h i) r σ = false) → r = r0 := by
      intro r hr hcond
      obtain ⟨h2r_lt, heq_i, hleft, _⟩ := (hchar r (Finset.mem_range.mp hr)).mp hcond
      by_cases hne : r = r0
      · exact hne
      · exfalso
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpos_s := (hleft s (by omega) (by omega)).1
          omega
        · have hpos_r := (hmidL (2 * r) (by omega) (by omega)).1
          omega
    rw [Finset.sum_eq_single r0]
    · simp [hr0_cond]
    · intro r hr hne
      simp only [ite_eq_right_iff]
      intro hcond
      exact absurd (huniq r hr hcond) hne
    · intro hnot; exact absurd hr0_mem hnot

/-- Exact potential increase when lowering a positive peak `i`. -/
theorem valleyPot_lowerProf {H i : ℕ} {h : ℕ → ℤ}
    (hv : ValidProf H h) (hp : IsPeak H h i) (hpos : 0 < h i) :
    valleyPot H (lowerProf h i) - valleyPot H h = walkL h i (h i) * walkR H h i (h i) := by
  have hi : i ≤ 2 * H := hp.le_end
  have hcomp : completedRuns H h - completedRuns H (lowerProf h i) =
      walkL h i (h i) * walkR H h i (h i) := by
    rw [completedRuns_eq_sum_probBool, completedRuns_eq_sum_probBool]
    unfold probBool
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div, Finset.sum_comm,
      Finset.sum_comm (s := Finset.range H), ← Finset.sum_sub_distrib]
    have hpt :
        (∑ σ : Slopes H,
          ((∑ r ∈ Finset.range H, if runEv H h r σ = true then (1 : ℝ) else 0) -
           (∑ r ∈ Finset.range H, if runEv H (lowerProf h i) r σ = true then (1 : ℝ) else 0))) =
        ∑ σ : Slopes H, if (walkLEv H h i (h i) σ && walkREv H h i (h i) σ) = true then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      exact runEv_lowerProf_diff hv hp hpos σ
    rw [hpt]
    change probBool (fun σ => walkLEv H h i (h i) σ && walkREv H h i (h i) σ) = _
    rw [probBool_and_split hi (walkLEv H h i (h i)) (walkREv H h i (h i))]
    · rw [probBool_walkLEv H h i hi (h i), probBool_walkREv H h i (h i)]
    · intro σ1 σ2 hag; exact walkLEv_congr hag
    · intro σ1 σ2 hag; exact walkREv_congr hag
  unfold valleyPot
  linarith

/-! ### Part 4B: Mark Invariant & Leaf Identity -/

theorem validProf_ge_neg_one {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) :
    ∀ j ≤ 2 * H, -1 ≤ h j := by
  intro j hj
  by_cases h0 : j = 0
  · subst h0; linarith [hv.zero_eq]
  · by_cases h2 : j = 2 * H
    · subst h2; linarith [hv.end_eq]
    · exact hv.ge_neg_one j hj

/-- Structural invariant on the surviving plus-marks (`< i`) and minus-marks (`> i`). -/
structure MarkInv (H : ℕ) (h : ℕ → ℤ) (i : ℕ) (plusMarks minusMarks : Finset ℕ) : Prop where
  valid : ValidProf H h
  peak : IsPeak H h i
  plus_bounds : ∀ k ∈ plusMarks, 0 < k ∧ k < i
  minus_bounds : ∀ k ∈ minusMarks, i < k ∧ k < 2 * H
  plus_left_up : ∀ k ∈ plusMarks, h (k - 1) = h k + 1
  minus_right_up : ∀ k ∈ minusMarks, h (k + 1) = h k + 1
  plus_cone : ∀ j < i, h j = (j : ℤ) ∨ ∃ k ∈ plusMarks, h j = h k + |(j : ℤ) - (k : ℤ)|
  plus_mark_cone : ∀ k ∈ plusMarks, ∀ j < k,
    h j = (j : ℤ) ∨ ∃ m ∈ plusMarks, m < k ∧ h j = h m + |(j : ℤ) - (m : ℤ)|
  minus_cone : ∀ j, i < j → j ≤ 2 * H →
    h j = ((2 * H - j : ℕ) : ℤ) ∨ ∃ k ∈ minusMarks, h j = h k + |(j : ℤ) - (k : ℤ)|
  minus_mark_cone : ∀ k ∈ minusMarks, ∀ j, k < j → j ≤ 2 * H →
    h j = ((2 * H - j : ℕ) : ℤ) ∨ ∃ m ∈ minusMarks, k < m ∧ h j = h m + |(j : ℤ) - (m : ℤ)|

theorem MarkInv.init (H : ℕ) : MarkInv H (initProf H) H ∅ ∅ := by
  refine ⟨initProf_valid H, initProf_peak H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hk; simp at hk
  · intro _ hk; simp at hk
  · intro _ hk; simp at hk
  · intro _ hk; simp at hk
  · intro j hj; left; unfold initProf; omega
  · intro _ hk; simp at hk
  · intro j hj1 hj2; left; unfold initProf; omega
  · intro _ hk; simp at hk

theorem MarkInv.rev {H i : ℕ} {h : ℕ → ℤ} {plusMarks minusMarks : Finset ℕ}
    (hinv : MarkInv H h i plusMarks minusMarks) :
    MarkInv H (revProf H h) (2 * H - i)
      (minusMarks.image (fun k => 2 * H - k))
      (plusMarks.image (fun k => 2 * H - k)) := by
  have hi : i ≤ 2 * H := hinv.peak.le_end
  refine ⟨revProf_valid hinv.valid, revProf_peak hinv.peak, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨k0, hk0, rfl⟩
    have := hinv.minus_bounds k0 hk0; omega
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨k0, hk0, rfl⟩
    have := hinv.plus_bounds k0 hk0; omega
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨k0, hk0, rfl⟩
    have hb := hinv.minus_bounds k0 hk0
    have hru := hinv.minus_right_up k0 hk0
    unfold revProf
    rw [show 2 * H - (2 * H - k0 - 1) = k0 + 1 by omega,
        show 2 * H - (2 * H - k0) = k0 by omega]
    exact hru
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨k0, hk0, rfl⟩
    have hb := hinv.plus_bounds k0 hk0
    have hlu := hinv.plus_left_up k0 hk0
    unfold revProf
    rw [show 2 * H - (2 * H - k0 + 1) = k0 - 1 by omega,
        show 2 * H - (2 * H - k0) = k0 by omega]
    exact hlu
  · intro j hj
    have hmc := hinv.minus_cone (2 * H - j) (by omega) (by omega)
    rcases hmc with hbd | ⟨k0, hk0, heq⟩
    · left; unfold revProf; omega
    · right
      have hb := hinv.minus_bounds k0 hk0
      refine ⟨2 * H - k0, Finset.mem_image.mpr ⟨k0, hk0, rfl⟩, ?_⟩
      unfold revProf
      rw [show 2 * H - (2 * H - k0) = k0 by omega, heq]
      congr 1
      have hsub : ((2 * H - j : ℕ) : ℤ) - (k0 : ℤ) = -((j : ℤ) - ((2 * H - k0 : ℕ) : ℤ)) := by omega
      rw [hsub, abs_neg]
  · intro k hk j hj
    rcases Finset.mem_image.mp hk with ⟨k0, hk0, rfl⟩
    have hkb := hinv.minus_bounds k0 hk0
    have hmc := hinv.minus_mark_cone k0 hk0 (2 * H - j) (by omega) (by omega)
    rcases hmc with hbd | ⟨m0, hm0, hkm, heq⟩
    · left; unfold revProf; omega
    · right
      have hmb := hinv.minus_bounds m0 hm0
      refine ⟨2 * H - m0, Finset.mem_image.mpr ⟨m0, hm0, rfl⟩, by omega, ?_⟩
      unfold revProf
      rw [show 2 * H - (2 * H - m0) = m0 by omega, heq]
      congr 1
      have hsub : ((2 * H - j : ℕ) : ℤ) - (m0 : ℤ) = -((j : ℤ) - ((2 * H - m0 : ℕ) : ℤ)) := by omega
      rw [hsub, abs_neg]
  · intro j hj1 hj2
    have hpc := hinv.plus_cone (2 * H - j) (by omega)
    rcases hpc with hbd | ⟨k0, hk0, heq⟩
    · left; unfold revProf; exact hbd
    · right
      have hb := hinv.plus_bounds k0 hk0
      refine ⟨2 * H - k0, Finset.mem_image.mpr ⟨k0, hk0, rfl⟩, ?_⟩
      unfold revProf
      rw [show 2 * H - (2 * H - k0) = k0 by omega, heq]
      congr 1
      have hsub : ((2 * H - j : ℕ) : ℤ) - (k0 : ℤ) = -((j : ℤ) - ((2 * H - k0 : ℕ) : ℤ)) := by omega
      rw [hsub, abs_neg]
  · intro k hk j hj1 hj2
    rcases Finset.mem_image.mp hk with ⟨k0, hk0, rfl⟩
    have hkb := hinv.plus_bounds k0 hk0
    have hpc := hinv.plus_mark_cone k0 hk0 (2 * H - j) (by omega)
    rcases hpc with hbd | ⟨m0, hm0, hmk, heq⟩
    · left; unfold revProf; exact hbd
    · right
      have hmb := hinv.plus_bounds m0 hm0
      refine ⟨2 * H - m0, Finset.mem_image.mpr ⟨m0, hm0, rfl⟩, by omega, ?_⟩
      unfold revProf
      rw [show 2 * H - (2 * H - m0) = m0 by omega, heq]
      congr 1
      have hsub : ((2 * H - j : ℕ) : ℤ) - (m0 : ℤ) = -((j : ℤ) - ((2 * H - m0 : ℕ) : ℤ)) := by omega
      rw [hsub, abs_neg]

theorem MarkInv.stepRight {H i : ℕ} {h : ℕ → ℤ} {plusMarks minusMarks : Finset ℕ}
    (hinv : MarkInv H h i plusMarks minusMarks) (hpos : 0 < h i) :
    MarkInv H (lowerProf h i) (climbRight H (lowerProf h i) i)
      (insert i plusMarks) (minusMarks.filter (fun k => climbRight H (lowerProf h i) i < k)) := by
  have hi0 : 0 < i := hinv.peak.pos_gt_zero hinv.valid hpos
  have hi2 : i < 2 * H := hinv.peak.pos_lt_end hinv.valid hpos
  have hv' := lowerProf_valid hinv.valid hinv.peak hpos
  obtain ⟨hR_gt, hpR⟩ := climbRight_lowerProf_peak hinv.valid hinv.peak hpos
  obtain ⟨_, hR_le, hasc, _⟩ := climbRight_spec hv' i hinv.peak.le_end
  set h' := lowerProf h i
  set iR := climbRight H h' i
  have hasc_val : ∀ j, i ≤ j → j ≤ iR → h' j = h' i + ((j - i : ℕ) : ℤ) := by
    intro j hj1 hj2
    induction j, hj1 using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hprev := ih (by omega)
      have hst := hasc m hm (by omega)
      omega
  refine ⟨hv', hpR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact ⟨hi0, hR_gt⟩
    · have := hinv.plus_bounds k hk'; omega
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk', hgt⟩
    have := hinv.minus_bounds k hk'; omega
  · intro k hk
    rcases Finset.mem_insert.mp hk with hki | hk'
    · rw [hki]
      have hl := hinv.peak.left_down hi0
      simp only [h', lowerProf, show i - 1 ≠ i by omega, ↓reduceIte]; omega
    · have hb := hinv.plus_bounds k hk'
      have hlu := hinv.plus_left_up k hk'
      simp only [h', lowerProf, show k - 1 ≠ i by omega, show k ≠ i by omega, ↓reduceIte]
      exact hlu
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk', hgt⟩
    have hb := hinv.minus_bounds k hk'
    have hru := hinv.minus_right_up k hk'
    simp only [h', lowerProf, show k + 1 ≠ i by omega, show k ≠ i by omega, ↓reduceIte]
    exact hru
  · intro j hj
    by_cases hij : i ≤ j
    · right
      refine ⟨i, Finset.mem_insert_self i plusMarks, ?_⟩
      rw [hasc_val j hij (by omega)]
      have habs : |(j : ℤ) - (i : ℤ)| = ((j - i : ℕ) : ℤ) := by
        rw [abs_of_nonneg (by omega)]; omega
      rw [habs]
    · have hj_lt : j < i := by omega
      have hhj : h' j = h j := by simp [h', lowerProf, show j ≠ i by omega]
      rw [hhj]
      rcases hinv.plus_cone j hj_lt with hbd | ⟨k, hk, heq⟩
      · left; exact hbd
      · right
        have hkb := hinv.plus_bounds k hk
        refine ⟨k, Finset.mem_insert_of_mem hk, ?_⟩
        have hhk : h' k = h k := by simp [h', lowerProf, show k ≠ i by omega]
        rw [hhk]; exact heq
  · intro k hk j hj
    rcases Finset.mem_insert.mp hk with hki | hk'
    · rw [hki] at hj ⊢
      have hhj : h' j = h j := by simp [h', lowerProf, show j ≠ i by omega]
      rw [hhj]
      rcases hinv.plus_cone j hj with hbd | ⟨m, hm, heq⟩
      · left; exact hbd
      · right
        have hmb := hinv.plus_bounds m hm
        refine ⟨m, Finset.mem_insert_of_mem hm, hmb.2, ?_⟩
        have hhm : h' m = h m := by simp [h', lowerProf, show m ≠ i by omega]
        rw [hhm]; exact heq
    · have hkb := hinv.plus_bounds k hk'
      have hhj : h' j = h j := by simp [h', lowerProf, show j ≠ i by omega]
      rw [hhj]
      rcases hinv.plus_mark_cone k hk' j hj with hbd | ⟨m, hm, hmk, heq⟩
      · left; exact hbd
      · right
        have hmb := hinv.plus_bounds m hm
        refine ⟨m, Finset.mem_insert_of_mem hm, hmk, ?_⟩
        have hhm : h' m = h m := by simp [h', lowerProf, show m ≠ i by omega]
        rw [hhm]; exact heq
  · intro j hj1 hj2
    have hhj : h' j = h j := by simp [h', lowerProf, show j ≠ i by omega]
    rw [hhj]
    rcases hinv.minus_cone j (by omega) hj2 with hbd | ⟨k, hk, heq⟩
    · left; exact hbd
    · by_cases hgt : iR < k
      · right
        refine ⟨k, Finset.mem_filter.mpr ⟨hk, hgt⟩, ?_⟩
        have hhk : h' k = h k := by simp [h', lowerProf, show k ≠ i by omega]
        rw [hhk]; exact heq
      · exfalso
        have hkb := hinv.minus_bounds k hk
        have hlip1 := validProf_lipschitz hv' (iR + 1) j (by omega) hj2
        have hrd := hpR.right_down (by omega : iR < 2 * H)
        have hlip2 := validProf_lipschitz hinv.valid k iR (by omega) hR_le
        have hhiR : h' iR = h iR := by simp [h', lowerProf, show iR ≠ i by omega]
        rw [abs_le] at hlip1 hlip2
        have habs : |(j : ℤ) - (k : ℤ)| = (j : ℤ) - (k : ℤ) := abs_of_nonneg (by omega)
        rw [habs] at heq
        omega
  · intro k hk j hj1 hj2
    rcases Finset.mem_filter.mp hk with ⟨hk', hgt⟩
    have hkb := hinv.minus_bounds k hk'
    have hhj : h' j = h j := by simp [h', lowerProf, show j ≠ i by omega]
    rw [hhj]
    rcases hinv.minus_mark_cone k hk' j hj1 hj2 with hbd | ⟨m, hm, hkm, heq⟩
    · left; exact hbd
    · right
      have hmb := hinv.minus_bounds m hm
      refine ⟨m, Finset.mem_filter.mpr ⟨hm, by omega⟩, hkm, ?_⟩
      have hhm : h' m = h m := by simp [h', lowerProf, show m ≠ i by omega]
      rw [hhm]; exact heq

theorem MarkInv.stepLeft {H i : ℕ} {h : ℕ → ℤ} {plusMarks minusMarks : Finset ℕ}
    (hinv : MarkInv H h i plusMarks minusMarks) (hpos : 0 < h i) :
    MarkInv H (lowerProf h i) (climbLeft (lowerProf h i) i)
      (plusMarks.filter (fun k => k < climbLeft (lowerProf h i) i)) (insert i minusMarks) := by
  have hi0 : 0 < i := hinv.peak.pos_gt_zero hinv.valid hpos
  have hi2 : i < 2 * H := hinv.peak.pos_lt_end hinv.valid hpos
  have hv' := lowerProf_valid hinv.valid hinv.peak hpos
  obtain ⟨hL_lt, hpL⟩ := climbLeft_lowerProf_peak hinv.valid hinv.peak hpos
  obtain ⟨_, hasc, _⟩ := climbLeft_spec hv' i hinv.peak.le_end
  set h' := lowerProf h i
  set iL := climbLeft h' i
  have hasc_val : ∀ j, iL ≤ j → j ≤ i → h' j = h' i + ((i - j : ℕ) : ℤ) := by
    intro j hj1 hj2
    induction hd : i - j generalizing j with
    | zero =>
      have : j = i := by omega
      subst this; simp
    | succ d ih =>
      have hprev := ih (j + 1) (by omega) (by omega) (by omega)
      have hst := hasc (j + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hst
      omega
  refine ⟨hv', hpL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk', hlt⟩
    have := hinv.plus_bounds k hk'; omega
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact ⟨hL_lt, hi2⟩
    · have := hinv.minus_bounds k hk'; omega
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk', hlt⟩
    have hb := hinv.plus_bounds k hk'
    have hlu := hinv.plus_left_up k hk'
    simp only [h', lowerProf, show k - 1 ≠ i by omega, show k ≠ i by omega, ↓reduceIte]
    exact hlu
  · intro k hk
    rcases Finset.mem_insert.mp hk with hki | hk'
    · rw [hki]
      have hr := hinv.peak.right_down hi2
      simp only [h', lowerProf, show i + 1 ≠ i by omega, ↓reduceIte]; omega
    · have hb := hinv.minus_bounds k hk'
      have hru := hinv.minus_right_up k hk'
      simp only [h', lowerProf, show k + 1 ≠ i by omega, show k ≠ i by omega, ↓reduceIte]
      exact hru
  · intro j hj
    have hhj : h' j = h j := by simp [h', lowerProf, show j ≠ i by omega]
    rw [hhj]
    rcases hinv.plus_cone j (by omega) with hbd | ⟨k, hk, heq⟩
    · left; exact hbd
    · by_cases hlt : k < iL
      · right
        refine ⟨k, Finset.mem_filter.mpr ⟨hk, hlt⟩, ?_⟩
        have hhk : h' k = h k := by simp [h', lowerProf, show k ≠ i by omega]
        rw [hhk]; exact heq
      · exfalso
        have hkb := hinv.plus_bounds k hk
        have hlip1 := validProf_lipschitz hv' j (iL - 1) (by omega) (by omega)
        have hld := hpL.left_down (by omega : 0 < iL)
        have hlip2 := validProf_lipschitz hinv.valid iL k (by omega) (by omega)
        have hhiL : h' iL = h iL := by simp [h', lowerProf, show iL ≠ i by omega]
        rw [abs_le] at hlip1 hlip2
        have habs : |(j : ℤ) - (k : ℤ)| = (k : ℤ) - (j : ℤ) := by
          rw [abs_of_nonpos (by omega)]; omega
        rw [habs] at heq
        omega
  · intro k hk j hj
    rcases Finset.mem_filter.mp hk with ⟨hk', hlt⟩
    have hkb := hinv.plus_bounds k hk'
    have hhj : h' j = h j := by simp [h', lowerProf, show j ≠ i by omega]
    rw [hhj]
    rcases hinv.plus_mark_cone k hk' j hj with hbd | ⟨m, hm, hmk, heq⟩
    · left; exact hbd
    · right
      have hmb := hinv.plus_bounds m hm
      refine ⟨m, Finset.mem_filter.mpr ⟨hm, by omega⟩, hmk, ?_⟩
      have hhm : h' m = h m := by simp [h', lowerProf, show m ≠ i by omega]
      rw [hhm]; exact heq
  · intro j hj1 hj2
    by_cases hij : j ≤ i
    · right
      refine ⟨i, Finset.mem_insert_self i minusMarks, ?_⟩
      rw [hasc_val j (by omega) hij]
      have habs : |(j : ℤ) - (i : ℤ)| = ((i - j : ℕ) : ℤ) := by
        rw [abs_of_nonpos (by omega)]; omega
      rw [habs]
    · have hhj : h' j = h j := by simp [h', lowerProf, show j ≠ i by omega]
      rw [hhj]
      rcases hinv.minus_cone j (by omega) hj2 with hbd | ⟨k, hk, heq⟩
      · left; exact hbd
      · right
        have hkb := hinv.minus_bounds k hk
        refine ⟨k, Finset.mem_insert_of_mem hk, ?_⟩
        have hhk : h' k = h k := by simp [h', lowerProf, show k ≠ i by omega]
        rw [hhk]; exact heq
  · intro k hk j hj1 hj2
    rcases Finset.mem_insert.mp hk with hki | hk'
    · rw [hki] at hj1 ⊢
      have hhj : h' j = h j := by simp [h', lowerProf, show j ≠ i by omega]
      rw [hhj]
      rcases hinv.minus_cone j hj1 hj2 with hbd | ⟨m, hm, heq⟩
      · left; exact hbd
      · right
        have hmb := hinv.minus_bounds m hm
        refine ⟨m, Finset.mem_insert_of_mem hm, hmb.1, ?_⟩
        have hhm : h' m = h m := by simp [h', lowerProf, show m ≠ i by omega]
        rw [hhm]; exact heq
    · have hkb := hinv.minus_bounds k hk'
      have hhj : h' j = h j := by simp [h', lowerProf, show j ≠ i by omega]
      rw [hhj]
      rcases hinv.minus_mark_cone k hk' j hj1 hj2 with hbd | ⟨m, hm, hkm, heq⟩
      · left; exact hbd
      · right
        have hmb := hinv.minus_bounds m hm
        refine ⟨m, Finset.mem_insert_of_mem hm, hkm, ?_⟩
        have hhm : h' m = h m := by simp [h', lowerProf, show m ≠ i by omega]
        rw [hhm]; exact heq

/-- Helper: if `h t = h k + |t - k|` and a walk `Y` has `Y t ≥ h t + 2`, then `Y - h ≥ 2`
all the way from `t` to `k`, so `Y j ≥ 1 > 0` on the segment between `t` and `k`. -/
theorem descent_excess_stays_pos {H : ℕ} {h : ℕ → ℤ} (hv : ValidProf H h) (σ : Slopes H)
    {base t k : ℕ} (ht : t ≤ 2 * H) (hk : k ≤ 2 * H)
    (hcone : h t = h k + |(t : ℤ) - (k : ℤ)|)
    (hex : h t + 2 ≤ walkPos H σ t - walkPos H σ base) :
    h k + 2 ≤ walkPos H σ k - walkPos H σ base ∧
    ∀ j, min t k ≤ j → j ≤ max t k → 0 < walkPos H σ j - walkPos H σ base := by
  have hwalk_tk : |walkPos H σ t - walkPos H σ k| ≤ |(t : ℤ) - (k : ℤ)| := by
    rcases le_total t k with hle | hle
    · have := walkPos_lipschitz σ t k hle hk
      rw [abs_sub_comm] at this
      rw [abs_of_nonpos (by omega : (t : ℤ) - (k : ℤ) ≤ 0)]
      linarith
    · have := walkPos_lipschitz σ k t hle ht
      rw [abs_of_nonneg (by omega : 0 ≤ (t : ℤ) - (k : ℤ))]
      linarith
  have hk_ex : h k + 2 ≤ walkPos H σ k - walkPos H σ base := by
    rw [abs_le] at hwalk_tk
    omega
  refine ⟨hk_ex, fun j hj1 hj2 => ?_⟩
  have hj_le : j ≤ 2 * H := by omega
  have hge : -1 ≤ h j := validProf_ge_neg_one hv j hj_le
  rcases le_total t k with hle | hle
  · have htj : t ≤ j := by omega
    have hjk : j ≤ k := by omega
    have hlip_h := validProf_lipschitz hv j k hjk hk
    have hlip_w := walkPos_lipschitz σ t j htj hj_le
    rw [abs_le] at hlip_h hlip_w
    rw [abs_of_nonpos (by omega : (t : ℤ) - (k : ℤ) ≤ 0)] at hcone
    omega
  · have hkj : k ≤ j := by omega
    have hjt : j ≤ t := by omega
    have hlip_h := validProf_lipschitz hv k j hkj hj_le
    have hlip_w := walkPos_lipschitz σ j t hjt ht
    rw [abs_le] at hlip_h hlip_w
    rw [abs_of_nonneg (by omega : 0 ≤ (t : ℤ) - (k : ℤ))] at hcone
    omega

/-- Pointwise left-half leaf bijection on `Slopes H`. -/
theorem leaf_left_bijection {H i : ℕ} {h : ℕ → ℤ} {plusMarks minusMarks : Finset ℕ}
    (hinv : MarkInv H h i plusMarks minusMarks) (hz : h i = 0) (σ : Slopes H) :
    (∑ r ∈ Finset.range (i / 2),
      if (if hr : 2 * r < 2 * H then σ ⟨2 * r, hr⟩ && !walkREv H h (2 * r + 1) 1 σ else false) = true
      then (1 : ℝ) else 0) =
    ∑ k ∈ plusMarks,
      if (if hk : k - 1 < 2 * H then σ ⟨k - 1, hk⟩ && walkLEv H h (k - 1) (h k + 1) σ else false) = true
      then (1 : ℝ) else 0 := by
  have hi : i ≤ 2 * H := hinv.peak.le_end
  have hi_even : i % 2 = 0 := by
    have := validProf_parity hinv.valid i hi; omega
  let m := i / 2
  have him : 2 * m = i := by omega
  let Blocked := (Finset.range m).filter (fun r =>
    if hr : 2 * r < 2 * H then σ ⟨2 * r, hr⟩ && !walkREv H h (2 * r + 1) 1 σ else false)
  let Paid := plusMarks.filter (fun k =>
    if hk : k - 1 < 2 * H then σ ⟨k - 1, hk⟩ && walkLEv H h (k - 1) (h k + 1) σ else false)
  suffices hcard : Blocked.card = Paid.card by
    have hL :
        (∑ r ∈ Finset.range m,
          if (if hr : 2 * r < 2 * H then σ ⟨2 * r, hr⟩ && !walkREv H h (2 * r + 1) 1 σ else false) = true
          then (1 : ℝ) else 0) = (Blocked.card : ℝ) := by
      simp [Blocked, Finset.sum_boole]
    have hR :
        (∑ k ∈ plusMarks,
          if (if hk : k - 1 < 2 * H then σ ⟨k - 1, hk⟩ && walkLEv H h (k - 1) (h k + 1) σ else false) = true
          then (1 : ℝ) else 0) = (Paid.card : ℝ) := by
      simp [Paid, Finset.sum_boole]
    rw [hL, hR, hcard]
  -- Helper: characterize Paid membership
  have hPaid_iff : ∀ k, k ∈ Paid ↔
      k ∈ plusMarks ∧
      ∃ r < m, 2 * r < k ∧
        walkPos H σ k - walkPos H σ (2 * r) = h k + 2 ∧
        ∀ j, 2 * r < j → j < k →
          0 < walkPos H σ j - walkPos H σ (2 * r) ∧
          walkPos H σ j - walkPos H σ (2 * r) ≤ h j := by
    intro k
    constructor
    · intro hk
      rcases Finset.mem_filter.mp hk with ⟨hk_mem, hcond⟩
      have hkb := hinv.plus_bounds k hk_mem
      have hkm1 : k - 1 < 2 * H := by omega
      simp only [hkm1, ↓reduceDIte, Bool.and_eq_true] at hcond
      rcases hcond with ⟨hσ, hL⟩
      rw [walkLEv_iff H h (k - 1) (by omega) (h k + 1) σ] at hL
      rcases hL with ⟨s, hs_le, hs0, hmid⟩
      have hst := walkPos_step σ hkm1
      have hsub_k : k - 1 + 1 = k := by omega
      rw [hsub_k] at hst
      simp only [hσ, ↓reduceIte] at hst
      have hs_eq0 : h k + 1 + (walkPos H σ s - walkPos H σ (k - 1)) = 0 := by
        by_cases hsk : s = k - 1
        · subst hsk
          have hge := validProf_ge_neg_one hinv.valid k (by omega)
          omega
        · have hpos1 := (hmid (s + 1) (by omega) (by omega)).1
          have hst_s := walkPos_step σ (by omega : s < 2 * H)
          cases h' : σ ⟨s, by omega⟩ <;> simp only [h', Bool.false_eq_true, ↓reduceIte] at hst_s <;> omega
      have hs_even : s % 2 = 0 := by
        have hp1 := validProf_parity hinv.valid k (by omega)
        have hp2 := walkPos_parity H σ s (by omega)
        have hp3 := walkPos_parity H σ (k - 1) (by omega)
        omega
      refine ⟨hk_mem, s / 2, by omega, by omega, ?_, fun j hj1 hj2 => ?_⟩
      · have h2s : 2 * (s / 2) = s := by omega
        rw [h2s]; omega
      · have h2s : 2 * (s / 2) = s := by omega
        rw [h2s]
        have := hmid j (by omega) (by omega)
        omega
    · rintro ⟨hk_mem, r, hrm, h2r_lt, heq_k, hmid⟩
      have hkb := hinv.plus_bounds k hk_mem
      have hkm1 : k - 1 < 2 * H := by omega
      have hlu := hinv.plus_left_up k hk_mem
      have hst := walkPos_step σ hkm1
      have hsub_k : k - 1 + 1 = k := by omega
      rw [hsub_k] at hst
      have hkm1_le : walkPos H σ (k - 1) - walkPos H σ (2 * r) ≤ h k + 1 := by
        by_cases h2r_eq : 2 * r = k - 1
        · rw [h2r_eq]
          have hge := validProf_ge_neg_one hinv.valid k (by omega)
          omega
        · have := (hmid (k - 1) (by omega) (by omega)).2
          omega
      have hσ : σ ⟨k - 1, hkm1⟩ = true := by
        cases h' : σ ⟨k - 1, hkm1⟩
        · simp only [h', Bool.false_eq_true, ↓reduceIte] at hst; omega
        · rfl
      simp only [hσ, ↓reduceIte] at hst
      refine Finset.mem_filter.mpr ⟨hk_mem, ?_⟩
      simp only [hkm1, ↓reduceDIte, Bool.and_eq_true]
      refine ⟨hσ, ?_⟩
      rw [walkLEv_iff H h (k - 1) (by omega) (h k + 1) σ]
      refine ⟨2 * r, by omega, by omega, fun j hj1 hj2 => ?_⟩
      have := hmid j hj1 (by omega)
      omega
  -- Bijection from Paid to Blocked (symm for card_bij)
  have hex_r : ∀ k ∈ Paid, ∃ r, r < m ∧ 2 * r < k ∧ walkPos H σ k - walkPos H σ (2 * r) = h k + 2 ∧
      ∀ j, 2 * r < j → j < k →
        0 < walkPos H σ j - walkPos H σ (2 * r) ∧
        walkPos H σ j - walkPos H σ (2 * r) ≤ h j := fun k hk => ((hPaid_iff k).mp hk).2
  symm
  refine Finset.card_bij (fun k hk => Nat.find (hex_r k hk)) ?_ ?_ ?_
  · intro k hk
    have hspec := Nat.find_spec (hex_r k hk)
    set r := Nat.find (hex_r k hk) with hr_def
    rcases hspec with ⟨hrm, h2r_lt, heq_k, hmid⟩
    have hkb := hinv.plus_bounds k ((hPaid_iff k).mp hk).1
    have h2r_lt2H : 2 * r < 2 * H := by omega
    change r ∈ Blocked
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, ?_⟩
    simp only [h2r_lt2H, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true']
    have hσ : σ ⟨2 * r, h2r_lt2H⟩ = true := by
      have hst := walkPos_step σ h2r_lt2H
      have h1 : 0 < walkPos H σ (2 * r + 1) - walkPos H σ (2 * r) := by
        by_cases hk1 : k = 2 * r + 1
        · rw [← hk1]
          have hge := validProf_ge_neg_one hinv.valid k (by omega)
          omega
        · exact (hmid (2 * r + 1) (by omega) (by omega)).1
      cases h' : σ ⟨2 * r, h2r_lt2H⟩
      · simp only [h', Bool.false_eq_true, ↓reduceIte] at hst; omega
      · rfl
    refine ⟨hσ, ?_⟩
    cases hrun : walkREv H h (2 * r + 1) 1 σ
    · rfl
    · exfalso
      have hre : runEv H h r σ = true := by
        unfold runEv; simp [h2r_lt2H, hσ, hrun]
      rw [runEv_iff (by omega : r < H)] at hre
      rcases hre with ⟨t, ht1, ht2, ht0, hmid'⟩
      by_cases hkt : k < t
      · have hle := (hmid' k h2r_lt hkt).2; omega
      · by_cases hkeq : k = t
        · subst hkeq
          have hge := validProf_ge_neg_one hinv.valid k (by omega)
          omega
        · have hpos' := (hmid t (by omega) (by omega)).1
          omega
  · intro k1 hk1 k2 hk2 heq
    have hs1 := Nat.find_spec (hex_r k1 hk1)
    have hs2 := Nat.find_spec (hex_r k2 hk2)
    dsimp only at heq
    rw [heq] at hs1
    rcases hs1 with ⟨_, h2r1, heq1, hmid1⟩
    rcases hs2 with ⟨_, h2r2, heq2, hmid2⟩
    by_cases h12 : k1 = k2
    · exact h12
    · exfalso
      rcases lt_or_gt_of_ne h12 with hlt | hgt
      · have := (hmid2 k1 h2r1 hlt).2; omega
      · have := (hmid1 k2 h2r2 hgt).2; omega
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrm_mem, hcond⟩
    have hrm : r < m := Finset.mem_range.mp hrm_mem
    have h2r_lt2H : 2 * r < 2 * H := by omega
    simp only [h2r_lt2H, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨hσ, hnot_run⟩
    have hst := walkPos_step σ h2r_lt2H
    simp only [hσ, ↓reduceIte] at hst
    -- Define the set of marks k ∈ plusMarks where Y_r exceeds h k while staying > 0 on (2*r, k)
    let S := plusMarks.filter (fun k =>
      2 * r < k ∧ h k < walkPos H σ k - walkPos H σ (2 * r) ∧
      ∀ j, 2 * r < j → j < k → 0 < walkPos H σ j - walkPos H σ (2 * r))
    have hS_ne : S.Nonempty := by
      -- There exists a first t in (2*r, i] where Y_r(t) ≤ 0 or Y_r(t) > h t
      have hex_stop : ∃ t, 2 * r < t ∧ t ≤ i ∧
          (walkPos H σ t - walkPos H σ (2 * r) ≤ 0 ∨ h t < walkPos H σ t - walkPos H σ (2 * r)) := by
        refine ⟨i, by omega, le_rfl, ?_⟩
        rw [hz]; omega
      let t := Nat.find hex_stop
      obtain ⟨ht_gt, ht_le, ht_cond⟩ := Nat.find_spec hex_stop
      have ht_min : ∀ j, 2 * r < j → j < t →
          0 < walkPos H σ j - walkPos H σ (2 * r) ∧
          walkPos H σ j - walkPos H σ (2 * r) ≤ h j := by
        intro j hj1 hj2
        have hnot := Nat.find_min hex_stop hj2
        push_neg at hnot
        have := hnot hj1 (by omega)
        exact this
      have ht_gt_h : h t < walkPos H σ t - walkPos H σ (2 * r) := by
        rcases ht_cond with hle0 | hgt_h
        · exfalso
          have hre : runEv H h r σ = true := by
            rw [runEv_iff (by omega : r < H)]
            have ht1 : 2 * r + 1 < t := by
              by_cases hteq : t = 2 * r + 1
              · have hle0' : walkPos H σ t - walkPos H σ (2 * r) ≤ 0 := hle0
                rw [hteq] at hle0'; omega
              · omega
            exact ⟨t, ht1, by omega, hle0, ht_min⟩
          unfold runEv at hre
          simp [h2r_lt2H, hσ, hnot_run] at hre
        · exact hgt_h
      have ht_ex : h t + 2 ≤ walkPos H σ t - walkPos H σ (2 * r) := by
        have hp1 := validProf_parity hinv.valid t (by omega)
        have hp2 := walkPos_parity H σ t (by omega)
        have hp3 := walkPos_parity H σ (2 * r) (by omega)
        omega
      have ht_lt_i : t < i := by
        by_cases hti : t = i
        · exfalso
          rw [hti] at ht_ex
          have hld := hinv.peak.left_down (by omega : 0 < i)
          have hst_i := walkPos_step σ (by omega : i - 1 < 2 * H)
          have hsub_i : i - 1 + 1 = i := by omega
          rw [hsub_i] at hst_i
          have him1_gt : 2 * r < i - 1 := by omega
          have hle_im1 := (ht_min (i - 1) him1_gt (by omega)).2
          cases h' : σ ⟨i - 1, by omega⟩ <;> simp only [h', Bool.false_eq_true, ↓reduceIte] at hst_i <;> omega
        · omega
      rcases hinv.plus_cone t ht_lt_i with hbd | ⟨k, hk_mem, hcone⟩
      · exfalso
        have hlip := walkPos_lipschitz σ (2 * r) t (by omega) (by omega)
        rw [abs_le] at hlip
        omega
      · have hkb := hinv.plus_bounds k hk_mem
        obtain ⟨hk_ex, hpos_seg⟩ := descent_excess_stays_pos hinv.valid σ (by omega) (by omega) hcone ht_ex
        have h2r_lt_k : 2 * r < k := by
          by_cases hle : k ≤ 2 * r
          · exfalso
            have h0 := hpos_seg (2 * r) (by omega) (by omega)
            omega
          · omega
        refine ⟨k, Finset.mem_filter.mpr ⟨hk_mem, h2r_lt_k, by omega, fun j hj1 hj2 => ?_⟩⟩
        by_cases hjt : j < t
        · exact (ht_min j hj1 hjt).1
        · exact hpos_seg j (by omega) (by omega)
    let k := S.min' hS_ne
    have hk_S : k ∈ S := Finset.min'_mem S hS_ne
    rcases Finset.mem_filter.mp hk_S with ⟨hk_mem, h2r_lt_k, hk_gt_h, hk_pos⟩
    have hkb := hinv.plus_bounds k hk_mem
    have hk_le_h : ∀ j, 2 * r < j → j < k → walkPos H σ j - walkPos H σ (2 * r) ≤ h j := by
      intro j hj1 hj2
      by_cases hle : walkPos H σ j - walkPos H σ (2 * r) ≤ h j
      · exact hle
      · exfalso
        have hj_ex : h j + 2 ≤ walkPos H σ j - walkPos H σ (2 * r) := by
          have hp1 := validProf_parity hinv.valid j (by omega)
          have hp2 := walkPos_parity H σ j (by omega)
          have hp3 := walkPos_parity H σ (2 * r) (by omega)
          omega
        rcases hinv.plus_mark_cone k hk_mem j hj2 with hbd | ⟨m0, hm0_mem, hm0_lt, hcone⟩
        · have hlip := walkPos_lipschitz σ (2 * r) j (by omega) (by omega)
          rw [abs_le] at hlip; omega
        · have hm0b := hinv.plus_bounds m0 hm0_mem
          obtain ⟨hm0_ex, hpos_seg⟩ := descent_excess_stays_pos hinv.valid σ (by omega) (by omega) hcone hj_ex
          have h2r_lt_m0 : 2 * r < m0 := by
            by_cases hle' : m0 ≤ 2 * r
            · exfalso
              have h0 := hpos_seg (2 * r) (by omega) (by omega)
              omega
            · omega
          have hm0_S : m0 ∈ S := Finset.mem_filter.mpr ⟨hm0_mem, h2r_lt_m0, by omega, fun j' hj'1 hj'2 =>
            hk_pos j' hj'1 (by omega)⟩
          have hle_min := Finset.min'_le S m0 hm0_S
          omega
    have hk_eq : walkPos H σ k - walkPos H σ (2 * r) = h k + 2 := by
      have hlu := hinv.plus_left_up k hk_mem
      have hst_k := walkPos_step σ (by omega : k - 1 < 2 * H)
      have hsub_k : k - 1 + 1 = k := by omega
      rw [hsub_k] at hst_k
      have hkm1_le : walkPos H σ (k - 1) - walkPos H σ (2 * r) ≤ h k + 1 := by
        by_cases heq : 2 * r = k - 1
        · rw [heq]
          have hge := validProf_ge_neg_one hinv.valid k (by omega)
          omega
        · have := hk_le_h (k - 1) (by omega) (by omega); omega
      have hp1 := validProf_parity hinv.valid k (by omega)
      have hp2 := walkPos_parity H σ k (by omega)
      have hp3 := walkPos_parity H σ (2 * r) (by omega)
      cases h' : σ ⟨k - 1, by omega⟩ <;> simp only [h', Bool.false_eq_true, ↓reduceIte] at hst_k <;> omega
    have hk_Paid : k ∈ Paid := (hPaid_iff k).mpr ⟨hk_mem, r, hrm, h2r_lt_k, hk_eq,
      fun j hj1 hj2 => ⟨hk_pos j hj1 hj2, hk_le_h j hj1 hj2⟩⟩
    refine ⟨k, hk_Paid, ?_⟩
    -- Uniqueness of r for k
    have hspec := Nat.find_spec (hex_r k hk_Paid)
    set r' := Nat.find (hex_r k hk_Paid)
    rcases hspec with ⟨_, h2r', heq', hmid'⟩
    by_cases hrr : r' = r
    · exact hrr
    · exfalso
      rcases lt_or_gt_of_ne hrr with hlt | hgt
      · have := (hmid' (2 * r) (by omega) h2r_lt_k).1; omega
      · have := hk_pos (2 * r') (by omega) h2r'; omega

/-- Reflection involution on `Slopes H`. -/
def revSlopes {H : ℕ} (σ : Slopes H) : Slopes H :=
  fun t => !(σ ⟨2 * H - 1 - t.val, by omega⟩)

theorem revSlopes_invol {H : ℕ} (σ : Slopes H) : revSlopes (revSlopes σ) = σ := by
  funext t
  unfold revSlopes
  simp only [Bool.not_not]
  congr 1; ext; dsimp; omega

theorem walkPos_revSlopes {H : ℕ} (σ : Slopes H) :
    ∀ j ≤ 2 * H, walkPos H (revSlopes σ) (2 * H - j) = walkPos H σ j - walkPos H σ (2 * H) := by
  intro j hj
  induction hd : 2 * H - j generalizing j with
  | zero =>
    have : j = 2 * H := by omega
    subst this; simp [walkPos]
  | succ d ih =>
    have hjlt : j < 2 * H := by omega
    have hprev := ih (j + 1) (by omega) (by omega)
    have hstep1 := walkPos_step (revSlopes σ) (by omega : d < 2 * H)
    have hstep2 := walkPos_step σ hjlt
    have hrev_val : revSlopes σ ⟨d, by omega⟩ = !(σ ⟨j, hjlt⟩) := by
      unfold revSlopes
      congr 2; ext; dsimp; omega
    rw [hrev_val] at hstep1
    cases h' : σ ⟨j, hjlt⟩ <;> simp only [h', Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep1 hstep2 <;> omega

/-- When `h (2 * m) = 0`, completed runs on `[2*m, 2*H]` match completed runs of `revProf H h` on `[0, 2*(H - m)]`. -/
theorem completedRuns_right_eq_rev_left {H m : ℕ} {h : ℕ → ℤ}
    (hm : m ≤ H) (hz : h (2 * m) = 0) :
    (∑ r ∈ Finset.Ico m H, probBool (runEv H h r)) =
    ∑ r' ∈ Finset.range (H - m), probBool (runEv H (revProf H h) r') := by
  unfold probBool
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, Finset.sum_comm (s := Finset.range (H - m))]
  congr 1
  -- Reindex RHS sum over σ by revSlopes
  have hrev_sum :
      (∑ σ : Slopes H, ∑ r' ∈ Finset.range (H - m), if runEv H (revProf H h) r' σ = true then (1 : ℝ) else 0) =
      ∑ σ : Slopes H, ∑ r' ∈ Finset.range (H - m), if runEv H (revProf H h) r' (revSlopes σ) = true then (1 : ℝ) else 0 := by
    symm
    refine Fintype.sum_equiv
      { toFun := revSlopes, invFun := revSlopes, left_inv := revSlopes_invol, right_inv := revSlopes_invol }
      _ _ (fun _ => rfl)
  rw [hrev_sum]
  apply Finset.sum_congr rfl
  intro σ _
  -- Pointwise bijection between completed runs in [m, H) for σ and in [0, H - m) for revSlopes σ
  let A := (Finset.Ico m H).filter (fun r => runEv H h r σ)
  let B := (Finset.range (H - m)).filter (fun r' => runEv H (revProf H h) r' (revSlopes σ))
  suffices hcard : A.card = B.card by
    have hA : (∑ r ∈ Finset.Ico m H, if runEv H h r σ = true then (1 : ℝ) else 0) = (A.card : ℝ) := by
      simp [A, Finset.sum_boole]
    have hB : (∑ r' ∈ Finset.range (H - m), if runEv H (revProf H h) r' (revSlopes σ) = true then (1 : ℝ) else 0) = (B.card : ℝ) := by
      simp [B, Finset.sum_boole]
    rw [hA, hB, hcard]
  have hA_end : ∀ r ∈ A, ∃ s, r < s ∧ s ≤ H ∧
      walkPos H σ (2 * s) = walkPos H σ (2 * r) ∧
      ∀ j, 2 * r < j → j < 2 * s →
        0 < walkPos H σ j - walkPos H σ (2 * r) ∧
        walkPos H σ j - walkPos H σ (2 * r) ≤ h j := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_ico, hrun⟩
    have hrH : r < H := (Finset.mem_Ico.mp hr_ico).2
    rw [runEv_iff hrH] at hrun
    rcases hrun with ⟨t, ht1, ht2, ht0, hmid⟩
    have ht_eq0 : walkPos H σ t = walkPos H σ (2 * r) := by
      have hpos1 := (hmid (t - 1) (by omega) (by omega)).1
      have hst := walkPos_step σ (by omega : t - 1 < 2 * H)
      have hsub : t - 1 + 1 = t := by omega
      rw [hsub] at hst
      cases h' : σ ⟨t - 1, by omega⟩ <;> simp only [h', Bool.false_eq_true, ↓reduceIte] at hst <;> omega
    have ht_even : t % 2 = 0 := by
      have hp1 := walkPos_parity H σ t ht2
      have hp2 := walkPos_parity H σ (2 * r) (by omega)
      omega
    refine ⟨t / 2, by omega, by omega, ?_, fun j hj1 hj2 => ?_⟩
    · rw [show 2 * (t / 2) = t by omega]; exact ht_eq0
    · exact hmid j hj1 (by omega)
  refine Finset.card_bij (fun r hr => H - Nat.find (hA_end r hr)) ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_ico, _⟩
    have hm_le_r : m ≤ r := (Finset.mem_Ico.mp hr_ico).1
    set s := Nat.find (hA_end r hr) with hs_def
    have hspec := Nat.find_spec (hA_end r hr)
    rw [← hs_def] at hspec
    rcases hspec with ⟨hr_lt_s, hs_le, heq_s, hmid⟩
    dsimp only
    rw [← hs_def]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [runEv_iff (by omega : H - s < H)]
    refine ⟨2 * H - 2 * r, by omega, by omega, ?_, fun j hj1 hj2 => ?_⟩
    · rw [show 2 * (H - s) = 2 * H - 2 * s by omega,
          walkPos_revSlopes σ (2 * r) (by omega), walkPos_revSlopes σ (2 * s) (by omega)]
      omega
    · have hj' : 2 * H - j ≤ 2 * H := by omega
      have hwj := walkPos_revSlopes σ (2 * H - j) hj'
      rw [show 2 * H - (2 * H - j) = j by omega] at hwj
      have hws := walkPos_revSlopes σ (2 * s) (by omega)
      rw [show 2 * (H - s) = 2 * H - 2 * s by omega, hwj, hws]
      unfold revProf
      have := hmid (2 * H - j) (by omega) (by omega)
      omega
  · intro r1 hr1 r2 hr2 heq
    dsimp only at heq
    obtain ⟨h1_lt, hs1_le, heq1, hmid1⟩ := Nat.find_spec (hA_end r1 hr1)
    obtain ⟨h2_lt, hs2_le, heq2, hmid2⟩ := Nat.find_spec (hA_end r2 hr2)
    have hs_eq : Nat.find (hA_end r1 hr1) = Nat.find (hA_end r2 hr2) := by omega
    rw [hs_eq] at h1_lt hs1_le heq1 hmid1
    by_cases h12 : r1 = r2
    · exact h12
    · exfalso
      rcases lt_or_gt_of_ne h12 with hlt | hgt
      · have := (hmid1 (2 * r2) (by omega) (by omega)).1; omega
      · have := (hmid2 (2 * r1) (by omega) (by omega)).1; omega
  · intro r' hr'
    rcases Finset.mem_filter.mp hr' with ⟨hr'_mem, hrun'⟩
    have hr'_lt : r' < H - m := Finset.mem_range.mp hr'_mem
    rw [runEv_iff (by omega : r' < H)] at hrun'
    rcases hrun' with ⟨t', ht'1, ht'2, ht'0, hmid'⟩
    have ht'_eq0 : walkPos H (revSlopes σ) t' = walkPos H (revSlopes σ) (2 * r') := by
      have hpos1 := (hmid' (t' - 1) (by omega) (by omega)).1
      have hst := walkPos_step (revSlopes σ) (by omega : t' - 1 < 2 * H)
      have hsub : t' - 1 + 1 = t' := by omega
      rw [hsub] at hst
      cases h' : (revSlopes σ) ⟨t' - 1, by omega⟩ <;> simp only [h', Bool.false_eq_true, ↓reduceIte] at hst <;> omega
    have ht'_le_hm : t' ≤ 2 * (H - m) := by
      by_cases hgt : 2 * (H - m) < t'
      · exfalso
        have hmid_hm := hmid' (2 * (H - m)) (by omega) hgt
        unfold revProf at hmid_hm
        rw [show 2 * H - 2 * (H - m) = 2 * m by omega, hz] at hmid_hm
        omega
      · omega
    have ht'_even : t' % 2 = 0 := by
      have hp1 := walkPos_parity H (revSlopes σ) t' ht'2
      have hp2 := walkPos_parity H (revSlopes σ) (2 * r') (by omega)
      omega
    let r := H - t' / 2
    have hr_ico : r ∈ Finset.Ico m H := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hr_run : runEv H h r σ = true := by
      rw [runEv_iff (by omega : r < H)]
      refine ⟨2 * H - 2 * r', by omega, by omega, ?_, fun j hj1 hj2 => ?_⟩
      · have hw1 := walkPos_revSlopes σ (2 * r) (by omega)
        have hw2 := walkPos_revSlopes σ (2 * H - 2 * r') (by omega)
        rw [show 2 * H - 2 * r = t' by omega] at hw1
        rw [show 2 * H - (2 * H - 2 * r') = 2 * r' by omega] at hw2
        omega
      · have hw1 := walkPos_revSlopes σ j (by omega)
        have hw2 := walkPos_revSlopes σ (2 * r) (by omega)
        rw [show 2 * H - 2 * r = t' by omega] at hw2
        have hmid_j := hmid' (2 * H - j) (by omega) (by omega)
        unfold revProf at hmid_j
        rw [show 2 * H - (2 * H - j) = j by omega] at hmid_j
        omega
    have hr_A : r ∈ A := Finset.mem_filter.mpr ⟨hr_ico, hr_run⟩
    refine ⟨r, hr_A, ?_⟩
    set s := Nat.find (hA_end r hr_A) with hs_def
    have hspec := Nat.find_spec (hA_end r hr_A)
    rw [← hs_def] at hspec
    rcases hspec with ⟨hr_lt_s, hs_le, heq_s, hmid_s⟩
    have hs_eq : s = H - r' := by
      have hw1 := walkPos_revSlopes σ (2 * r) (by omega)
      have hw2 := walkPos_revSlopes σ (2 * H - 2 * r') (by omega)
      rw [show 2 * H - 2 * r = t' by omega] at hw1
      rw [show 2 * H - (2 * H - 2 * r') = 2 * r' by omega] at hw2
      by_cases hsr : s = H - r'
      · exact hsr
      · exfalso
        rcases lt_or_gt_of_ne hsr with hlt | hgt
        · have hpos_s := (hmid' (2 * H - 2 * s) (by omega) (by omega)).1
          have hw_s := walkPos_revSlopes σ (2 * s) (by omega)
          omega
        · have hpos_r' := (hmid_s (2 * H - 2 * r') (by omega) (by omega)).1
          omega
    dsimp only; rw [← hs_def]; omega

/-- Leaf identity: at a terminal peak `h i = 0`, `valleyPot H h` equals the sum of all surviving bills. -/
theorem valleyPot_leaf {H i : ℕ} {h : ℕ → ℤ} {plusMarks minusMarks : Finset ℕ}
    (hinv : MarkInv H h i plusMarks minusMarks) (hz : h i = 0) :
    valleyPot H h =
      (∑ k ∈ plusMarks, walkL h (k - 1) (h k + 1) / 2) +
      (∑ k ∈ minusMarks, walkR H h (k + 1) (h k + 1) / 2) := by
  have hi : i ≤ 2 * H := hinv.peak.le_end
  have hi_even : i % 2 = 0 := by have := validProf_parity hinv.valid i hi; omega
  let m := i / 2
  have him : 2 * m = i := by omega
  -- Helper for left half of any MarkInv leaf
  have hleft_half : ∀ {H' i' : ℕ} {h' : ℕ → ℤ} {pM mM : Finset ℕ}
      (hi' : MarkInv H' h' i' pM mM), h' i' = 0 →
      ((i' / 2 : ℕ) : ℝ) / 2 - ∑ r ∈ Finset.range (i' / 2), probBool (runEv H' h' r) =
      ∑ k ∈ pM, walkL h' (k - 1) (h' k + 1) / 2 := by
    intro H' i' h' pM mM hi' hz'
    have hi'_le : i' ≤ 2 * H' := hi'.peak.le_end
    have hprob_half : ∀ r ∈ Finset.range (i' / 2),
        (1 : ℝ) / 2 - probBool (runEv H' h' r) =
        probBool (fun σ => if hr : 2 * r < 2 * H' then σ ⟨2 * r, hr⟩ && !walkREv H' h' (2 * r + 1) 1 σ else false) := by
      intro r hr
      have hr_lt := Finset.mem_range.mp hr
      have h2r : 2 * r < 2 * H' := by omega
      have hsum :
          probBool (runEv H' h' r) +
          probBool (fun σ => if hr : 2 * r < 2 * H' then σ ⟨2 * r, hr⟩ && !walkREv H' h' (2 * r + 1) 1 σ else false) =
          (1 : ℝ) / 2 := by
        have h1 : probBool (fun σ : Slopes H' => σ ⟨2 * r, h2r⟩) = (1 : ℝ) / 2 := by
          rw [probBool_cond_slope ⟨2 * r, h2r⟩ (fun σ => σ ⟨2 * r, h2r⟩) (fun _ => false) (fun _ => true)]
          · rw [probBool_const_false, probBool_const_true]; ring
          · intro σ; cases σ ⟨2 * r, h2r⟩ <;> simp
          · intro _ _; rfl
          · intro _ _; rfl
        rw [← h1]
        unfold probBool
        rw [← add_div, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro σ _
        unfold runEv
        simp only [h2r, ↓reduceDIte]
        by_cases hσ : σ ⟨2 * r, h2r⟩ = true <;> by_cases hw : walkREv H' h' (2 * r + 1) 1 σ = true <;> simp [hσ, hw]
      linarith
    have hbill : ∀ k ∈ pM,
        probBool (fun σ : Slopes H' => if hk : k - 1 < 2 * H' then σ ⟨k - 1, hk⟩ && walkLEv H' h' (k - 1) (h' k + 1) σ else false) =
        walkL h' (k - 1) (h' k + 1) / 2 := by
      intro k hk
      have hkb := hi'.plus_bounds k hk
      have hkm1 : k - 1 < 2 * H' := by omega
      rw [probBool_cond_slope ⟨k - 1, hkm1⟩ _ (fun _ => false) (walkLEv H' h' (k - 1) (h' k + 1))]
      · rw [probBool_const_false, probBool_walkLEv H' h' (k - 1) (by omega) (h' k + 1), zero_add]
      · intro σ; simp only [hkm1, ↓reduceDIte]; cases σ ⟨k - 1, hkm1⟩ <;> simp
      · intro _ _; rfl
      · intro σ b
        exact walkLEv_congr (fun t ht => Function.update_of_ne (by intro heq; subst heq; simp at ht) _ _)
    have hL1 :
        ((i' / 2 : ℕ) : ℝ) / 2 - ∑ r ∈ Finset.range (i' / 2), probBool (runEv H' h' r) =
        ∑ r ∈ Finset.range (i' / 2),
          probBool (fun σ => if hr : 2 * r < 2 * H' then σ ⟨2 * r, hr⟩ && !walkREv H' h' (2 * r + 1) 1 σ else false) := by
      have hconst : ((i' / 2 : ℕ) : ℝ) / 2 = ∑ _r ∈ Finset.range (i' / 2), ((1 : ℝ) / 2) := by
        simp [div_eq_mul_inv]
      rw [hconst, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hprob_half
    rw [hL1]
    have hR1 :
        (∑ k ∈ pM, walkL h' (k - 1) (h' k + 1) / 2) =
        ∑ k ∈ pM, probBool (fun σ : Slopes H' =>
          if hk : k - 1 < 2 * H' then σ ⟨k - 1, hk⟩ && walkLEv H' h' (k - 1) (h' k + 1) σ else false) :=
      Finset.sum_congr rfl (fun k hk => (hbill k hk).symm)
    rw [hR1]
    unfold probBool
    rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, Finset.sum_comm (s := pM)]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    exact leaf_left_bijection hi' hz' σ
  -- Split valleyPot H h into left (< m) and right (≥ m)
  have hsplit_runs :
      completedRuns H h =
      (∑ r ∈ Finset.range m, probBool (runEv H h r)) +
      (∑ r ∈ Finset.Ico m H, probBool (runEv H h r)) := by
    rw [completedRuns_eq_sum_probBool]
    have hrange : Finset.range H = Finset.range m ∪ Finset.Ico m H := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m H) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega
    rw [hrange, Finset.sum_union hdisj]
  have hL_eq := hleft_half hinv hz
  have hrev_hz : revProf H h (2 * H - i) = 0 := by
    simp [revProf, show 2 * H - (2 * H - i) = i by omega, hz]
  have hR_eq := hleft_half hinv.rev hrev_hz
  have hrev_m : (2 * H - i) / 2 = H - m := by omega
  rw [hrev_m] at hR_eq
  have hright_runs := completedRuns_right_eq_rev_left (h := h) (by omega : m ≤ H) (by rw [him]; exact hz)
  have hrev_bills :
      (∑ k' ∈ minusMarks.image (fun k => 2 * H - k),
        walkL (revProf H h) (k' - 1) (revProf H h k' + 1) / 2) =
      ∑ k ∈ minusMarks, walkR H h (k + 1) (h k + 1) / 2 := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      have hkb := hinv.minus_bounds k hk
      have hrev_k : revProf H h (2 * H - k) = h k := by
        simp [revProf, show 2 * H - (2 * H - k) = k by omega]
      rw [hrev_k, walkL_eq_walkR_revProf H (revProf H h) (2 * H - k - 1) (by omega) (h k + 1)]
      have hidx : 2 * H - (2 * H - k - 1) = k + 1 := by omega
      rw [hidx]
      congr 1
      have hrev_rev : ∀ j ≤ 2 * H, revProf H (revProf H h) j = h j := by
        intro j hj; simp [revProf, show 2 * H - (2 * H - j) = j by omega]
      -- walkR depends only on values ≤ 2 * H
      have hcongr : ∀ a ≤ 2 * H, ∀ y, walkR H (revProf H (revProf H h)) a y = walkR H h a y := by
        intro a ha y
        induction hd : 2 * H - a generalizing a y with
        | zero =>
          have : a = 2 * H := by omega
          subst this; conv_lhs => rw [walkR]
          conv_rhs => rw [walkR]
          simp [hrev_rev (2 * H) le_rfl]
        | succ d ih =>
          have halt : a < 2 * H := by omega
          conv_lhs => rw [walkR]
          conv_rhs => rw [walkR]
          rw [hrev_rev a ha]
          simp only [halt, ↓reduceDIte]
          split_ifs
          · rfl
          · rfl
          · rw [ih (a + 1) (by omega) (y - 1) (by omega), ih (a + 1) (by omega) (y + 1) (by omega)]
      exact hcongr (k + 1) (by omega) (h k + 1)
    · intro a ha b hb heq
      have h1 := hinv.minus_bounds a ha
      have h2 := hinv.minus_bounds b hb
      omega
  unfold valleyPot
  rw [hsplit_runs, hright_runs, ← hrev_bills]
  have hm_cast : (H : ℝ) = ((m : ℕ) : ℝ) + ((H - m : ℕ) : ℝ) := by
    have : H = m + (H - m) := by omega
    exact_mod_cast this
  linarith

/-! ### Part 4C: Tree Expectation Accounting & Exact Closed-Form Score -/

theorem walkL_congr_le {h1 h2 : ℕ → ℤ} {k : ℕ} (heq : ∀ j ≤ k, h1 j = h2 j) :
    ∀ y, walkL h1 k y = walkL h2 k y := by
  induction k with
  | zero =>
    intro y
    conv_lhs => rw [walkL]
    conv_rhs => rw [walkL]
    simp [heq 0 le_rfl]
  | succ k ih =>
    intro y
    conv_lhs => rw [walkL]
    conv_rhs => rw [walkL]
    rw [heq (k + 1) le_rfl]
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    split_ifs
    · rfl
    · rfl
    · rw [ih (fun j hj => heq j (by omega)), ih (fun j hj => heq j (by omega))]

theorem walkR_congr_ge {H : ℕ} {h1 h2 : ℕ → ℤ} {k : ℕ} (hk : k ≤ 2 * H)
    (heq : ∀ j, k ≤ j → j ≤ 2 * H → h1 j = h2 j) :
    ∀ y, walkR H h1 k y = walkR H h2 k y := by
  intro y
  induction hd : 2 * H - k generalizing k y with
  | zero =>
    have hkeq : k = 2 * H := by omega
    subst hkeq
    conv_lhs => rw [walkR]
    conv_rhs => rw [walkR]
    simp [heq (2 * H) le_rfl le_rfl]
  | succ d ih =>
    have hklt : k < 2 * H := by omega
    conv_lhs => rw [walkR]
    conv_rhs => rw [walkR]
    rw [heq k le_rfl (by omega)]
    simp only [hklt, ↓reduceDIte]
    split_ifs
    · rfl
    · rfl
    · rw [ih (k := k + 1) (by omega) (fun j hj1 hj2 => heq j (by omega) hj2) (y - 1) (by omega),
          ih (k := k + 1) (by omega) (fun j hj1 hj2 => heq j (by omega) hj2) (y + 1) (by omega)]

/-- Non-terminal score contribution of `valleyWordOf H h i`. -/
def nontermScore (H : ℕ) (h : ℕ → ℤ) (i : ℕ) : ℝ :=
  if hi : i ≤ 2 * H then
    if hpos : 0 < h i then
      have : pot H (lowerProf h i) < pot H h := by
        have := pot_lowerProf hi hpos; omega
      let h' := lowerProf h i
      let iL := climbLeft h' i
      let iR := climbRight H h' i
      product ⟨i, by omega⟩ (.mix halfPrice (valleyWordOf H h' iL) (valleyWordOf H h' iR)) +
        (nontermScore H h' iL + nontermScore H h' iR) / 2
    else 0
  else 0
termination_by pot H h

/-- Expected final potential at leaves of `valleyWordOf H h i`. -/
def expFinalPot (H : ℕ) (h : ℕ → ℤ) (i : ℕ) : ℝ :=
  if hi : i ≤ 2 * H then
    if hpos : 0 < h i then
      have : pot H (lowerProf h i) < pot H h := by
        have := pot_lowerProf hi hpos; omega
      let h' := lowerProf h i
      (expFinalPot H h' (climbLeft h' i) + expFinalPot H h' (climbRight H h' i)) / 2
    else valleyPot H h
  else 0
termination_by pot H h

/-- Expected final bill at leaves of `valleyWordOf H h i`. -/
def expFinalBill (H : ℕ) (h : ℕ → ℤ) (i : ℕ) (plusMarks minusMarks : Finset ℕ) : ℝ :=
  if hi : i ≤ 2 * H then
    if hpos : 0 < h i then
      have : pot H (lowerProf h i) < pot H h := by
        have := pot_lowerProf hi hpos; omega
      let h' := lowerProf h i
      let iL := climbLeft h' i
      let iR := climbRight H h' i
      (expFinalBill H h' iL (plusMarks.filter (fun k => k < iL)) (insert i minusMarks) +
       expFinalBill H h' iR (insert i plusMarks) (minusMarks.filter (fun k => iR < k))) / 2
    else
      (∑ k ∈ plusMarks, walkL h (k - 1) (h k + 1) / 2) +
      (∑ k ∈ minusMarks, walkR H h (k + 1) (h k + 1) / 2)
  else 0
termination_by pot H h

theorem Z_zero_valleyWordOf (H : ℕ) :
    ∀ (h : ℕ → ℤ) (i : ℕ), ValidProf H h → IsPeak H h i →
      Z 0 (valleyWordOf H h i) = 1 + nontermScore H h i := by
  intro h i hv hp
  induction hpot : pot H h using Nat.strong_induction_on generalizing h i with
  | h p ih =>
    have hi : i ≤ 2 * H := hp.le_end
    by_cases hpos : 0 < h i
    · rw [valleyWordOf_pos hi hpos]
      conv_rhs => rw [nontermScore]
      simp only [hi, hpos, ↓reduceDIte]
      have hv' := lowerProf_valid hv hp hpos
      have hpL := (climbLeft_lowerProf_peak hv hp hpos).2
      have hpR := (climbRight_lowerProf_peak hv hp hpos).2
      have hdec := pot_lowerProf hi hpos
      have ihL := ih (pot H (lowerProf h i)) (by omega) (lowerProf h i) (climbLeft (lowerProf h i) i) hv' hpL rfl
      have ihR := ih (pot H (lowerProf h i)) (by omega) (lowerProf h i) (climbRight H (lowerProf h i) i) hv' hpR rfl
      unfold Z at ihL ihR ⊢
      have hf : (fun x : ℝ => x ^ (1 + (0 : ℝ) / 2)) = id := by
        funext x; simp
      rw [hf] at ihL ihR ⊢
      simp only [score, id_eq]
      have hhp : halfPrice.val = (1 : ℝ) / 2 := rfl
      rw [hhp, ihL, ihR]
      ring
    · have hz : h i = 0 := by have := hp.nonneg; omega
      rw [valleyWordOf_zero hi hz]
      conv_rhs => rw [nontermScore]
      simp only [hi, hpos, ↓reduceDIte, add_zero]
      unfold Z; simp [score, product, up, down, surv]

theorem expFinalPot_eq_pot_add_score (H : ℕ) :
    ∀ (h : ℕ → ℤ) (i : ℕ), ValidProf H h → IsPeak H h i →
      expFinalPot H h i = valleyPot H h + nontermScore H h i := by
  intro h i hv hp
  induction hpot : pot H h using Nat.strong_induction_on generalizing h i with
  | h p ih =>
    have hi : i ≤ 2 * H := hp.le_end
    by_cases hpos : 0 < h i
    · conv_lhs => rw [expFinalPot]
      conv_rhs => rw [nontermScore]
      simp only [hi, hpos, ↓reduceDIte]
      have hv' := lowerProf_valid hv hp hpos
      have hpL := (climbLeft_lowerProf_peak hv hp hpos).2
      have hpR := (climbRight_lowerProf_peak hv hp hpos).2
      have hdec := pot_lowerProf hi hpos
      rw [ih (pot H (lowerProf h i)) (by omega) (lowerProf h i) _ hv' hpL rfl,
          ih (pot H (lowerProf h i)) (by omega) (lowerProf h i) _ hv' hpR rfl]
      have hstep := valleyPot_lowerProf hv hp hpos
      have hup := up_valleyWordOf_tail hv hp hpos
      have hdn := down_valleyWordOf_tail hv hp hpos
      have hprod : product ⟨i, by omega⟩
          (.mix halfPrice (valleyWordOf H (lowerProf h i) (climbLeft (lowerProf h i) i))
            (valleyWordOf H (lowerProf h i) (climbRight H (lowerProf h i) i))) =
          walkL h i (h i) * walkR H h i (h i) := by
        unfold product; rw [hup, hdn]; ring
      rw [hprod]
      linarith
    · conv_lhs => rw [expFinalPot]
      conv_rhs => rw [nontermScore]
      simp only [hi, hpos, ↓reduceDIte, add_zero]

theorem expFinalPot_eq_expFinalBill (H : ℕ) :
    ∀ (h : ℕ → ℤ) (i : ℕ) (plusMarks minusMarks : Finset ℕ),
      MarkInv H h i plusMarks minusMarks →
      expFinalPot H h i = expFinalBill H h i plusMarks minusMarks := by
  intro h i plusMarks minusMarks hinv
  induction hpot : pot H h using Nat.strong_induction_on generalizing h i plusMarks minusMarks with
  | h p ih =>
    have hi : i ≤ 2 * H := hinv.peak.le_end
    by_cases hpos : 0 < h i
    · conv_lhs => rw [expFinalPot]
      conv_rhs => rw [expFinalBill]
      simp only [hi, hpos, ↓reduceDIte]
      have hdec := pot_lowerProf hi hpos
      rw [ih (pot H (lowerProf h i)) (by omega) _ _ _ _ (hinv.stepLeft hpos) rfl,
          ih (pot H (lowerProf h i)) (by omega) _ _ _ _ (hinv.stepRight hpos) rfl]
    · have hz : h i = 0 := by have := hinv.peak.nonneg; omega
      conv_lhs => rw [expFinalPot]
      conv_rhs => rw [expFinalBill]
      simp only [hi, hpos, ↓reduceDIte]
      exact valleyPot_leaf hinv hz

theorem expFinalBill_eq (H : ℕ) :
    ∀ (h : ℕ → ℤ) (i : ℕ) (plusMarks minusMarks : Finset ℕ),
      MarkInv H h i plusMarks minusMarks →
      expFinalBill H h i plusMarks minusMarks =
        (∑ k ∈ plusMarks,
          (if hk : k ≤ 2 * H then up ⟨k, by omega⟩ (valleyWordOf H h i) else 0) *
            (walkL h (k - 1) (h k + 1) / 2)) +
        (∑ k ∈ minusMarks,
          (if hk : k ≤ 2 * H then down ⟨k, by omega⟩ (valleyWordOf H h i) else 0) *
            (walkR H h (k + 1) (h k + 1) / 2)) +
        2 * nontermScore H h i := by
  intro h i plusMarks minusMarks hinv
  induction hpot : pot H h using Nat.strong_induction_on generalizing h i plusMarks minusMarks with
  | h p ih =>
    have hi : i ≤ 2 * H := hinv.peak.le_end
    by_cases hpos : 0 < h i
    · have hi0 : 0 < i := hinv.peak.pos_gt_zero hinv.valid hpos
      have hi2 : i < 2 * H := hinv.peak.pos_lt_end hinv.valid hpos
      have hdec := pot_lowerProf hi hpos
      set h' := lowerProf h i
      set iL := climbLeft h' i
      set iR := climbRight H h' i
      have hinvL : MarkInv H h' iL (plusMarks.filter (fun k => k < iL)) (insert i minusMarks) :=
        hinv.stepLeft hpos
      have hinvR : MarkInv H h' iR (insert i plusMarks) (minusMarks.filter (fun k => iR < k)) :=
        hinv.stepRight hpos
      have ihL := ih (pot H h') (by omega) h' iL _ _ hinvL rfl
      have ihR := ih (pot H h') (by omega) h' iR _ _ hinvR rfl
      conv_lhs => rw [expFinalBill]
      conv_rhs => rw [nontermScore]
      simp only [hi, hpos, ↓reduceDIte]
      rw [ihL, ihR]
      -- Left-branch plusMarks sum: filter k < iL, since for k ≥ iL, up k (valleyWordOf H h' iL) = 0
      have hplusL :
          (∑ k ∈ plusMarks.filter (fun k => k < iL),
            (if hk : k ≤ 2 * H then up ⟨k, by omega⟩ (valleyWordOf H h' iL) else 0) *
              (walkL h' (k - 1) (h' k + 1) / 2)) =
          ∑ k ∈ plusMarks,
            (if hk : k ≤ 2 * H then up ⟨k, by omega⟩ (valleyWordOf H h' iL) else 0) *
              (walkL h (k - 1) (h k + 1) / 2) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k hk
        have hkb := hinv.plus_bounds k hk
        have hk2 : k ≤ 2 * H := by omega
        split_ifs with hlt
        · have hhk : h' k = h k := by simp [h', lowerProf, show k ≠ i by omega]
          have hwl : walkL h' (k - 1) (h' k + 1) = walkL h (k - 1) (h k + 1) := by
            rw [hhk]
            exact walkL_congr_le (fun j hj => by simp [h', lowerProf, show j ≠ i by omega]) _
          rw [hwl]
        · have hup0 : up ⟨k, by omega⟩ (valleyWordOf H h' iL) = 0 := by
            have hnot : ¬ (k < iL) := by omega
            by_cases hL_pos : 0 < h' iL
            · rw [valleyWordOf_pos hinvL.peak.le_end hL_pos]
              unfold up; simp [surv, Fin.lt_def, hnot]
            · have hz' : h' iL = 0 := by have := hinvL.peak.nonneg; omega
              rw [valleyWordOf_zero hinvL.peak.le_end hz']
              unfold up; simp [surv, Fin.lt_def, hnot]
          simp [hk2, hup0]
      -- Right-branch plusMarks sum: insert i plusMarks
      have hi_not_plus : i ∉ plusMarks := fun hmem => (lt_irrefl i) (hinv.plus_bounds i hmem).2
      have hplusR :
          (∑ k ∈ insert i plusMarks,
            (if hk : k ≤ 2 * H then up ⟨k, by omega⟩ (valleyWordOf H h' iR) else 0) *
              (walkL h' (k - 1) (h' k + 1) / 2)) =
          up ⟨i, by omega⟩ (valleyWordOf H h' iR) * (walkL h' (i - 1) (h' i + 1) / 2) +
          ∑ k ∈ plusMarks,
            (if hk : k ≤ 2 * H then up ⟨k, by omega⟩ (valleyWordOf H h' iR) else 0) *
              (walkL h (k - 1) (h k + 1) / 2) := by
        rw [Finset.sum_insert hi_not_plus]
        simp only [hi, ↓reduceDIte]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hkb := hinv.plus_bounds k hk
        have hhk : h' k = h k := by simp [h', lowerProf, show k ≠ i by omega]
        have hwl : walkL h' (k - 1) (h' k + 1) = walkL h (k - 1) (h k + 1) := by
          rw [hhk]
          exact walkL_congr_le (fun j hj => by simp [h', lowerProf, show j ≠ i by omega]) _
        rw [hwl]
      -- Right-branch minusMarks sum: filter iR < k, since for k ≤ iR, down k (valleyWordOf H h' iR) = 0
      have hminusR :
          (∑ k ∈ minusMarks.filter (fun k => iR < k),
            (if hk : k ≤ 2 * H then down ⟨k, by omega⟩ (valleyWordOf H h' iR) else 0) *
              (walkR H h' (k + 1) (h' k + 1) / 2)) =
          ∑ k ∈ minusMarks,
            (if hk : k ≤ 2 * H then down ⟨k, by omega⟩ (valleyWordOf H h' iR) else 0) *
              (walkR H h (k + 1) (h k + 1) / 2) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k hk
        have hkb := hinv.minus_bounds k hk
        have hk2 : k ≤ 2 * H := by omega
        split_ifs with hgt
        · have hhk : h' k = h k := by simp [h', lowerProf, show k ≠ i by omega]
          have hwr : walkR H h' (k + 1) (h' k + 1) = walkR H h (k + 1) (h k + 1) := by
            rw [hhk]
            exact walkR_congr_ge (by omega) (fun j hj1 _ => by simp [h', lowerProf, show j ≠ i by omega]) _
          rw [hwr]
        · have hdn0 : down ⟨k, by omega⟩ (valleyWordOf H h' iR) = 0 := by
            have hnot : ¬ (iR < k) := by omega
            by_cases hR_pos : 0 < h' iR
            · rw [valleyWordOf_pos hinvR.peak.le_end hR_pos]
              unfold down; simp [surv, Fin.lt_def, hnot]
            · have hz' : h' iR = 0 := by have := hinvR.peak.nonneg; omega
              rw [valleyWordOf_zero hinvR.peak.le_end hz']
              unfold down; simp [surv, Fin.lt_def, hnot]
          simp [hk2, hdn0]
      -- Left-branch minusMarks sum: insert i minusMarks
      have hi_not_minus : i ∉ minusMarks := fun hmem => (lt_irrefl i) (hinv.minus_bounds i hmem).1
      have hminusL :
          (∑ k ∈ insert i minusMarks,
            (if hk : k ≤ 2 * H then down ⟨k, by omega⟩ (valleyWordOf H h' iL) else 0) *
              (walkR H h' (k + 1) (h' k + 1) / 2)) =
          down ⟨i, by omega⟩ (valleyWordOf H h' iL) * (walkR H h' (i + 1) (h' i + 1) / 2) +
          ∑ k ∈ minusMarks,
            (if hk : k ≤ 2 * H then down ⟨k, by omega⟩ (valleyWordOf H h' iL) else 0) *
              (walkR H h (k + 1) (h k + 1) / 2) := by
        rw [Finset.sum_insert hi_not_minus]
        simp only [hi, ↓reduceDIte]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hkb := hinv.minus_bounds k hk
        have hhk : h' k = h k := by simp [h', lowerProf, show k ≠ i by omega]
        have hwr : walkR H h' (k + 1) (h' k + 1) = walkR H h (k + 1) (h k + 1) := by
          rw [hhk]
          exact walkR_congr_ge (by omega) (fun j hj1 _ => by simp [h', lowerProf, show j ≠ i by omega]) _
        rw [hwr]
      -- Combine plusMarks averages into up k (valleyWordOf H h i)
      have hplus_comb :
          ((∑ k ∈ plusMarks,
              (if hk : k ≤ 2 * H then up ⟨k, by omega⟩ (valleyWordOf H h' iL) else 0) *
                (walkL h (k - 1) (h k + 1) / 2)) +
           (∑ k ∈ plusMarks,
              (if hk : k ≤ 2 * H then up ⟨k, by omega⟩ (valleyWordOf H h' iR) else 0) *
                (walkL h (k - 1) (h k + 1) / 2))) / 2 =
          ∑ k ∈ plusMarks,
            (if hk : k ≤ 2 * H then up ⟨k, by omega⟩ (valleyWordOf H h i) else 0) *
              (walkL h (k - 1) (h k + 1) / 2) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k hk
        have hkb := hinv.plus_bounds k hk
        have hk2 : k ≤ 2 * H := by omega
        simp only [hk2, ↓reduceDIte]
        rw [valleyWordOf_pos hi hpos]
        have hup_emit : up ⟨k, by omega⟩ (.emit ⟨i, by omega⟩
            (.mix halfPrice (valleyWordOf H h' iL) (valleyWordOf H h' iR))) =
            (up ⟨k, by omega⟩ (valleyWordOf H h' iL) + up ⟨k, by omega⟩ (valleyWordOf H h' iR)) / 2 := by
          unfold up
          simp only [surv, Fin.lt_def, hkb.2, ↓reduceIte]
          have hhp : halfPrice.val = (1 : ℝ) / 2 := rfl
          rw [hhp]; ring
        rw [hup_emit]; ring
      -- Combine minusMarks averages into down k (valleyWordOf H h i)
      have hminus_comb :
          ((∑ k ∈ minusMarks,
              (if hk : k ≤ 2 * H then down ⟨k, by omega⟩ (valleyWordOf H h' iL) else 0) *
                (walkR H h (k + 1) (h k + 1) / 2)) +
           (∑ k ∈ minusMarks,
              (if hk : k ≤ 2 * H then down ⟨k, by omega⟩ (valleyWordOf H h' iR) else 0) *
                (walkR H h (k + 1) (h k + 1) / 2))) / 2 =
          ∑ k ∈ minusMarks,
            (if hk : k ≤ 2 * H then down ⟨k, by omega⟩ (valleyWordOf H h i) else 0) *
              (walkR H h (k + 1) (h k + 1) / 2) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k hk
        have hkb := hinv.minus_bounds k hk
        have hk2 : k ≤ 2 * H := by omega
        simp only [hk2, ↓reduceDIte]
        rw [valleyWordOf_pos hi hpos]
        have hdn_emit : down ⟨k, by omega⟩ (.emit ⟨i, by omega⟩
            (.mix halfPrice (valleyWordOf H h' iL) (valleyWordOf H h' iR))) =
            (down ⟨k, by omega⟩ (valleyWordOf H h' iL) + down ⟨k, by omega⟩ (valleyWordOf H h' iR)) / 2 := by
          unfold down
          simp only [surv, Fin.lt_def, hkb.1, ↓reduceIte]
          have hhp : halfPrice.val = (1 : ℝ) / 2 := rfl
          rw [hhp]; ring
        rw [hdn_emit]; ring
      -- Relations walkR (i+1) (h i - 1) = 2 * walkR i (h i) and walkL (i-1) (h i - 1) = 2 * walkL i (h i)
      have hR_rel : walkR H h (i + 1) (h i - 1) = 2 * walkR H h i (h i) := by
        have ht := up_valleyWordOf_tail hinv.valid hinv.peak hpos
        have hr := up_valleyWordOf_right hinv.valid hinv.peak hpos
        have hL_lt : iL < i := (climbLeft_lowerProf_peak hinv.valid hinv.peak hpos).1
        have hnot : ¬ (i < iL) := by omega
        have hL_zero : up ⟨i, by omega⟩ (valleyWordOf H h' iL) = 0 := by
          by_cases hL_pos : 0 < h' iL
          · rw [valleyWordOf_pos hinvL.peak.le_end hL_pos]
            unfold up; simp [surv, Fin.lt_def, hnot]
          · have hz' : h' iL = 0 := by have := hinvL.peak.nonneg; omega
            rw [valleyWordOf_zero hinvL.peak.le_end hz']
            unfold up; simp [surv, Fin.lt_def, hnot]
        have hmix : up ⟨i, by omega⟩ (.mix halfPrice (valleyWordOf H h' iL) (valleyWordOf H h' iR)) =
            (up ⟨i, by omega⟩ (valleyWordOf H h' iL) + up ⟨i, by omega⟩ (valleyWordOf H h' iR)) / 2 := by
          unfold up; simp only [surv]; have hhp : halfPrice.val = (1 : ℝ) / 2 := rfl; rw [hhp]; ring
        linarith
      have hL_rel : walkL h (i - 1) (h i - 1) = 2 * walkL h i (h i) := by
        have ht := down_valleyWordOf_tail hinv.valid hinv.peak hpos
        have hl := down_valleyWordOf_left hinv.valid hinv.peak hpos
        have hR_gt : i < iR := (climbRight_lowerProf_peak hinv.valid hinv.peak hpos).1
        have hnot : ¬ (iR < i) := by omega
        have hR_zero : down ⟨i, by omega⟩ (valleyWordOf H h' iR) = 0 := by
          by_cases hR_pos : 0 < h' iR
          · rw [valleyWordOf_pos hinvR.peak.le_end hR_pos]
            unfold down; simp [surv, Fin.lt_def, hnot]
          · have hz' : h' iR = 0 := by have := hinvR.peak.nonneg; omega
            rw [valleyWordOf_zero hinvR.peak.le_end hz']
            unfold down; simp [surv, Fin.lt_def, hnot]
        have hmix : down ⟨i, by omega⟩ (.mix halfPrice (valleyWordOf H h' iL) (valleyWordOf H h' iR)) =
            (down ⟨i, by omega⟩ (valleyWordOf H h' iL) + down ⟨i, by omega⟩ (valleyWordOf H h' iR)) / 2 := by
          unfold down; simp only [surv]; have hhp : halfPrice.val = (1 : ℝ) / 2 := rfl; rw [hhp]; ring
        linarith
      have hnew_R :
          up ⟨i, by omega⟩ (valleyWordOf H h' iR) * (walkL h' (i - 1) (h' i + 1) / 2) =
          2 * (walkL h i (h i) * walkR H h i (h i)) := by
        rw [up_valleyWordOf_right hinv.valid hinv.peak hpos]
        have hhi : h' i + 1 = h i - 1 := by simp [h', lowerProf]; omega
        rw [hhi, walkL_congr_le (h2 := h) (fun j hj => by simp [h', lowerProf, show j ≠ i by omega]), hR_rel, hL_rel]
        ring
      have hnew_L :
          down ⟨i, by omega⟩ (valleyWordOf H h' iL) * (walkR H h' (i + 1) (h' i + 1) / 2) =
          2 * (walkL h i (h i) * walkR H h i (h i)) := by
        rw [down_valleyWordOf_left hinv.valid hinv.peak hpos]
        have hhi : h' i + 1 = h i - 1 := by simp [h', lowerProf]; omega
        rw [hhi, walkR_congr_ge (h2 := h) (by omega) (fun j hj1 _ => by simp [h', lowerProf, show j ≠ i by omega]), hR_rel, hL_rel]
        ring
      have hprod : product ⟨i, by omega⟩ (.mix halfPrice (valleyWordOf H h' iL) (valleyWordOf H h' iR)) =
          walkL h i (h i) * walkR H h i (h i) := by
        unfold product
        rw [up_valleyWordOf_tail hinv.valid hinv.peak hpos, down_valleyWordOf_tail hinv.valid hinv.peak hpos]
        ring
      rw [hplusL, hplusR, hminusL, hminusR, hnew_R, hnew_L, hprod]
      linarith
    · have hz : h i = 0 := by have := hinv.peak.nonneg; omega
      conv_lhs => rw [expFinalBill]
      conv_rhs => rw [nontermScore]
      simp only [hi, hpos, ↓reduceDIte, mul_zero, add_zero]
      rw [valleyWordOf_zero hi hz]
      have h1 :
          (∑ k ∈ plusMarks,
            (if hk : k ≤ 2 * H then up ⟨k, Nat.lt_succ_of_le hk⟩ (.emit ⟨i, Nat.lt_succ_of_le hi⟩ .stop) else 0) *
              (walkL h (k - 1) (h k + 1) / 2)) =
          ∑ k ∈ plusMarks, walkL h (k - 1) (h k + 1) / 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkb := hinv.plus_bounds k hk
        have hk2 : k ≤ 2 * H := by omega
        simp only [hk2, ↓reduceDIte]
        unfold up; simp [surv, Fin.lt_def, hkb.2]
      have h2 :
          (∑ k ∈ minusMarks,
            (if hk : k ≤ 2 * H then down ⟨k, Nat.lt_succ_of_le hk⟩ (.emit ⟨i, Nat.lt_succ_of_le hi⟩ .stop) else 0) *
              (walkR H h (k + 1) (h k + 1) / 2)) =
          ∑ k ∈ minusMarks, walkR H h (k + 1) (h k + 1) / 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkb := hinv.minus_bounds k hk
        have hk2 : k ≤ 2 * H := by omega
        simp only [hk2, ↓reduceDIte]
        unfold down; simp [surv, Fin.lt_def, hkb.1]
      rw [h1, h2]

theorem nontermScore_initProf (H : ℕ) :
    nontermScore H (initProf H) H = valleyPot H (initProf H) := by
  have h1 := expFinalPot_eq_pot_add_score H (initProf H) H (initProf_valid H) (initProf_peak H)
  have h2 := expFinalPot_eq_expFinalBill H (initProf H) H ∅ ∅ (MarkInv.init H)
  have h3 := expFinalBill_eq H (initProf H) H ∅ ∅ (MarkInv.init H)
  simp only [Finset.sum_empty, zero_add] at h3
  linarith

end Accounting

end Valley

/-! ## Section 5: Exported Theorems (`OneExponent` namespace) -/

/-- Exact closed-form `q = 1` (`s = 0`) identity for the valley slide-walk word tree `valleyWord H`:
    `Z 0 (valleyWord H) = 1/2 + (1/2) * (2*H + 1) * Nat.choose (2*H) H / 4^H`. -/
theorem valleyWord_Z_zero_exact (H : ℕ) :
    Z 0 (Valley.valleyWord H) =
      (1 : ℝ) / 2 + (1 : ℝ) / 2 * ((2 * H + 1 : ℕ) : ℝ) *
        ((Nat.choose (2 * H) H : ℝ) / (4 : ℝ) ^ H) := by
  unfold Valley.valleyWord
  rw [Valley.Z_zero_valleyWordOf H (Valley.initProf H) H
        (Valley.initProf_valid H) (Valley.initProf_peak H),
      Valley.nontermScore_initProf H,
      Valley.valleyPot_initProf H]
  unfold Valley.centralBinomProb
  push_cast
  ring

/-- Explicit quantitative `q = 1` lower bound for every `H ≥ 1`:
    `(1 / 4) * sqrt (2 * H + 1) ≤ D 0 (2 * H + 1)`. -/
theorem valley_lower_bound_quarter_sqrt {H : ℕ} (hH : 1 ≤ H) :
    (1 / 4 : ℝ) * Real.sqrt ((2 * H + 1 : ℕ) : ℝ) ≤ D 0 (2 * H + 1) := by
  have hZD : Z 0 (Valley.valleyWord H) ≤ D 0 (2 * H + 1) :=
    Z_le_D (by norm_num : (-1 : ℝ) ≤ 0) (Valley.valleyWord H)
  have hexact := valleyWord_Z_zero_exact H
  have hcb := Valley.centralBinomProb_lower H hH
  unfold Valley.centralBinomProb at hcb
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have h2H1_pos : (0 : ℝ) < ((2 * H + 1 : ℕ) : ℝ) := by positivity
  have hsqrtH_pos : (0 : ℝ) < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
  have hsqrt2H1_pos : (0 : ℝ) < Real.sqrt ((2 * H + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr h2H1_pos
  -- Since 2 * H + 1 ≥ H, sqrt(2*H+1) / (4 * sqrt(H)) ≥ 1/4, so (1/2) * (2*H+1) / (2 * sqrt H) ≥ (1/4) * sqrt(2*H+1)
  have hsq_le : Real.sqrt (H : ℝ) ≤ Real.sqrt ((2 * H + 1 : ℕ) : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast (show H ≤ 2 * H + 1 by omega)
  have hstep1 :
      (1 / 4 : ℝ) * Real.sqrt ((2 * H + 1 : ℕ) : ℝ) ≤
      (1 : ℝ) / 2 * ((2 * H + 1 : ℕ) : ℝ) * (1 / (2 * Real.sqrt (H : ℝ))) := by
    rw [show (1 : ℝ) / 2 * ((2 * H + 1 : ℕ) : ℝ) * (1 / (2 * Real.sqrt (H : ℝ))) =
        ((2 * H + 1 : ℕ) : ℝ) / (4 * Real.sqrt (H : ℝ)) by ring]
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt ((2 * H + 1 : ℕ) : ℝ) * Real.sqrt ((2 * H + 1 : ℕ) : ℝ) =
        ((2 * H + 1 : ℕ) : ℝ) := Real.mul_self_sqrt h2H1_pos.le
    nlinarith
  have hstep2 :
      (1 : ℝ) / 2 * ((2 * H + 1 : ℕ) : ℝ) * (1 / (2 * Real.sqrt (H : ℝ))) ≤
      (1 : ℝ) / 2 + (1 : ℝ) / 2 * ((2 * H + 1 : ℕ) : ℝ) *
        ((Nat.choose (2 * H) H : ℝ) / (4 : ℝ) ^ H) := by
    nlinarith
  linarith

/-- Existential asymptotic `q = 1` lower bound matching `VALLEY_PROOF.md`. -/
theorem valley_lower_bound_sqrt :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℕ, 1 ≤ H →
      c * Real.sqrt ((2 * H + 1 : ℕ) : ℝ) ≤ D 0 (2 * H + 1) :=
  ⟨1 / 4, by norm_num, fun _ hH => valley_lower_bound_quarter_sqrt hH⟩

/-- Flagship unconditional matching-duality theorem at `q = 1` (`s = 0`),
    combining `VALLEY_PROOF` (`valley_lower_bound_quarter_sqrt`) and
    `HEAT_PROOF` (`heat_pressure_zero_sqrt`):
    `∃ c > 0, ∀ H ≥ 1, c * √(2H+1) ≤ D 0 (2H+1) ≤ √(2H+1)`. -/
theorem q1_exact_sharpness_sqrt :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℕ, 1 ≤ H →
      c * Real.sqrt ((2 * H + 1 : ℕ) : ℝ) ≤ D 0 (2 * H + 1) ∧
      D 0 (2 * H + 1) ≤ Real.sqrt ((2 * H + 1 : ℕ) : ℝ) := by
  refine ⟨1 / 4, by norm_num, fun H hH => ⟨valley_lower_bound_quarter_sqrt hH, ?_⟩⟩
  exact heat_pressure_zero_sqrt (by omega : 2 ≤ 2 * H + 1)

end OneExponent
