import OneExponent.Prelude
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
  A small, kernel-checked core for the obstruction and board arguments in the
  v2 appendices.  The numerical statements below are deliberately kept as
  rational arithmetic; no external certificate is imported as a theorem.
-/
namespace OneExponent.V2Core

noncomputable section

open OneExponent

/-! ## The numerical walls recorded in the proof notes -/

def fixedProfileG : ℚ := 3027177 / 5000000

def ternaryWallG : ℚ := 1001823 / 5000000

def fixedProfileGap : ℚ := 4438971 / 10^14

def mass32MarginMM : ℚ := 397899 / 8000000000000
def mass32MarginMP : ℚ := 49718037 / 10^15
def mass32MarginPM : ℚ := 49719161 / 10^15
def mass32MarginPP : ℚ := 310673 / 6250000000000

def ternaryMargin : ℚ := 118385977 / 625000000000000

theorem fixedProfileG_pos : 0 < fixedProfileG := by
  norm_num [fixedProfileG]

theorem ternaryWallG_pos : 0 < ternaryWallG := by
  norm_num [ternaryWallG]

theorem fixedProfileG_lt_one : fixedProfileG < 1 := by
  norm_num [fixedProfileG]

theorem fixedProfileGap_pos : 0 < fixedProfileGap := by
  norm_num [fixedProfileGap]

theorem mass32_margins_pos :
    0 < mass32MarginMM ∧ 0 < mass32MarginMP ∧
      0 < mass32MarginPM ∧ 0 < mass32MarginPP := by
  norm_num [mass32MarginMM, mass32MarginMP, mass32MarginPM, mass32MarginPP]

theorem ternaryMargin_pos : 0 < ternaryMargin := by
  norm_num [ternaryMargin]

theorem fixedProfileG_gt_half : (1 : ℚ) / 2 < fixedProfileG := by
  norm_num [fixedProfileG]

theorem ternaryWallG_gt_one_fifth : (1 : ℚ) / 5 < ternaryWallG := by
  norm_num [ternaryWallG]

/-- The insertion right side is monotone in the rate when the entropy increment
is nonnegative.  This is the only monotonicity used when a wall excludes all
smaller rates. -/
theorem insertion_rhs_mono {b h r₁ r₂ : ℝ}
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hr : r₁ ≤ r₂) :
    2 * b * r₁ * Real.log 4 + (1 + r₁) / 2 * h ≤
      2 * b * r₂ * Real.log 4 + (1 + r₂) / 2 * h := by
  have hlog : 0 ≤ Real.log (4 : ℝ) := by
    exact Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb) hlog,
    mul_nonneg hh (sub_nonneg.mpr hr)]

/-! ## Scalar channels and path telescoping -/

/-- Cost accumulated along a finite directed path, starting at `x` and then
visiting the vertices in the supplied list. -/
def pathCost {α : Type*} (c : α → α → ℝ) (x : α) : List α → ℝ
  | [] => 0
  | y :: ys => c x y + pathCost c y ys

/-- The corresponding telescoping potential drop. -/
def pathDrop {α : Type*} (f : α → ℝ) (x : α) : List α → ℝ
  | [] => 0
  | y :: ys => f x - f y + pathDrop f y ys

/-- A Mañé edge inequality telescopes on every finite path. -/
theorem pathCost_le {α : Type*} (c : α → α → ℝ) (f : α → ℝ)
    (q : ℝ) (hEdge : ∀ x y, c x y + f y - f x ≤ q) (x : α) :
    ∀ ys, pathCost c x ys ≤ q * ys.length + pathDrop f x ys
  | [] => by simp [pathCost, pathDrop]
  | y :: ys => by
      have h₁ := hEdge x y
      have h₂ := pathCost_le c f q hEdge y ys
      calc
        pathCost c x (y :: ys) = c x y + pathCost c y ys := rfl
        _ ≤ (q - f y + f x) +
            (q * (ys.length : ℝ) + pathDrop f y ys) := by linarith
        _ = q * ((y :: ys).length : ℝ) + pathDrop f x (y :: ys) := by
          simp [pathDrop, List.length_cons]
          ring

/-- A one-edge cycle has nonpositive excess whenever both orientations obey the
same scalar potential inequality. -/
theorem two_cycle_excess_nonpos {α : Type*} (c : α → α → ℝ) (f : α → ℝ)
    (q : ℝ) (x y : α)
    (hxy : c x y + f y - f x ≤ q)
    (hyx : c y x + f x - f y ≤ q) :
    c x y + c y x ≤ 2 * q := by
  linarith

/-- If the edge bound has zero right side, every directed two-cycle has
nonpositive excess. -/
theorem two_cycle_nonpos {α : Type*} (c : α → α → ℝ) (f : α → ℝ)
    (x y : α)
    (hxy : c x y + f y - f x ≤ 0)
    (hyx : c y x + f x - f y ≤ 0) :
    c x y + c y x ≤ 0 := by
  linarith

/-- The scalar Mañé condition. -/
def Mane {α : Type*} (c : α → α → ℝ) (f : α → ℝ) (q : ℝ) : Prop :=
  ∀ x y, c x y + f y - f x ≤ q

/-- Necessity: a scalar potential bounds every finite path by its edge budget
plus the telescoping potential drop. -/
theorem mane_necessary {α : Type*} {c : α → α → ℝ} {f : α → ℝ} {q : ℝ}
    (h : Mane c f q) :
    ∀ x ys, pathCost c x ys ≤ q * ys.length + pathDrop f x ys := by
  intro x ys
  exact pathCost_le c f q h x ys

/-- Sufficiency in the converse direction: checking the path inequalities on
all one-edge paths recovers the local Mañé condition. -/
theorem mane_sufficient {α : Type*} {c : α → α → ℝ} {f : α → ℝ} {q : ℝ}
    (h : ∀ x ys, pathCost c x ys ≤ q * ys.length + pathDrop f x ys) :
    Mane c f q := by
  intro x y
  have hy := h x [y]
  dsimp [pathCost, pathDrop] at hy
  norm_num at hy
  linarith

theorem pathDrop_eq_getLastD {α : Type*} (f : α → ℝ) (x : α) :
    ∀ ys, pathDrop f x ys = f x - f (ys.getLastD x)
  | [] => by simp [pathDrop]
  | y :: ys => by
      rw [pathDrop, pathDrop_eq_getLastD f y ys, List.getLastD_cons]
      ring

/-- A bounded potential gives a uniform (two-endpoint) bound on the excess
along every path. -/
theorem mane_bounded_excess {α : Type*} {c : α → α → ℝ} {f : α → ℝ} {q M : ℝ}
    (hM : Mane c f q) (hbound : ∀ x, |f x| ≤ M) :
    ∀ x ys, pathCost c x ys - q * ys.length ≤ 2 * M := by
  intro x ys
  have hp := mane_necessary hM x ys
  rw [pathDrop_eq_getLastD f x ys] at hp
  have h₁ := hbound x
  have h₂ := hbound (ys.getLastD x)
  have hdrop : f x - f (ys.getLastD x) ≤ 2 * M := by
    nlinarith [neg_le_of_abs_le h₂, le_of_abs_le h₁]
  linarith

/-! ## The depth-independent root correction -/

theorem m2_sigma_ge_one {σ lam k : ℝ} (hk : 1 < k)
    (hterminal : Real.log k ≤ lam) (hinsertion : lam ≤ σ * Real.log k) :
    1 ≤ σ := by
  have hlog : 0 < Real.log k := Real.log_pos hk
  by_contra hσ
  have hσ' : σ < 1 := lt_of_not_ge hσ
  have hprod : σ * Real.log k < 1 * Real.log k :=
    (mul_lt_mul_right hlog).2 hσ'
  linarith

/-- In the normalization of the root-correction appendix, `σ = 3g - 1`.
The first-insertion and terminal bounds therefore force the two-thirds wall. -/
theorem m2_asymptotic_obstruction {g σ lam k : ℝ} (hk : 1 < k)
    (hsigma : σ = 3 * g - 1) (hterminal : Real.log k ≤ lam)
    (hinsertion : lam ≤ σ * Real.log k) :
    (2 : ℝ) / 3 ≤ g := by
  have hs : 1 ≤ σ := m2_sigma_ge_one hk hterminal hinsertion
  rw [hsigma] at hs
  linarith

/-! ## Frank--Wolfe recurrence and its closed rate -/

theorem frank_wolfe_step_identity (η L : ℝ) (t : ℕ) :
    (1 - 2 / ((t : ℝ) + 2)) * (2 * η + 8 * L / ((t : ℝ) + 2)) +
      2 * η * (2 / ((t : ℝ) + 2)) + 2 * L * (2 / ((t : ℝ) + 2)) ^ 2 =
      2 * η + 8 * L / ((t : ℝ) + 2) - 8 * L / ((t : ℝ) + 2) ^ 2 := by
  have ht : (t : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem frank_wolfe_rate {H : ℕ → ℝ} (η L : ℝ) (hη : 0 ≤ η) (hL : 0 ≤ L)
    (h₀ : H 1 ≤ 2 * η + 8 * L / 3)
    (hrec : ∀ t : ℕ, 1 ≤ t →
      H (t + 1) ≤ (1 - 2 / ((t : ℝ) + 2)) * H t +
        2 * η * (2 / ((t : ℝ) + 2)) + 2 * L * (2 / ((t : ℝ) + 2)) ^ 2) :
    ∀ t : ℕ, 1 ≤ t → H t ≤ 2 * η + 8 * L / ((t : ℝ) + 2) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases hz : t = 0
      · subst t
        norm_num at *
        exact h₀
      · have htp : 1 ≤ t := by omega
        have hr := hrec t htp
        have hi := ih htp
        have hd₂ : 0 < (t : ℝ) + 2 := by positivity
        have hfrac : ((t : ℝ) + 1) / ((t : ℝ) + 2) ^ 2 ≤
            1 / ((t : ℝ) + 3) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          nlinarith
        have hh := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 8 * L)
        have hid : 2 * η + 8 * L / ((t : ℝ) + 2) -
            8 * L / ((t : ℝ) + 2) ^ 2 =
            2 * η + 8 * L * (((t : ℝ) + 1) / ((t : ℝ) + 2) ^ 2) := by
          field_simp
          ring
        have halg : 2 * η + 8 * L / ((t : ℝ) + 2) -
            8 * L / ((t : ℝ) + 2) ^ 2 ≤ 2 * η + 8 * L / ((t : ℝ) + 3) := by
          calc
            _ = 2 * η + 8 * L * (((t : ℝ) + 1) / ((t : ℝ) + 2) ^ 2) := hid
            _ ≤ 2 * η + 8 * L * (1 / ((t : ℝ) + 3)) := by linarith
            _ = _ := by ring
        have hcoef : 0 ≤ 1 - 2 / ((t : ℝ) + 2) := by
          apply sub_nonneg.mpr
          apply (div_le_iff₀ hd₂).2
          linarith
        have hstep : H (t + 1) ≤ 2 * η + 8 * L / ((t : ℝ) + 2) -
            8 * L / ((t : ℝ) + 2) ^ 2 := by
          calc
            H (t + 1) ≤ (1 - 2 / ((t : ℝ) + 2)) * H t +
                2 * η * (2 / ((t : ℝ) + 2)) +
                2 * L * (2 / ((t : ℝ) + 2)) ^ 2 := hr
            _ ≤ (1 - 2 / ((t : ℝ) + 2)) *
                (2 * η + 8 * L / ((t : ℝ) + 2)) +
                2 * η * (2 / ((t : ℝ) + 2)) +
                2 * L * (2 / ((t : ℝ) + 2)) ^ 2 := by
              gcongr
            _ = _ := frank_wolfe_step_identity η L t
        convert hstep.trans halg using 1 <;>
          norm_num [Nat.cast_add, Nat.cast_one] <;> ring

/-! ## Entropy/log-sum-exp and dyadic band bookkeeping -/

theorem logsumexp_factorization (x y : ℝ) :
    Real.exp x + Real.exp y = Real.exp x * (1 + Real.exp (y - x)) := by
  calc
    Real.exp x + Real.exp y = Real.exp x + Real.exp x * Real.exp (y - x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ = _ := by ring

theorem logsumexp_two_lower (x y : ℝ) :
    max x y ≤ Real.log (Real.exp x + Real.exp y) := by
  have hs : 0 < Real.exp x + Real.exp y := by positivity
  apply (Real.le_log_iff_exp_le hs).2
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    linarith [Real.exp_pos x]
  · rw [max_eq_left h]
    linarith [Real.exp_pos y]

theorem logsumexp_two_upper (x y : ℝ) :
    Real.log (Real.exp x + Real.exp y) ≤ max x y + Real.log 2 := by
  have hs : 0 < Real.exp x + Real.exp y := by positivity
  apply (Real.exp_le_exp).mp
  rw [Real.exp_log hs, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hx : Real.exp x ≤ Real.exp (max x y) :=
    (Real.exp_le_exp).2 (le_max_left _ _)
  have hy : Real.exp y ≤ Real.exp (max x y) :=
    (Real.exp_le_exp).2 (le_max_right _ _)
  nlinarith

theorem weighted_geometric_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, r ^ i) ≤ 1 / (1 - r) := by
  have hrne : r ≠ 1 := ne_of_lt hr1
  rw [geom_sum_eq hrne]
  have hd : 0 < 1 - r := sub_pos.mpr hr1
  have hp : r ^ n ≤ 1 := pow_le_one₀ hr0 (le_of_lt hr1)
  have heq : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    rw [show r - 1 = -(1 - r) by ring]
    rw [div_neg]
    congr 1
    ring
  rw [heq]
  apply (div_le_div_iff_of_pos_right hd).2
  have hp0 : 0 ≤ r ^ n := pow_nonneg hr0 n
  nlinarith

/-! The two-point identity records why the finite ternary certificate
interpolates joint masses, rather than multiplying two separately
interpolated conditionals. -/
theorem barycentric_product_identity (w r₀ r₁ s₀ s₁ : ℝ) :
    (1 - w) * (r₀ * s₀) + w * (r₁ * s₁) =
      ((1 - w) * r₀ + w * r₁) * ((1 - w) * s₀ + w * s₁) +
        w * (1 - w) * (r₀ - r₁) * (s₀ - s₁) := by
  ring

/-! ## The finite ternary values -/

def ternaryCost3 : ℚ := 214 / 75

theorem ternaryCost3_exact : ternaryCost3 = (214 : ℚ) / 75 := by
  rfl

theorem ternaryCost3_gt_lower : (36 : ℚ) / 13 < ternaryCost3 := by
  norm_num [ternaryCost3]

theorem ternaryCost3_branch_lower {ι : Type*} (branchCost : ι → ℚ)
    (hbranch : ∀ i, ternaryCost3 ≤ branchCost i) :
    ∀ i, (214 : ℚ) / 75 ≤ branchCost i := by
  intro i
  exact (by simpa [ternaryCost3] using hbranch i)

/-! ## Exact finite-horizon constants from the finite appendix -/

def binaryB3 : ℚ := 17 / 18
def binaryB5 : ℚ := 18807172994 / 13985825923
def ternaryB3Lower : ℚ := 36 / 13
def ternaryB3Upper : ℚ := 214 / 75

theorem binaryB3_exact : binaryB3 = (17 : ℚ) / 18 := by
  rfl

theorem binaryB3_lt_one : binaryB3 < 1 := by
  norm_num [binaryB3]

theorem binaryB5_pos : 0 < binaryB5 := by
  norm_num [binaryB5]

theorem ternaryB3Lower_pos : 0 < ternaryB3Lower := by
  norm_num [ternaryB3Lower]

theorem ternaryB3Upper_pos : 0 < ternaryB3Upper := by
  norm_num [ternaryB3Upper]

theorem ternaryB3Lower_lt_upper : ternaryB3Lower < ternaryB3Upper := by
  norm_num [ternaryB3Lower, ternaryB3Upper]

theorem ternary_ratio_exact :
    ternaryB3Lower / ternaryB3Upper = (1350 : ℚ) / 1391 := by
  norm_num [ternaryB3Lower, ternaryB3Upper]

theorem ternaryB3Lower_exact : ternaryB3Lower = (36 : ℚ) / 13 := by
  rfl

theorem ternaryB3Upper_exact : ternaryB3Upper = (214 : ℚ) / 75 := by
  rfl

/-! ## A finite board and its exact write algebra -/

/-- A board with `n` labelled accounts.  Coordinates are ledger balances. -/
def Board (n : Nat) := Fin n → ℚ

/-- Deterministic replacement of the occupant at one account. -/
def write {n : Nat} (b : Board n) (j : Fin n) (v : ℚ) : Board n :=
  Function.update b j v

theorem write_at {n : Nat} (b : Board n) (j : Fin n) (v : ℚ) :
    write b j v j = v := by
  simp [write]

theorem write_away {n : Nat} (b : Board n) (j i : Fin n) (v : ℚ)
    (hij : i ≠ j) : write b j v i = b i := by
  simp [write, hij]

theorem write_same {n : Nat} (b : Board n) (j : Fin n) (u v : ℚ) :
    write (write b j u) j v = write b j v := by
  funext i
  by_cases h : i = j
  · subst h
    simp [write]
  · simp [write, h]

/-- A write leaves all accounts except its target unchanged. -/
theorem write_support {n : Nat} (b : Board n) (j : Fin n) (v : ℚ) (i : Fin n)
    (hij : i ≠ j) : (write b j v) i = b i := by
  exact write_away b j i v hij

/-! ## Simplex contraction used by the branch-selection argument -/

structure Simplex (n : Nat) where
  coord : Fin n → ℚ
  nonneg : ∀ i, 0 ≤ coord i
  total : ∑ i, coord i = 1

def contract (n : Nat) (δ : ℚ) (x : Simplex n) : Fin n → ℚ :=
  fun i => (1 - δ) * x.coord i + δ / n

theorem contract_nonneg {n : Nat} (hn : 0 < n) {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (x : Simplex n) : ∀ i, 0 ≤ contract n δ x i := by
  intro i
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  have hx := x.nonneg i
  dsimp [contract]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) hx)
    (div_nonneg hδ0 (le_of_lt hnq))

theorem contract_total {n : Nat} (hn : 0 < n) (δ : ℚ) (x : Simplex n) :
    ∑ i, contract n δ x i = 1 := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  classical
  calc
    ∑ i, contract n δ x i =
        (1 - δ) * (∑ i, x.coord i) + ∑ _i : Fin n, δ / (n : ℚ) := by
      simp only [contract, Finset.sum_add_distrib, Finset.mul_sum]
    _ = (1 - δ) * 1 + (n : ℚ) * (δ / (n : ℚ)) := by
      rw [x.total, Finset.sum_const, Finset.card_fin]
      simp [nsmul_eq_mul]
    _ = 1 := by field_simp

theorem contract_at_half {n : Nat} (x : Simplex n) :
    contract n (1 / 2) x = fun i => x.coord i / 2 + (1 / 2) / n := by
  funext i
  dsimp [contract]
  ring

/-! ## Branch selection on a finite set (the exact deterministic fact needed by
Frank--Wolfe style implementations). -/

theorem exists_near_max {ι : Type*} [DecidableEq ι] (s : Finset ι) (hne : s.Nonempty)
    (v : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ i ∈ s, ∀ j ∈ s, v j ≤ v i + ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (by simpa using hne)
  | @insert a s ha ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨i, hi, hmax⟩ := ih hs
        by_cases hle : v a ≤ v i
        · refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
          intro j hj
          simp only [Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · linarith
          · exact hmax j hj
        · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
          intro j hj
          simp only [Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · linarith
          · have := hmax j hj
            linarith
      · have hseq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hseq
        refine ⟨a, by simp, ?_⟩
        intro j hj
        simp only [Finset.mem_singleton.mp hj]
        linarith

end
end OneExponent.V2Core
