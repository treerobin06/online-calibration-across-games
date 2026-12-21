import OneExponent.Prelude
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Complex.ExponentialBounds

/-! Appendix B. Estimates for one balanced mark, one run and one rounding step. -/
noncomputable section
namespace OneExponent
open Finset Real

theorem balanced_censoring {u v a : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) (ha : 1 ≤ a) :
    2 ≤ 2 * min u v / (u * v) ^ a := by
  have hp := mul_pos hu hv
  have h : u*v ≤ min u v := le_min (by nlinarith) (by nlinarith)
  have hle : u*v ≤ 1 := h.trans ((min_le_left _ _).trans (by linarith))
  have hr := rpow_le_rpow_of_exponent_ge hp hle ha
  rw [rpow_one] at hr
  rw [le_div_iff₀ (rpow_pos_of_pos hp a)]
  linarith

theorem fair_mark {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * (min u v / u) + v * (min u v / v) = 2 * min u v ∧
    u * (min u v / u) / (2 * min u v) = 1/2 := by
  have hp : 0 < min u v := lt_min hu hv
  rw [mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hv.ne']
  constructor
  · ring
  · field_simp; ring

def overflowDepth (m : ℕ) := 1 + ⌈logb 2 (4 * (m:ℝ)^2)⌉₊

theorem overflow_budget (m : ℕ) :
    2 * (m:ℝ)^2 * ((2:ℝ)^overflowDepth m)⁻¹ ≤ 1 := by
  rcases m.eq_zero_or_pos with hm | hm
  · simp [hm]
  have h : 4 * (m:ℝ)^2 ≤ (2:ℝ)^⌈logb 2 (4 * (m:ℝ)^2)⌉₊ := by
    rw [← rpow_natCast (2:ℝ) ⌈logb 2 (4 * (m:ℝ)^2)⌉₊, ← logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)]
    exact Nat.le_ceil _
  rw [← div_eq_mul_inv, div_le_one (by positivity), overflowDepth, pow_add, pow_one]
  nlinarith

theorem modulo_eight_separation {i j : ℤ} (hc : i % 8 = j % 8) (hne : i ≠ j) :
    15 ≤ 2 * |i-j| - 1 ∧ (3:ℤ) < 15 := by
  rcases le_total i j with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    omega

theorem hardy_exponent {u v s : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (hs : 0 ≤ s) :
    u * v ^ (1+s) ≤ (u*v) ^ ((2+s)/2) := by
  have h := mul_nonneg (hv.trans hu) hv
  have ht : 0 ≤ s/2 := by linarith
  have he : v ^ s = (v*v) ^ (s/2) := by
    rw [Real.mul_rpow hv hv, ← rpow_add_of_nonneg hv ht ht, add_halves]
  rw [show (2+s)/2 = 1+s/2 by ring, rpow_one_add' hv (by linarith : 1+s ≠ 0),
    rpow_one_add' h (by linarith : 1+s/2 ≠ 0), he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (mul_nonneg hv hv) (mul_le_mul_of_nonneg_right hu hv) ht) h

def hardy (f : ℕ → ℝ) (k : ℕ) : ℝ := (∑ i ∈ range k, f i) / k

theorem hardy_average_product {f g : ℕ → ℝ} (hf : Antitone f) (hg : Antitone g) (k : ℕ) :
    hardy f k * hardy g k ≤ hardy (fun i => f i * g i) k := by
  have h := ((hf.monovary hg).monovaryOn (range k)).sum_mul_sum_le_card_mul_sum
  rw [card_range] at h
  rcases k.eq_zero_or_pos with hk | hk
  · simp [hk, hardy]
  unfold hardy
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hp hp) hp]
  exact (mul_le_mul_of_nonneg_right h hp.le).trans_eq (by ring)

theorem hardy_dominates {f : ℕ → ℝ} (hf : Antitone f) (k : ℕ) : f k ≤ hardy f (k+1) := by
  rw [hardy, le_div_iff₀ (by positivity)]
  have h := sum_le_sum (s := range (k+1)) (f := fun _ => f k) (g := f)
    (fun _ hi => hf (Nat.le_of_lt_succ (mem_range.mp hi)))
  simpa [nsmul_eq_mul, mul_comm] using h

def debtFactor (w : ℝ) := exp (-4*w) * (1 + 2*w*(exp 1 - 1))

theorem exponential_debt {w : ℝ} (hw : 0 ≤ w) : debtFactor w ≤ 1 := by
  have he : exp 1 < 3 := by linarith [exp_one_lt_d9]
  have h : 1 + 2*w*(exp 1 - 1) ≤ exp (4*w) := by
    apply le_trans _ (add_one_le_exp _)
    nlinarith
  unfold debtFactor
  rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
  exact h

theorem reflected_debt {w p d : ℝ} (hw : 0 ≤ w) (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : p ≤ 2*w) :
    (1-p) * exp (max 0 (d-4*w)) + p * exp (max 0 (d+1-4*w)) ≤ exp d + 1 := by
  have href (x : ℝ) : exp (max 0 x) ≤ 1 + exp x := by
    rcases le_total 0 x with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, exp_zero]; linarith [exp_pos x]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (href _) (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left (href _) hp))
  have he : 0 ≤ exp 1 - 1 := by linarith [add_one_le_exp 1]
  have hd := mul_le_mul_of_nonneg_left (exponential_debt hw) (exp_pos d).le
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc he)
    (mul_pos (exp_pos d) (exp_pos (-4*w))).le
  rw [show d-4*w = d + -4*w by ring, show d+1-4*w = d + -4*w + 1 by ring, exp_add, exp_add, exp_add]
  unfold debtFactor at hd
  linarith

theorem pure_rounding_surcharge {h : ℝ} (hh : 0 < h) : (2/h)*h = 2 := div_mul_cancel₀ _ hh.ne'

theorem surcharge_sum (L : ℕ) (Γ : ℝ) (width : ℕ → ℝ) (hw : ∀ i, 0 < width i) :
    (∑ i ∈ range L, (2 / width i) * width i * Γ) = 2 * L * Γ := by
  simp only [pure_rounding_surcharge (hw _), sum_const, card_range, nsmul_eq_mul]
  ring

theorem dyadic_surcharge (L : ℕ) :
    (∑ i ∈ range L, (2 / ((2:ℝ)^i)⁻¹) * ((2:ℝ)^i)⁻¹ * (8*L)) = 16 * (L:ℝ)^2 := by
  rw [surcharge_sum L (8*L) (fun i => ((2:ℝ)^i)⁻¹) (by intro; positivity)]
  ring
end OneExponent
