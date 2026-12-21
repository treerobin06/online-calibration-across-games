import OneExponent.Composition
import Mathlib.Analysis.MeanInequalities

/-! Appendix A. Normalize by positive upper bounds, then use Young's inequality
at each arrival, including zero-probability and terminal branches. -/
noncomputable section
namespace OneExponent
variable {s t a b A B' : ℝ} {n : ℕ}

theorem holder_term (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hA : 0 < A) (hB : 0 < B')
    (ht : 0 ≤ t) (he : 1+s/2 = (1/2)*a + (1+t/2)*b)
    {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1+s/2) / (A ^ a * B' ^ b) ≤ a * (x ^ ((1:ℝ)/2) / A) + b * (x ^ (1+t/2) / B') := by
  have hw := Real.geom_mean_le_arith_mean2_weighted ha hb
    (div_nonneg (Real.rpow_nonneg hx ((1:ℝ)/2)) hA.le)
    (div_nonneg (Real.rpow_nonneg hx (1+t/2)) hB.le) hab
  rw [Real.div_rpow (Real.rpow_nonneg hx _) hA.le, Real.div_rpow (Real.rpow_nonneg hx _) hB.le,
    ← Real.rpow_mul hx, ← Real.rpow_mul hx, div_mul_div_comm,
    ← Real.rpow_add_of_nonneg hx (mul_nonneg (by norm_num) ha) (mul_nonneg (by linarith) hb),
    ← he] at hw
  exact hw

theorem holder_tree (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hA : 0 < A) (hB : 0 < B')
    (ht : 0 ≤ t) (he : 1+s/2 = (1/2)*a + (1+t/2)*b) (w : Word n) :
    Z s w / (A ^ a * B' ^ b) ≤ a * (Z (-1) w / A) + b * (Z t w / B') := by
  induction w with
  | stop => simp [Z, score]
  | emit i w ih =>
    rw [Z_emit, Z_emit, Z_emit, show (1:ℝ) + -1/2 = 1/2 by norm_num, add_div]
    apply le_trans (add_le_add (holder_term ha hb hab hA hB ht he (product_bounds i w).1) ih)
    exact le_of_eq (by ring)
  | mix p u v ih jh =>
    rw [Z_mix, Z_mix, Z_mix]
    have hh := add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left jh p.property.1)
    exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))

theorem D_holder (hs : 0 ≤ s) (hst : s ≤ t) (hn : 1 ≤ n) :
    D s n ≤ (n : ℝ) ^ ((t-s)/(1+t)) * (D t n) ^ ((1+s)/(1+t)) := by
  have ht := hs.trans hst
  have hp : 0 < 1+t := by linarith
  have hA : (0:ℝ) < n := by exact_mod_cast hn
  have ht' : -1 ≤ t := by linarith
  have hB : 0 < D t n := lt_of_lt_of_le zero_lt_one (one_le_D ht' hn)
  let a := (t-s)/(1+t)
  let b := (1+s)/(1+t)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hst) hp.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hp.le
  have hab : a+b = 1 := by unfold a b; rw [← add_div, div_eq_one_iff_eq hp.ne']; ring
  have he : 1+s/2 = (1/2)*a + (1+t/2)*b := by unfold a b; field_simp; ring
  apply ciSup_le
  intro w
  apply (div_le_one (mul_pos (Real.rpow_pos_of_pos hA a) (Real.rpow_pos_of_pos hB b))).mp
  apply (holder_tree ha hb hab hA hB ht he w).trans
  have h₁ := (div_le_one hA).mpr (Z_bound le_rfl w)
  have h₂ := (div_le_one hB).mpr (Z_le_D ht' w)
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
end OneExponent
