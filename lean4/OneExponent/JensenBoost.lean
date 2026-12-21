import OneExponent.RationalBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field

/-! Appendix D. Tangents of the protection power and the free increase in
the exponent. The printed rational floor is the input to the boost. -/
noncomputable section
namespace OneExponent
open Real Finset

def protectionPower (s x : ℝ) := x ^ (1+s/2)

theorem protection_convex {s : ℝ} (hs : 0 ≤ s) :
    ConvexOn ℝ (Set.Ici 0) (protectionPower s) := convexOn_rpow (by linarith)

def protectionTangent (s y x : ℝ) := protectionPower s y + (1+s/2)*y^(s/2)*(x-y)

theorem tangent_lower {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 < y) :
    protectionTangent s y x ≤ protectionPower s x := by
  have h₀ := div_nonneg hx hy.le
  have h := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ x/y - 1)
    (by linarith : 1 ≤ 1+s/2)
  rw [add_sub_cancel, div_rpow hx hy.le, le_div_iff₀ (rpow_pos_of_pos hy _),
    rpow_one_add' hy.le (by linarith : 1+s/2 ≠ 0)] at h
  unfold protectionTangent protectionPower
  rw [rpow_one_add' hy.le (by linarith : 1+s/2 ≠ 0)]
  exact le_trans (le_of_eq (by field_simp; ring)) h

theorem quadratic_tangent {s x y : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ protectionPower s x - protectionTangent s y x ∧
    protectionPower s x - protectionTangent s y x ≤ (s/2)*y^(s/2)/y*(x-y)^2 := by
  refine ⟨sub_nonneg.mpr (tangent_lower hs hx hy), ?_⟩
  have h₀ := div_nonneg hx hy.le
  have h := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ x/y - 1)
    (by linarith : 0 ≤ s/2) (by linarith)
  rw [add_sub_cancel, div_rpow hx hy.le, div_le_iff₀ (rpow_pos_of_pos hy _)] at h
  unfold protectionTangent protectionPower
  rw [rpow_one_add' hx (by linarith : 1+s/2 ≠ 0), rpow_one_add' hy.le (by linarith : 1+s/2 ≠ 0),
    sub_le_iff_le_add]
  exact (mul_le_mul_of_nonneg_left h hx).trans_eq (by field_simp; ring)

/-- For a possibly unnormalized row, Jensen in integer-power form. -/
theorem weighted_jensen {ι : Type} (I : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hx : ∀ i ∈ I, 0 ≤ x i)
    (ha : 0 < ∑ i ∈ I, w i) {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ I, w i * x i)^(m+1) ≤ (∑ i ∈ I, w i) *
      (∑ i ∈ I, w i * (x i) ^ (1 + 1/(m:ℝ)))^m := by
  let A := ∑ i ∈ I, w i
  let p : ℝ := 1 + 1/(m:ℝ)
  let S := ∑ i ∈ I, w i * x i
  let U := ∑ i ∈ I, w i * (x i) ^ p
  have hA : 0 < A := ha
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hS : 0 ≤ S := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi)
  have hp : 1 ≤ p := le_add_of_nonneg_right (by positivity)
  have h := (convexOn_rpow hp).map_sum_le (t := I) (w := fun i => w i / A) (p := x)
    (fun i hi => div_nonneg (hw i hi) hA.le)
    (by rw [← sum_div]; exact div_self hA.ne') hx
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div] at h
  change (S/A) ^ p ≤ U/A at h
  have h' := pow_le_pow_left₀ (rpow_nonneg (div_nonneg hS hA.le) p) h m
  rw [← rpow_mul_natCast (div_nonneg hS hA.le), show p * m = ((m+1:ℕ):ℝ) by
    unfold p; push_cast; field_simp, rpow_natCast, div_pow, div_pow, pow_succ A,
    div_le_div_iff₀ (by positivity) (by positivity)] at h'
  apply le_of_mul_le_mul_right _ (pow_pos hA m)
  exact h'.trans_eq (by change U^m * (A^m * A) = A * U^m * A^m; ring)

theorem power_discount {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1+x)^m * (1-m*x) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) (sq_nonneg x)]

/-- L₀ is the downward rounded decimal bound from (M), i.e. 1.0006869. -/
def rowFloor : ℚ := 10006869 / 10000000

set_option maxHeartbeats 1200000 in
theorem weighted_jensen_boost :
    (3:ℚ)/2 < rowFloor^601 * (1 - 600 / 100000) := by norm_num [rowFloor]

theorem boosted_exponent : (347:ℚ)/1024 * (1+1/600) = s_lo := by norm_num [s_lo]

theorem row_boost {ι : Type} (I : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hx : ∀ i ∈ I, 0 ≤ x i)
    (ha : 0 < ∑ i ∈ I, w i) (hu : ∑ i ∈ I, w i ≤ 3/2)
    (hl : (rowFloor:ℝ) ≤ ∑ i ∈ I, w i * x i) :
    1 + 1/100000 < ∑ i ∈ I, w i * x i ^ (1 + (1:ℝ)/600) := by
  let A := ∑ i ∈ I, w i
  let U := ∑ i ∈ I, w i * x i ^ (1 + (1:ℝ)/600)
  have hj : (∑ i ∈ I, w i * x i)^601 ≤ A * U^600 := by
    simpa only [Nat.cast_ofNat] using weighted_jensen I w x hw hx ha (m := 600) (by decide)
  have hr : 0 ≤ (rowFloor:ℝ) := by norm_num [rowFloor]
  have hb : (3:ℝ)/2 < (rowFloor:ℝ)^601 * (1 - 600 / 100000) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr weighted_jensen_boost
    push_cast at h
    exact h
  have hd : (1 + (1:ℝ)/100000)^600 * (1 - 600 / 100000) ≤ 1 := by
    convert power_discount (by norm_num : (0:ℝ) ≤ 1/100000) 600 using 2
    norm_num
  have hp : 0 ≤ U := sum_nonneg fun i hi => mul_nonneg (hw i hi) (rpow_nonneg (hx i hi) _)
  apply lt_of_not_ge
  intro hf
  have hm := pow_le_pow_left₀ hp hf 600
  have hc := (pow_le_pow_left₀ hr hl 601).trans (hj.trans (mul_le_mul_of_nonneg_left hm ha.le))
  have he := mul_le_mul_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 1 - 600 / 100000)
  rw [mul_assoc] at he
  exact (not_le.mpr hb) (he.trans ((mul_le_of_le_one_right ha.le hd).trans hu))
end OneExponent
