import OneExponent.Prelude
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A coarse certificate for strict sublinearity, independent of the numerical
upper certificate. This file establishes the scalar cost of a posterior change.
The logarithm is natural throughout. -/
noncomputable section
namespace OneExponent
open Real

def massLog (x : ℝ) := x * log x

theorem massLog_scale {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    massLog (t*x) = t * massLog x + t*x*log t := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, massLog]
  rcases ht.eq_or_lt with hf | hf
  · simp [← hf, massLog]
  rw [massLog, log_mul hf.ne' h.ne', massLog]
  ring

theorem massLog_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (1 + log y) - y ≤ massLog x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, massLog, hy.le]
  have hl := log_le_sub_one_of_pos (div_pos hy h)
  rw [log_div hy.ne' h.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl h.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at hm
  unfold massLog
  linarith

theorem massLog_convex {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u+v = 1) : massLog (u*x+v*y) ≤ u * massLog x + v * massLog y := by
  have hh := add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
  rcases hh.eq_or_lt with hz | hz
  · have h₁ : u = 0 ∨ x = 0 := mul_eq_zero.mp (by linarith [mul_nonneg hu hx, mul_nonneg hv hy])
    have h₂ : v = 0 ∨ y = 0 := mul_eq_zero.mp (by linarith [mul_nonneg hu hx, mul_nonneg hv hy])
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [massLog]
  have h := add_le_add (mul_le_mul_of_nonneg_left (massLog_tangent hx hz) hu)
    (mul_le_mul_of_nonneg_left (massLog_tangent hy hz) hv)
  apply le_trans _ h
  unfold massLog
  have he := congrArg (fun t => t * (u*x+v*y)) hs
  dsimp only at he
  linarith

theorem sqrt_cost {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    (2 + 2*log t)*x - 2*t*sqrt x ≤ massLog x := by
  have h := mul_le_mul_of_nonneg_left (massLog_tangent (sqrt_nonneg x) ht) (sqrt_nonneg x)
  unfold massLog at h ⊢
  rw [log_sqrt hx] at h
  have he := sq_sqrt hx
  nlinarith only [h, he, congrArg (fun z => z * log t) he, congrArg (fun z => z * log x) he]

theorem unit_kl_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h₁ : x ≤ 1) (h₂ : y ≤ 1) :
    (x-y)^2 / 4 ≤ massLog x - x * (1+log y) + y := by
  have h := sqrt_cost hx (sqrt_pos.mpr hy)
  rw [log_sqrt hy.le] at h
  have hsq : (x-y)^2 ≤ 4 * (sqrt x - sqrt y)^2 := by
    have he : x-y = (sqrt x - sqrt y)*(sqrt x + sqrt y) := by
      nlinarith [sq_sqrt hx, sq_sqrt hy.le]
    have hb : (sqrt x + sqrt y)^2 ≤ 4 := by
      have hr : sqrt x + sqrt y ≤ 2 := by
        linarith [sqrt_le_one.mpr h₁, sqrt_le_one.mpr h₂]
      nlinarith [sqrt_nonneg x, sqrt_nonneg y]
    rw [he, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  linarith [sq_sqrt hx, sq_sqrt hy.le]

/-- Contribution of one child to the unnormalized Shannon entropy. -/
def childEntropy (x T : ℝ) := x * log T - massLog x

theorem entropy_normalize {x T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) :
    childEntropy x T = -T * massLog (x/T) := by
  have he := massLog_scale (div_nonneg hx hT.le) hT.le
  rw [mul_div_cancel₀ _ hT.ne'] at he
  unfold childEntropy
  linarith

theorem weighted_gap {x y U V : ℝ} (hu : 0 < U) (hv : 0 < V)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : x ≤ U) (h₂ : y ≤ V) :
    (U*V/(U+V)) * (x/U-y/V)^2 / 4 ≤
      childEntropy (x+y) (U+V) - childEntropy x U - childEntropy y V := by
  have ht := add_pos hu hv
  rcases (add_nonneg hx hy).eq_or_lt with he | he
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx', hy', childEntropy, massLog]
  let m := (x+y)/(U+V)
  have hm : 0 < m := div_pos he ht
  have hm' : m ≤ 1 := (div_le_one ht).mpr (by linarith)
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (unit_kl_gap (div_nonneg hx hu.le) hm ((div_le_one hu).mpr h₁) hm') hu.le)
    (mul_le_mul_of_nonneg_left (unit_kl_gap (div_nonneg hy hv.le) hm ((div_le_one hv).mpr h₂) hm') hv.le)
  have hvary : U*((x/U-m)^2/4) + V*((y/V-m)^2/4) = U*V/(U+V)*(x/U-y/V)^2/4 := by
    unfold m
    field_simp
    ring
  rw [hvary] at h
  rw [entropy_normalize he.le ht, entropy_normalize hx hu, entropy_normalize hy hv]
  apply h.trans_eq
  change _ = -(U+V)*massLog m - -U*massLog (x/U) - -V*massLog (y/V)
  have hxy : U*(x/U) + V*(y/V) = (U+V)*m := by
    unfold m
    rw [mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hv.ne', mul_div_cancel₀ _ ht.ne']
  have hlog := congrArg (fun a => a * log m) hxy
  dsimp only at hlog
  unfold massLog
  linarith

theorem entropy_uniform_gap {x T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (h : x ≤ T) :
    x^2/T - 2*x/3 + T/9 ≤ 4 * (x*log 3 - childEntropy x T - x + T/3) := by
  have hg := unit_kl_gap (div_nonneg hx hT.le) (by norm_num : (0:ℝ)<1/3)
    ((div_le_one hT).mpr h) (by norm_num)
  rw [one_div, log_inv] at hg
  rw [entropy_normalize hx hT]
  have hh := mul_le_mul_of_nonneg_left hg hT.le
  rw [← one_div] at hh
  have he : T*(x/T-1/3)^2 = x^2/T - 2*x/3 + T/9 := by field_simp; ring
  rw [← mul_div_assoc, he, mul_add, mul_sub, ← mul_assoc T (x/T), mul_div_cancel₀ _ hT.ne'] at hh
  linarith
end OneExponent
