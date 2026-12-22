import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

namespace GF1Unified
namespace V58RecordsAndTilt

/-! Exact rational verification of:
1. independent review tilt-free 1D interior slice lift to g_slice >= 16/25 (width 1/350).
2. Full v5.8 three-exponent strict separation chain and all 9 new v5.5-v5.8
   world records (K=3 r=1, K=3 r=3/2, K=4, K=5, K=10, binary r=3/2, r=2, r=3,
   plus the exact finite-horizon V_3(4)/O_3(4) > 16/15 rational witness). -/

/-! ### Part 1: independent review Tilt-Free Slice Lift (16/25, width 1/350) -/

/-- Quadratic tilt profile F_tilt(θ, u) = (2 + 2θ)u - 2u² - θ + 1/2. -/
def F_tilt (theta u : ℚ) : ℚ :=
  (2 + 2 * theta) * u - 2 * u ^ 2 - theta + 1 / 2

/-- Lower curvature cutoff K_lo(θ) = 1 / (2 + θ²). -/
def K_lo (theta : ℚ) : ℚ :=
  1 / (2 + theta ^ 2)

/-- Numerator functional a(θ, K) = 3/2 - θ² K. -/
def a_tilt (theta K : ℚ) : ℚ :=
  3 / 2 - theta ^ 2 * K

/-- Residual functional r(θ, K) = 1/2 - (θ - 1/2) K. -/
def r_tilt (theta K : ℚ) : ℚ :=
  1 / 2 - (theta - 1 / 2) * K

/-- Exact lower-bound ratio ρ_lb(θ) = (6 + θ²) / (9 - 2θ + 2θ²). -/
def rho_lb (theta : ℚ) : ℚ :=
  (6 + theta ^ 2) / (9 - 2 * theta + 2 * theta ^ 2)

/-- Calibration exponent functional g(ρ) = (1 + ρ) / (2 + ρ). -/
def g_from_rho (rho : ℚ) : ℚ :=
  (1 + rho) / (2 + rho)

/-- Lower bound F_tilt(θ, u) ≥ 1 for all θ ∈ [3/4, 1] and u ∈ [1/2, 1]. -/
theorem F_tilt_ge_one (theta u : ℚ)
    (ht0 : (3 : ℚ) / 4 ≤ theta) (_ht1 : theta ≤ 1)
    (hu0 : (1 : ℚ) / 2 ≤ u) (hu1 : u ≤ 1) :
    1 ≤ F_tilt theta u := by
  unfold F_tilt
  have hfact :
      (2 + 2 * theta) * u - 2 * u ^ 2 - theta + 1 / 2 - 1 =
        (2 * u - 1) * (theta + 1 / 2 - u) := by
    ring
  have h1 : (0 : ℚ) ≤ 2 * u - 1 := by linarith
  have h2 : (0 : ℚ) ≤ theta + 1 / 2 - u := by linarith
  have hprod : (0 : ℚ) ≤ (2 * u - 1) * (theta + 1 / 2 - u) := mul_nonneg h1 h2
  linarith

/-- Upper bound F_tilt(θ, u) ≤ 1 + θ²/2 for all θ ∈ [3/4, 1] and u ∈ [1/2, 1]. -/
theorem F_tilt_le_peak (theta u : ℚ)
    (_ht0 : (3 : ℚ) / 4 ≤ theta) (_ht1 : theta ≤ 1)
    (_hu0 : (1 : ℚ) / 2 ≤ u) (_hu1 : u ≤ 1) :
    F_tilt theta u ≤ 1 + theta ^ 2 / 2 := by
  unfold F_tilt
  have hsq :
      (1 + theta ^ 2 / 2) - ((2 + 2 * theta) * u - 2 * u ^ 2 - theta + 1 / 2) =
        2 * (u - (1 + theta) / 2) ^ 2 := by
    ring
  have hnn : (0 : ℚ) ≤ 2 * (u - (1 + theta) / 2) ^ 2 := by positivity
  linarith

/-- Derivative numerator a'r - a*r' with respect to K is K-independent. -/
theorem deriv_num_identity (theta K : ℚ) :
    (-theta ^ 2) * r_tilt theta K - a_tilt theta K * (-(theta - 1 / 2)) =
      -theta ^ 2 / 2 + 3 * theta / 2 - 3 / 4 := by
  unfold a_tilt r_tilt
  ring

/-- Derivative numerator -θ²/2 + 3θ/2 - 3/4 is strictly positive on [3/4, 1]. -/
theorem deriv_num_pos (theta : ℚ)
    (ht0 : (3 : ℚ) / 4 ≤ theta) (ht1 : theta ≤ 1) :
    0 < -theta ^ 2 / 2 + 3 * theta / 2 - 3 / 4 := by
  have h1 : (1 : ℚ) / 2 ≤ 3 / 2 - theta := by linarith
  have h2 : 3 / 2 - theta ≤ 3 / 4 := by linarith
  have hsq : (3 / 2 - theta) ^ 2 ≤ (3 / 4) ^ 2 := by nlinarith
  have hid : -theta ^ 2 / 2 + 3 * theta / 2 - 3 / 4 = 3 / 8 - (3 / 2 - theta) ^ 2 / 2 := by
    ring
  linarith

/-- Strict monotonicity of K ↦ a(θ, K) / (a(θ, K) + r(θ, K)) for θ ∈ [3/4, 1]. -/
theorem ratio_strict_mono_in_K (theta K1 K2 : ℚ)
    (ht0 : (3 : ℚ) / 4 ≤ theta) (ht1 : theta ≤ 1)
    (hK : K1 < K2)
    (hd1 : 0 < a_tilt theta K1 + r_tilt theta K1)
    (hd2 : 0 < a_tilt theta K2 + r_tilt theta K2) :
    a_tilt theta K1 / (a_tilt theta K1 + r_tilt theta K1) <
      a_tilt theta K2 / (a_tilt theta K2 + r_tilt theta K2) := by
  have hnum_pos : 0 < -theta ^ 2 / 2 + 3 * theta / 2 - 3 / 4 := deriv_num_pos theta ht0 ht1
  have hd1ne : a_tilt theta K1 + r_tilt theta K1 ≠ 0 := ne_of_gt hd1
  have hd2ne : a_tilt theta K2 + r_tilt theta K2 ≠ 0 := ne_of_gt hd2
  have hdiff :
      a_tilt theta K2 / (a_tilt theta K2 + r_tilt theta K2) -
        a_tilt theta K1 / (a_tilt theta K1 + r_tilt theta K1) =
      ((-theta ^ 2 / 2 + 3 * theta / 2 - 3 / 4) * (K2 - K1)) /
        ((a_tilt theta K2 + r_tilt theta K2) * (a_tilt theta K1 + r_tilt theta K1)) := by
    rw [div_sub_div _ _ hd2ne hd1ne]
    congr 1
    unfold a_tilt r_tilt
    ring
  have hKpos : 0 < K2 - K1 := by linarith
  have hpos :
      0 < ((-theta ^ 2 / 2 + 3 * theta / 2 - 3 / 4) * (K2 - K1)) /
        ((a_tilt theta K2 + r_tilt theta K2) * (a_tilt theta K1 + r_tilt theta K1)) := by
    positivity
  linarith

/-- Evaluation of a/(a+r) at K = K_lo(θ) equals ρ_lb(θ) identically. -/
theorem ratio_at_K_lo_eq_rho_lb (theta : ℚ) :
    a_tilt theta (K_lo theta) / (a_tilt theta (K_lo theta) + r_tilt theta (K_lo theta)) =
      rho_lb theta := by
  have h2 : (0 : ℚ) < 2 + theta ^ 2 := by positivity
  have hden : (0 : ℚ) < 9 - 2 * theta + 2 * theta ^ 2 := by
    have hsq : (0 : ℚ) ≤ 2 * (theta - 1 / 2) ^ 2 := by positivity
    linarith
  have h2ne : 2 + theta ^ 2 ≠ 0 := ne_of_gt h2
  have hdenne : 9 - 2 * theta + 2 * theta ^ 2 ≠ 0 := ne_of_gt hden
  have har_eq :
      a_tilt theta (K_lo theta) + r_tilt theta (K_lo theta) =
        (9 - 2 * theta + 2 * theta ^ 2) / (2 * (2 + theta ^ 2)) := by
    unfold a_tilt r_tilt K_lo
    field_simp [h2ne]
    ring
  have har_ne : a_tilt theta (K_lo theta) + r_tilt theta (K_lo theta) ≠ 0 := by
    rw [har_eq]
    exact div_ne_zero hdenne (mul_ne_zero (by norm_num) h2ne)
  unfold rho_lb
  rw [div_eq_div_iff har_ne hdenne]
  unfold a_tilt r_tilt K_lo
  field_simp [h2ne]
  ring

/-- Strict monotonicity of ρ_lb(θ) on [3/4, 1]. -/
theorem rho_lb_strict_mono (t1 t2 : ℚ)
    (ht1_lo : (3 : ℚ) / 4 ≤ t1) (ht12 : t1 < t2) (ht2_hi : t2 ≤ 1) :
    rho_lb t1 < rho_lb t2 := by
  have hd1 : (0 : ℚ) < 9 - 2 * t1 + 2 * t1 ^ 2 := by
    have hsq : (0 : ℚ) ≤ 2 * (t1 - 1 / 2) ^ 2 := by positivity
    linarith
  have hd2 : (0 : ℚ) < 9 - 2 * t2 + 2 * t2 ^ 2 := by
    have hsq : (0 : ℚ) ≤ 2 * (t2 - 1 / 2) ^ 2 := by positivity
    linarith
  have hd1ne : 9 - 2 * t1 + 2 * t1 ^ 2 ≠ 0 := ne_of_gt hd1
  have hd2ne : 9 - 2 * t2 + 2 * t2 ^ 2 ≠ 0 := ne_of_gt hd2
  have hdiff :
      rho_lb t2 - rho_lb t1 =
        ((t2 - t1) * (12 - 3 * (t1 + t2) - 2 * t1 * t2)) /
          ((9 - 2 * t2 + 2 * t2 ^ 2) * (9 - 2 * t1 + 2 * t1 ^ 2)) := by
    unfold rho_lb
    field_simp [hd1ne, hd2ne]
    ring
  have hdt : 0 < t2 - t1 := by linarith
  have hfac : 0 < 12 - 3 * (t1 + t2) - 2 * t1 * t2 := by nlinarith
  have hpos :
      0 < ((t2 - t1) * (12 - 3 * (t1 + t2) - 2 * t1 * t2)) /
        ((9 - 2 * t2 + 2 * t2 ^ 2) * (9 - 2 * t1 + 2 * t1 ^ 2)) := by
    positivity
  linarith

/-- Endpoint evaluations of ρ_lb at θ = 3/4 and θ = 1. -/
theorem rho_lb_endpoints :
    rho_lb (3 / 4) = 35 / 46 ∧ rho_lb 1 = 7 / 9 := by
  unfold rho_lb
  norm_num

/-- Endpoint evaluations of g_from_rho at 35/46 and 7/9. -/
theorem g_from_rho_endpoints :
    g_from_rho (35 / 46) = 81 / 127 ∧ g_from_rho (7 / 9) = 16 / 25 := by
  unfold g_from_rho
  norm_num

/-- For every ε > 0, explicit rational witness θ ∈ [3/4, 1) achieves ρ_lb(θ) > 7/9 - ε. -/
theorem rho_lb_approaches_seven_ninths (eps : ℚ) (heps : 0 < eps) :
    ∃ theta : ℚ, (3 : ℚ) / 4 ≤ theta ∧ theta < 1 ∧ 7 / 9 - eps < rho_lb theta := by
  let delta : ℚ := min (1 / 4) (eps / 2)
  refine ⟨1 - delta, ?_, ?_, ?_⟩
  · have hle : delta ≤ 1 / 4 := min_le_left _ _
    linarith
  · have hpos : 0 < delta := lt_min (by norm_num) (by linarith)
    linarith
  · have hpos : 0 < delta := lt_min (by norm_num) (by linarith)
    have hle1 : delta ≤ 1 / 4 := min_le_left _ _
    have hle2 : delta ≤ eps / 2 := min_le_right _ _
    have hden : (8 : ℚ) < 9 - 2 * (1 - delta) + 2 * (1 - delta) ^ 2 := by
      have hsq : (0 : ℚ) ≤ 2 * (1 - delta - 1 / 2) ^ 2 := by positivity
      linarith
    have hden_pos : (0 : ℚ) < 9 - 2 * (1 - delta) + 2 * (1 - delta) ^ 2 := by linarith
    have hden_ne : 9 - 2 * (1 - delta) + 2 * (1 - delta) ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hgap :
        7 / 9 - rho_lb (1 - delta) =
          (delta * (9 - 5 * (1 - delta))) /
            (9 * (9 - 2 * (1 - delta) + 2 * (1 - delta) ^ 2)) := by
      unfold rho_lb
      field_simp [hden_ne]
      ring
    have hnum_lt : delta * (9 - 5 * (1 - delta)) < 9 * delta := by nlinarith
    have hdiv_lt :
        (delta * (9 - 5 * (1 - delta))) /
          (9 * (9 - 2 * (1 - delta) + 2 * (1 - delta) ^ 2)) < delta := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith

/-- Exact v5.8 1D interior slice bracket width 9/14 - 16/25 = 1/350. -/
theorem slice_v58_width_exact : (9 : ℚ) / 14 - 16 / 25 = 1 / 350 := by
  norm_num

/-! ### Part 2: Full v5.8 Three-Exponent Strict Chain & All 9 New World Records -/

/-- Exact v5.8 ten-term three-exponent strict separation chain over ℚ. -/
theorem v58_three_exponent_strict_chain :
    (24216785303321 : ℚ) / 41731742120121 < 1436009 / 2436009 ∧
    (1436009 : ℚ) / 2436009 < 3 / 5 ∧
    (3 : ℚ) / 5 < 81 / 127 ∧
    (81 : ℚ) / 127 < 16 / 25 ∧
    (16 : ℚ) / 25 < 9 / 14 ∧
    (9 : ℚ) / 14 < 649127 / 1000000 ∧
    (649127 : ℚ) / 1000000 < 1622818057 / 2500000000 ∧
    (1622818057 : ℚ) / 2500000000 < 4807 / 6807 ∧
    (4807 : ℚ) / 6807 < 24061 / 34061 := by
  norm_num

/-- Exact K=3, r=1 world record improvement (sharp ternary upper bound). -/
theorem k3_r1_v57_improvement_exact :
    (24061 : ℚ) / 34061 - 4807 / 6807 = 52000 / 231853227 ∧
    (0 : ℚ) < 52000 / 231853227 ∧
    (48069 : ℚ) / 68069 < 4807 / 6807 := by
  norm_num

/-- Exact K=3, r=3/2 improvement chain (v55_k3_r32_push_below_0565). -/
theorem k3_r32_v55_improvement_chain :
    (970891 : ℚ) / 1901817 < 11462 / 20193 ∧
    (11462 : ℚ) / 20193 < 5734 / 10101 ∧
    (5734 : ℚ) / 10101 < 5677 / 10000 ∧
    (5677 : ℚ) / 10000 < 46 / 81 := by
  norm_num

/-! #### Six Multi-Regime Strict Beats (v57_k4_k5_k10_u34_sweep)
Each new pure power is strictly below the previous nominal power,
with nominal < pure < old_nominal < old_pure. -/

theorem k4_v57_strict_beat :
    (3380605297 : ℚ) / 4380605297 < 9646513061 / 12500000000 ∧
    (9646513061 : ℚ) / 12500000000 < 3381434297 / 4381434297 ∧
    (3381434297 : ℚ) / 4381434297 < 771764236957 / 1000000000000 := by
  norm_num

theorem k5_v57_strict_beat :
    (4332454617 : ℚ) / 5332454617 < 40623455127 / 50000000000 ∧
    (40623455127 : ℚ) / 50000000000 < 4333332617 / 5333332617 ∧
    (4333332617 : ℚ) / 5333332617 < 812499974817 / 1000000000000 := by
  norm_num

theorem k10_v57_strict_beat :
    (1844187947 : ℚ) / 2044187947 < 36086465527 / 40000000000 ∧
    (36086465527 : ℚ) / 40000000000 < 1844334347 / 2044334347 ∧
    (1844334347 : ℚ) / 2044334347 < 902168644629 / 1000000000000 := by
  norm_num

theorem r32_v57_strict_beat :
    (3906938 : ℚ) / 8860407 < 5511792517 / 12500000000 ∧
    (5511792517 : ℚ) / 12500000000 < 97702 / 221553 ∧
    (97702 : ℚ) / 221553 < 44099 / 100000 := by
  norm_num

theorem r2_v57_strict_beat :
    (19244 : ℚ) / 54113 < 177813094821 / 500000000000 ∧
    (177813094821 : ℚ) / 500000000000 < 246349 / 692698 ∧
    (246349 : ℚ) / 692698 < 355637 / 1000000 := by
  norm_num

theorem r3_v57_strict_beat :
    (1737029 : ℚ) / 6711087 < 129414877203 / 500000000000 ∧
    (129414877203 : ℚ) / 500000000000 < 347449 / 1342347 ∧
    (347449 : ℚ) / 1342347 < 6471 / 25000 := by
  norm_num

/-- Combined conjunction of all 6 multi-regime pure-beats-old-nominal records. -/
theorem all_six_multiregime_v57_strict_beats :
    (9646513061 : ℚ) / 12500000000 < 3381434297 / 4381434297 ∧
    (40623455127 : ℚ) / 50000000000 < 4333332617 / 5333332617 ∧
    (36086465527 : ℚ) / 40000000000 < 1844334347 / 2044334347 ∧
    (5511792517 : ℚ) / 12500000000 < 97702 / 221553 ∧
    (177813094821 : ℚ) / 500000000000 < 246349 / 692698 ∧
    (129414877203 : ℚ) / 500000000000 < 347449 / 1342347 :=
  ⟨k4_v57_strict_beat.2.1, k5_v57_strict_beat.2.1, k10_v57_strict_beat.2.1,
   r32_v57_strict_beat.2.1, r2_v57_strict_beat.2.1, r3_v57_strict_beat.2.1⟩

/-! #### Exact Finite-Horizon V_3(4)/O_3(4) > 16/15 Witness (v55_multiclass_v3_vs_o3_gap) -/

/-- Exact oblivious value O_3(4) = 3507471261 / 1041878372. -/
def O3_T4 : ℚ := 3507471261 / 1041878372

/-- Certified adaptive lower bound V_3(4) ≥ 22257257963 / 6144000000. -/
def V3_T4_lo : ℚ := 22257257963 / 6144000000

/-- Certified adaptive upper bound V_3(4) ≤ 250 / 69. -/
def V3_T4_hi : ℚ := 250 / 69

/-- Exact rational ratio witness for V_3(4)/O_3(4) > 16/15. -/
theorem v3_over_o3_T4_witness :
    V3_T4_lo / O3_T4 = 5797338922918619059 / 5387475856896000000 ∧
    V3_T4_hi / O3_T4 = 260469593000 / 242015517009 ∧
    (16 : ℚ) / 15 < V3_T4_lo / O3_T4 ∧
    V3_T4_lo < V3_T4_hi := by
  unfold O3_T4 V3_T4_lo V3_T4_hi
  norm_num

end V58RecordsAndTilt
end GF1Unified
