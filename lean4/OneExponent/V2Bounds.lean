import OneExponent.Prelude
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact rational bridges and elementary parameter identities for the v2 constants. -/
namespace OneExponent.V2

noncomputable section

open OneExponent

/-- Lower and upper v2 parameters from `SPECS/macros_v2.tex`. -/
def s_lo_v2 : ℚ := 11607463 / 33554432
def s_hi_v2 : ℚ := 210782 / 394609
def g_lo_v2 : ℚ := g_of_s s_lo_v2
def g_hi_v2 : ℚ := g_of_s s_hi_v2

theorem g_lo_v2_exact : g_lo_v2 = 45161895 / 78716327 := by
  norm_num [g_lo_v2, g_of_s, s_lo_v2]

theorem g_hi_v2_exact : g_hi_v2 = 605391 / 1000000 := by
  norm_num [g_hi_v2, g_of_s, s_hi_v2]

theorem four_sevenths_lt_g_lo_v2 : (4 : ℚ) / 7 < g_lo_v2 := by
  rw [g_lo_v2_exact]
  norm_num

theorem g_hi_v2_lt_eight_thirteenths : g_hi_v2 < (8 : ℚ) / 13 := by
  rw [g_hi_v2_exact]
  norm_num

theorem g_hi_v2_lt_five_eighths : g_hi_v2 < (5 : ℚ) / 8 := by
  rw [g_hi_v2_exact]
  norm_num

theorem g_v2_bracket {s : ℝ} (hlo : (s_lo_v2 : ℝ) < s) (hhi : s ≤ (s_hi_v2 : ℝ)) :
    (4 : ℝ) / 7 < g_lo_v2 ∧ (g_lo_v2 : ℝ) < g_of_s_real s ∧
      g_of_s_real s ≤ g_hi_v2 ∧ (g_hi_v2 : ℝ) < 8 / 13 := by
  have hzero : 0 ≤ (s_lo_v2 : ℝ) := by norm_num [s_lo_v2]
  refine ⟨by rw [g_lo_v2_exact]; norm_num,
    ?_, ?_, by rw [g_hi_v2_exact]; norm_num⟩
  · rw [g_lo_v2, g_cast]
    exact g_real_strictMono hzero (le_trans hzero hlo.le) hlo
  · rw [g_hi_v2, g_cast]
    exact g_real_strictMono.monotoneOn (hzero.trans hlo.le) ((hzero.trans hlo.le).trans hhi) hhi

theorem g_lo_v2_decimal_lower : (5737297 : ℚ) / 10^7 < g_lo_v2 := by
  rw [g_lo_v2_exact]
  norm_num

theorem g_lo_v2_decimal_upper : g_lo_v2 < (5737298 : ℚ) / 10^7 := by
  rw [g_lo_v2_exact]
  norm_num

theorem g_hi_v2_minus_g_lo_v2_lt : g_hi_v2 - g_lo_v2 < (31662 : ℚ) / 10^6 := by
  rw [g_hi_v2_exact, g_lo_v2_exact]
  norm_num

theorem width_reduction_zou_v2 : (5256 : ℚ) / 10000 <
    1 - (g_hi_v2 - g_lo_v2) / ((3000 : ℚ) / 4703 - (5711468219 : ℚ) / 10^10) := by
  rw [g_hi_v2_exact, g_lo_v2_exact]
  norm_num

theorem width_reduction_chen_v2 : (6863 : ℚ) / 10000 <
    1 - (g_hi_v2 - g_lo_v2) / ((655738 : ℚ) / 10^6 - (5548 : ℚ) / 10^4) := by
  rw [g_hi_v2_exact, g_lo_v2_exact]
  norm_num

/-- The unretuned insertion exponent and its sharper certified lower guard. -/
def rho_0_v2 : ℚ := 2 * g_hi_v2 - 1
def rho_sharp : ℚ := 26347679 / 125000000
def g_retuned : ℚ := 50449250 / 83333357

theorem rho_0_v2_exact : rho_0_v2 = 105391 / 500000 := by
  rw [rho_0_v2, g_hi_v2_exact]
  norm_num

theorem rho_sharp_lt_rho_0 : rho_sharp < rho_0_v2 := by
  rw [rho_0_v2_exact]
  norm_num [rho_sharp]

theorem g_retuned_lt_g_hi : g_retuned < g_hi_v2 := by
  rw [g_hi_v2_exact]
  norm_num [g_retuned]

theorem g_retuned_formula : g_retuned =
    g_hi_v2 / (1 + ((2 * g_hi_v2 - 1) - rho_sharp) / 2) := by
  rw [g_hi_v2_exact]
  norm_num [g_retuned, rho_sharp]

theorem g_retuned_beats_zou_poly : g_retuned < (500 : ℚ) / 779 := by
  norm_num [g_retuned]

/-- Outer-`ell_r` exponent in the rational model. -/
def f_outer (g ρ₀ r : ℚ) : ℚ :=
  g / (1 + (r - 1) * g + (r - 1) * ρ₀ / (r + 1))

theorem f_outer_eq_s_form (s r : ℚ) (hs : 0 ≤ s) (hr : 1 ≤ r) :
    f_outer (g_of_s s) (2 * g_of_s s - 1) r =
      (1 + s) * (r + 1) /
        ((2 + s) * (r + 1) + (r - 1) * ((1 + s) * (r + 1) + s)) := by
  let d₂ : ℚ := (2 + s) * (r + 1) + (r - 1) * ((1 + s) * (r + 1) + s)
  have hs2 : (2 + s : ℚ) ≠ 0 := by linarith
  have hr1 : (r + 1 : ℚ) ≠ 0 := by linarith
  have h2s : 0 < (2 + s : ℚ) := by linarith
  have hd₂ : 0 < d₂ := by
    have hA : 0 < (2 + s) * (r + 1) := mul_pos h2s (by linarith)
    have hB : 0 ≤ (r - 1) * ((1 + s) * (r + 1) + s) := by
      exact mul_nonneg (by linarith) (by positivity)
    dsimp [d₂]
    linarith
  have hden :
      1 + (r - 1) * g_of_s s + (r - 1) * (2 * g_of_s s - 1) / (r + 1) =
        d₂ / ((2 + s) * (r + 1)) := by
    dsimp [d₂, g_of_s]
    field_simp [hs2, hr1]
    ring
  unfold f_outer
  rw [hden]
  dsimp [d₂]
  field_simp [hs2, hr1, ne_of_gt hd₂]
  unfold g_of_s
  field_simp [hs2]
  ring

theorem f_outer_one : f_outer g_hi_v2 rho_0_v2 1 = g_hi_v2 := by
  unfold f_outer
  norm_num

theorem f_outer_two_exact : f_outer g_hi_v2 rho_0_v2 2 = (1816173 : ℚ) / 5026955 := by
  rw [g_hi_v2_exact, rho_0_v2_exact]
  norm_num [f_outer]

theorem f_outer_two_retuned :
    g_hi_v2 / (1 + g_hi_v2 + (2 * (2 * g_hi_v2 - 1) - rho_sharp) / 3) =
      (75673875 : ℚ) / 209456482 := by
  rw [g_hi_v2_exact]
  norm_num [rho_sharp]

/-- The lower exponent from the outer-transfer appendix, `e_r(x)`. -/
def e_outer_lower (r x : ℚ) : ℚ := (r + x) / (r * (r + 1 + x))

theorem e_outer_lower_gt_iff {r x : ℚ} (hr : 0 < r) (hx : -1 < x) :
    1 / (r + 1) < e_outer_lower r x ↔ 0 < x := by
  have hden : 0 < r + 1 := by linarith
  have hdenr : 0 < r := hr
  have hdenx : 0 < r + 1 + x := by linarith
  unfold e_outer_lower
  rw [div_lt_div_iff₀ hden (mul_pos hdenr hdenx)]
  constructor <;> intro h <;> nlinarith

theorem e_outer_lower_133 : (1 : ℚ) / 3 < 237923 / 701128 := by norm_num
theorem e_outer_lower_144 : (1 : ℚ) / 4 < 163924 / 652215 := by norm_num
theorem e_outer_lower_144b : (1 : ℚ) / 4 < 153977 / 611931 := by norm_num

/-- Multiclass interpolation offset and its induced upper exponent. -/
def b_offset : ℚ := 1 / (2 - g_hi_v2 - rho_sharp)
def u_K (K : ℚ) : ℚ := 1 - 1 / (K + b_offset)

theorem b_offset_exact : b_offset = 62500000 / 73989223 := by
  rw [b_offset, g_hi_v2_exact]
  norm_num [rho_sharp]

theorem b_offset_lt_one : b_offset < 1 := by
  rw [b_offset_exact]
  norm_num

theorem u_K_lt_classical (K : ℚ) (hK : 2 ≤ K) :
    u_K K < 1 - 1 / (K + 1) := by
  rw [u_K, sub_lt_sub_iff_left]
  have hb : 0 < b_offset := by
    rw [b_offset_exact]
    norm_num
  have hKp : 0 < K + b_offset := by linarith
  have hK1 : 0 < K + 1 := by linarith
  rw [one_div, one_div, inv_lt_inv₀ hK1 hKp]
  linarith [b_offset_lt_one]

theorem u_3_exact : u_K 3 = (210478446 : ℚ) / 284467669 := by
  rw [u_K, b_offset_exact]
  norm_num

theorem u_3_lt_074 : u_K 3 < (37 : ℚ) / 50 := by
  rw [u_3_exact]
  norm_num

/-- Exact ternary separation gaps. -/
theorem binary_ternary_clean_gap : (5 : ℚ) / 8 - g_hi_v2 = 19609 / 1000000 := by
  rw [g_hi_v2_exact]
  norm_num

theorem elem_refinement_gt_five_eighths : (5 : ℚ) / 8 < (429 : ℚ) / 686 := by norm_num

theorem sharpened_gt_zou_upper : (3000 : ℚ) / 4703 < (112349125321 : ℚ) / 175633644525 := by norm_num

theorem exact_finite_ternary_ratio :
    ((36 : ℚ) / 13) / (214 / 75) = 1350 / 1391 ∧ (36 : ℚ) / 13 < 214 / 75 := by
  constructor <;> norm_num

theorem wall_M1_gt_three_fifths : (3 : ℚ) / 5 < 6001823 / 10000000 := by norm_num

theorem wall_M32_gt_N14_2 : (11812933 : ℚ) / 20000000 < 1483701157 / 2500000000 := by norm_num

end
end OneExponent.V2
