import OneExponent.Prelude

/-! Exact comparisons of the printed endpoints. Their certification is separate. -/
namespace OneExponent

def s_lo : ℚ := 208547 / 614400
def s_hi : ℚ := 5999 / 10000
def g_lo : ℚ := g_of_s s_lo
def g_hi : ℚ := g_of_s s_hi

theorem g_lo_exact : g_lo = 822947 / 1437347 := by
  norm_num [g_lo, g_of_s, s_lo]

theorem g_hi_exact : g_hi = 15999 / 25999 := by
  norm_num [g_hi, g_of_s, s_hi]

theorem four_sevenths_lt_g_lo : (4 : ℚ) / 7 < g_lo := by
  rw [g_lo_exact]
  norm_num

theorem g_hi_lt_eight_thirteenths : g_hi < (8 : ℚ) / 13 := by
  rw [g_hi_exact]
  norm_num

theorem eight_thirteenths_lt_five_eighths : (8 : ℚ) / 13 < 5 / 8 := by norm_num

theorem g_bracket {s : ℝ} (hlo : (s_lo : ℝ) < s) (hhi : s ≤ (s_hi : ℝ)) :
    (4 : ℝ) / 7 < (g_lo : ℝ) ∧ (g_lo : ℝ) < g_of_s_real s ∧
      g_of_s_real s ≤ (g_hi : ℝ) ∧ (g_hi : ℝ) < 8 / 13 := by
  have h₀ : 0 ≤ (s_lo : ℝ) := by norm_num [s_lo]
  refine ⟨by rw [g_lo_exact]; norm_num, ?_, ?_,
    by rw [g_hi_exact]; norm_num⟩
  · rw [g_lo, g_cast]
    exact g_real_strictMono h₀ (le_trans h₀ hlo.le) hlo
  · rw [g_hi, g_cast]
    exact g_real_strictMono.monotoneOn (h₀.trans hlo.le) ((h₀.trans hlo.le).trans hhi) hhi

theorem decimal_lower_glo : (5725458 : ℚ) / 10^7 < g_lo := by
  rw [g_lo_exact]
  norm_num

theorem decimal_upper_ghi : g_hi < (6153699 : ℚ) / 10^7 := by
  rw [g_hi_exact]
  norm_num

theorem decimal_lower_slo : (3394319 : ℚ) / 10^7 < s_lo := by
  norm_num [s_lo]

theorem exact_width : g_hi - g_lo = 1600315600 / 37369584653 := by
  rw [g_lo_exact, g_hi_exact]
  norm_num

theorem width_bound : g_hi - g_lo < (42825 : ℚ) / 10^6 := by
  rw [exact_width]
  norm_num

theorem upper_gap : (8 : ℚ) / 13 - g_hi = 5 / 337987 := by
  rw [g_hi_exact]
  norm_num

theorem width_reduction_chen : (5757 : ℚ) / 10000 < 1 - (g_hi - g_lo) / ((655738 : ℚ) / 10^6 - (5548 : ℚ) / 10^4) := by
  rw [exact_width]
  norm_num

theorem width_reduction_zou : (3583 : ℚ) / 10000 < 1 - (g_hi - g_lo) / ((3000 : ℚ) / 4703 - (5711468219 : ℚ) / 10^10) := by
  rw [exact_width]
  norm_num

theorem ours_below_zou_upper : g_hi < (3000 : ℚ) / 4703 := by
  rw [g_hi_exact]
  norm_num

theorem ours_above_zou_lower : (5711468219 : ℚ) / 10^10 < g_lo := by
  rw [g_lo_exact]
  norm_num
end OneExponent
