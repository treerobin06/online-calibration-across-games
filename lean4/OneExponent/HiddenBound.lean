import OneExponent.WordPressure

/-! An explicit positive violation from the three-letter experiment alone. -/
noncomputable section
namespace OneExponent
open Real

theorem hidden_all (s : ℝ) : Z s hidden = (1/4:ℝ) ^ (1+s/2) + 1 := by
  rw [hidden, Z_emit, hidden_product, Z_mix, leftLast, rightLast,
    single_letter, single_letter]
  ring

/-- The comparison point 11/9 separates the target from the pressure.
Sixth and twelfth powers eliminate both real roots. -/
theorem hidden_violation : Violation (1/6) := by
  have hu : (3:ℝ)^((1:ℝ)/6) < 11/9 := by
    apply lt_of_pow_lt_pow_left₀ 6 (by norm_num)
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hl : (2:ℝ)/9 < (1/4:ℝ) ^ (1+((1:ℝ)/6)/2) := by
    apply lt_of_pow_lt_pow_left₀ 12 (by positivity)
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/4),
      show (1+((1:ℝ)/6)/2)*(↑(12:ℕ):ℝ) = (↑(13:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  refine ⟨3, by decide, hidden, ?_⟩
  rw [Nat.cast_ofNat, hidden_all]
  linarith

theorem three_letter_growth : (7:ℝ)/13 < g_of_s_real sStar := by
  have he := (exponent_witness (by norm_num)).mpr hidden_violation
  exact (show (7:ℝ)/13 = g_of_s_real (1/6) by norm_num [g_of_s_real]).trans_lt he
end OneExponent
