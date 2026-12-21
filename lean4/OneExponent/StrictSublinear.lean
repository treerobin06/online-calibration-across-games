import OneExponent.Posterior
import OneExponent.PressureLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-! A non-numerical strict upper bound. The constants in this argument
are deliberately coarse. The much smaller certified endpoint is separate. -/
noncomputable section
namespace OneExponent
open Filter Topology Real
variable {n k : ℕ}

theorem reward_lower (k : ℕ) {t : ℝ} (ht : 0 < t) (w : Word n) :
    ((k:ℝ)/24 + 8192 * (2+2*log t))*Z 0 w - 16384*t*score sqrt w ≤ score (reward k) w := by
  induction w with
  | stop => simp [Z, score]
  | emit i w ih =>
    rw [Z_emit, score, score]
    simp only [zero_div, add_zero, Real.rpow_one, reward]
    linarith only [ih, sqrt_cost (product_bounds i w).1 ht]
  | mix p u v ih jh =>
    rw [Z_mix, score, score]
    linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2),
      mul_le_mul_of_nonneg_left jh p.property.1]

/-- 16388 is the sum of twice the posterior coefficient and the
terminal entropy deficit coefficient (8192 times 2 plus 4). -/
theorem log_word_ceiling (w : Word (3^k)) (hp : 0 < Z 0 w) :
    16388 * log (Z 0 w) ≤ (16388 * log 3 - 1/24) * k + 6 := by
  have hn : (0:ℝ) < (↑((3:ℕ)^k) : ℝ) := by positivity
  have h₀ := reward_lower k (div_pos hp hn) w
  have h₁ := tree_budget (le_refl (3^k)) hp w
  have h₂ := mul_le_mul_of_nonneg_left (cauchy_arrival w)
    (show 0 ≤ 16384 * (Z 0 w / (↑((3:ℕ)^k) : ℝ)) by positivity)
  rw [mul_assoc _ _ (↑((3:ℕ)^k) : ℝ), div_mul_cancel₀ _ hn.ne'] at h₂
  rw [log_div hp.ne' hn.ne', Nat.cast_pow, Nat.cast_ofNat, log_pow] at h₀
  rw [Nat.cast_pow, Nat.cast_ofNat] at h₂
  unfold terminalLine at h₁
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₀,h₁,h₂]

theorem log_D_ceiling (k : ℕ) :
    16388 * log (D 0 (3^k)) ≤ (16388 * log 3 - 1/24) * k + 6 := by
  have hd := D_pos (le_refl (0:ℝ)) (show 1 ≤ (3:ℕ)^k from Nat.pow_pos (by decide))
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ)<16388), log_le_iff_le_exp hd]
  apply ciSup_le
  intro w
  rcases (Z_nonneg 0 w).eq_or_lt with h | h
  · rw [← h]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp h, le_div_iff₀ (by norm_num : (0:ℝ)<16388), mul_comm]
  exact log_word_ceiling w h

theorem d_zero_strict : d 0 < 1 := by
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  have hr : Tendsto (fun k : ℕ => rate 0 (3^k)) atTop (𝓝 (d 0)) :=
    (rate_limit le_rfl).comp (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3))
  have he : Tendsto (fun k : ℕ => (6:ℝ) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : 16388 * log 3 * d 0 ≤ (16388 * log 3 - 1/24) + 0 := by
    apply le_of_tendsto_of_tendsto (hr.const_mul (16388*log 3))
      ((tendsto_const_nhds (x := 16388 * log 3 - 1/24)).add he)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    simp only [rate, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    have h := log_D_ceiling k
    rw [← mul_div_assoc, mul_right_comm (16388:ℝ) (log 3), mul_div_mul_right _ _ h₃.ne',
      div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    exact h
  exact lt_of_mul_lt_mul_left (by linarith : 16388*log 3*d 0 < 16388*log 3*1) (by positivity)
end OneExponent
