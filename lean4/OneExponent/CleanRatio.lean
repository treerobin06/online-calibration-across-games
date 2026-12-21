import OneExponent.MainEquivalence
import OneExponent.V2Bounds

/-! The clean one-logarithm lower transfer and its consequences. -/
noncomputable section
namespace OneExponent

open Filter Topology Real Asymptotics

/-- A lower transfer with only the polynomial logarithmic loss. -/
def CleanLowerBound (s : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
    c * (T : ℝ) ^ g_of_s_real s / (L T) ^ 3 ≤ F T

theorem clean_lower_implies_lower {s : ℝ} (h : CleanLowerBound s) : LowerBound s := by
  obtain ⟨c, hc, hbound⟩ := h
  refine fun ε hε => ⟨c, hc, ?_⟩
  filter_upwards [hbound] with T hT
  have hL : 0 < L T := L_pos T
  have hEll : 1 ≤ (ell T) ^ (3 + ε) := by
    apply one_le_rpow (ell_one T)
    linarith
  have hA : 0 ≤ c * (T : ℝ) ^ g_of_s_real s := by positivity
  have hD1 : 0 < (L T) ^ 3 := by positivity
  have hD2 : 0 < (L T) ^ 3 * (ell T) ^ (3 + ε) := by positivity
  have hden : (L T) ^ 3 ≤ (L T) ^ 3 * (ell T) ^ (3 + ε) := by
    calc
      (L T) ^ 3 = (L T) ^ 3 * 1 := by ring
      _ ≤ (L T) ^ 3 * (ell T) ^ (3 + ε) :=
        mul_le_mul_of_nonneg_left hEll hD1.le
  have hsmall : c * (T : ℝ) ^ g_of_s_real s /
      ((L T) ^ 3 * (ell T) ^ (3 + ε)) ≤
      c * (T : ℝ) ^ g_of_s_real s / (L T) ^ 3 := by
    apply (div_le_div_iff₀ hD2 hD1).2
    exact (mul_le_mul_of_nonneg_left hden hA)
  exact hsmall.trans hT
  
/-- The clean lower transfer implies the conditional common-exponent theorem. -/
theorem clean_theorem_one (upper : UpperBound sStar) (lower : CleanLowerBound sStar) :
    CommonExponent (g_of_s_real sStar) :=
  theorem_one upper (clean_lower_implies_lower lower)

/-- Same-horizon finite bounds with the clean lower loss. -/
theorem clean_theorem_one_bounds (upper : UpperBound sStar) (lower : CleanLowerBound sStar) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
      c * (T : ℝ) ^ g_of_s_real sStar / (L T) ^ 3 ≤ F T ∧
      F T ≤ B T ∧ B T = O T ∧ O T ≤ V T ∧
      V T ≤ C * (T : ℝ) ^ g_of_s_real sStar * (L T) ^ (2-g_of_s_real sStar) := by
  obtain ⟨C, hC, hu⟩ := upper
  refine ⟨C, hC, ?_⟩
  obtain ⟨c, hc, hl⟩ := lower
  refine ⟨c, hc, ?_⟩
  filter_upwards [hl, hu] with T h₁ h₂
  obtain ⟨hb, heq, ho⟩ := four_game_sandwich T
  exact ⟨h₁, hb, heq, ho, h₂⟩

/-- Clean adaptation pays only the single logarithmic ratio. -/
theorem clean_adaptation_ratio {s : ℝ} (upper : UpperBound s) (lower : CleanLowerBound s) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop,
      V T / F T ≤ K * (L T) ^ (5-g_of_s_real s) := by
  obtain ⟨C, hC, hu⟩ := upper
  obtain ⟨c, hc, hl⟩ := lower
  refine ⟨C/c, div_pos hC hc, ?_⟩
  filter_upwards [hl, hu, eventually_ge_atTop 1] with T h₁ h₂ ht
  have hp := L_pos T
  have hf : 0 < F T := lt_of_lt_of_le (by norm_num) (fractional_half ht)
  rw [div_le_iff₀ hf]
  apply h₂.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [show 5-g_of_s_real s = (2-g_of_s_real s) + (↑(3:ℕ):ℝ) by norm_num; ring,
    rpow_add hp, rpow_natCast]
  apply le_of_eq
  field_simp
  ring

/-- The v2 champion upper certificate implies a five-eighths little-o bound. -/
theorem v2_adaptive_littleO_five_eighths
    (upper : UpperBound sStar) (cert : Pass (V2.s_hi_v2 : ℝ)) :
    V =o[atTop] (fun T : ℕ => (T : ℝ) ^ ((5 : ℝ) / 8)) := by
  have hh : sStar ≤ (V2.s_hi_v2 : ℝ) :=
    (pass_iff (by norm_num [V2.s_hi_v2])).mp cert
  have hg : g_of_s_real sStar ≤ g_of_s_real (V2.s_hi_v2 : ℝ) := by
    apply g_real_strictMono.monotoneOn star_pos.le
    · exact star_pos.le.trans hh
    · exact hh
  have hhi : g_of_s_real (V2.s_hi_v2 : ℝ) < (5 : ℝ) / 8 := by
    have heq : g_of_s_real (V2.s_hi_v2 : ℝ) = (V2.g_hi_v2 : ℝ) := by
      rw [← g_cast V2.s_hi_v2]
      rfl
    rw [heq, V2.g_hi_v2_exact]
    norm_num
  exact upper_littleO upper (hg.trans_lt hhi)

end OneExponent
