import OneExponent.FourGames
import OneExponent.LogScale
import OneExponent.CoreInequalities

/-! Appendix A, Theorem 1. The two quantitative transfers are explicit hypotheses.
All four limits refer to the game values defined by their strategies. -/
noncomputable section
namespace OneExponent
open Filter Topology Real Asymptotics

def UpperBound (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
    V T ≤ C * (T:ℝ) ^ g_of_s_real s * (L T) ^ (2-g_of_s_real s)

def LowerBound (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
    c * (T:ℝ) ^ g_of_s_real s / ((L T)^3 * (ell T)^(3+ε)) ≤ F T

def ApproximateViolations (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧ s-ε < t ∧ t < s ∧ Violation t

def CommonExponent (g : ℝ) : Prop :=
  Tendsto (logRate F) atTop (𝓝 g) ∧ Tendsto (logRate B) atTop (𝓝 g) ∧
  Tendsto (logRate O) atTop (𝓝 g) ∧ Tendsto (logRate V) atTop (𝓝 g)

theorem upper_scale {s : ℝ} (hu : UpperBound s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, V T ≤ scale C (g_of_s_real s) (2-g_of_s_real s) 0 T := by
  obtain ⟨C, hc, h⟩ := hu
  exact ⟨C, hc, by simpa [scale] using h⟩

theorem lower_scale {s ε : ℝ} (hl : LowerBound s) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop,
      scale c (g_of_s_real s) (-3) (-(3+ε)) T ≤ F T := by
  obtain ⟨c, hc, h⟩ := hl ε he
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with T hT
  rw [scale, Real.rpow_neg (L_pos T).le, Real.rpow_neg (ell_pos T).le,
    ← mul_inv, ← div_eq_mul_inv, show (3:ℝ) = ((3:ℕ):ℝ) by simp, Real.rpow_natCast]
  exact hT

theorem game_limit {s : ℝ} (hu : UpperBound s) (hl : LowerBound s)
    (X : ℕ → ℝ) (h₁ : ∀ T, F T ≤ X T) (h₂ : ∀ T, X T ≤ V T) :
    Tendsto (logRate X) atTop (𝓝 (g_of_s_real s)) := by
  obtain ⟨C, hC, hc⟩ := upper_scale hu
  obtain ⟨c, hc₀, h⟩ := lower_scale hl (show (0:ℝ) < 1 by norm_num)
  apply rate_by_squeeze (log_scale_limit hc₀ _ (-3) (-(3+1)))
    (log_scale_limit hC _ (2-g_of_s_real s) 0)
  filter_upwards [h, hc, eventually_ge_atTop 1] with T hT ht hpos
  exact ⟨scale_pos hc₀ _ _ _ hpos, hT.trans (h₁ T), (h₂ T).trans ht⟩

theorem theorem_one (upper : UpperBound sStar) (lower : LowerBound sStar) :
    CommonExponent (g_of_s_real sStar) := by
  have hb : ∀ T, B T ≤ V T := fun T =>
    (four_game_sandwich T).2.1.trans_le (four_game_sandwich T).2.2
  have hf : ∀ T, F T ≤ V T := fun T => (fractional_le_oblivious T).trans (oblivious_le_adaptive T)
  exact ⟨game_limit upper lower F (fun _ => le_rfl) hf,
    game_limit upper lower B fractional_le_bayes hb,
    game_limit upper lower O fractional_le_oblivious oblivious_le_adaptive,
    game_limit upper lower V hf (fun _ => le_rfl)⟩

theorem from_transfers
    (upper : ∀ s ∈ Set.Icc (0:ℝ) 1, Pass s → UpperBound s)
    (lower : ∀ s ∈ Set.Ioc (0:ℝ) 1, Pass s → ApproximateViolations s → LowerBound s) :
    CommonExponent (g_of_s_real sStar) :=
  theorem_one (upper _ star_mem star_pass)
    (lower _ ⟨star_pos, star_mem.2⟩ star_pass (fun _ he => near_violations he))

/-- The finite inequalities in Theorem 1, with the same constants for every
sufficiently large integer horizon and the same upper constant for every ε. -/
theorem theorem_one_bounds (upper : UpperBound sStar) (lower : LowerBound sStar) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop,
      c * (T:ℝ) ^ g_of_s_real sStar / ((L T)^3 * (ell T)^(3+ε)) ≤ F T ∧
      F T ≤ B T ∧ B T = O T ∧ O T ≤ V T ∧
      V T ≤ C * (T:ℝ) ^ g_of_s_real sStar * (L T) ^ (2-g_of_s_real sStar) := by
  obtain ⟨C, hC, hu⟩ := upper
  refine ⟨C, hC, ?_⟩
  intro ε he
  obtain ⟨c, hc, hl⟩ := lower ε he
  refine ⟨c, hc, ?_⟩
  filter_upwards [hl, hu] with T h₁ h₂
  obtain ⟨hb, heq, ho⟩ := four_game_sandwich T
  exact ⟨h₁, hb, heq, ho, h₂⟩

theorem V_eventually_positive : ∀ᶠ T : ℕ in atTop, 0 < V T := by
  filter_upwards [eventually_ge_atTop 1] with T h
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (((fractional_half h).trans (fractional_le_oblivious T)).trans (oblivious_le_adaptive T))

/-- The price of adapting the adversary, compared even to fractional accounting. -/
theorem adaptation_ratio {s ε : ℝ} (upper : UpperBound s) (lower : LowerBound s)
    (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop,
      V T / F T ≤ K * (L T)^(5-g_of_s_real s) * (ell T)^(3+ε) := by
  obtain ⟨C, hC, hu⟩ := upper
  obtain ⟨c, hc, hl⟩ := lower ε he
  refine ⟨C/c, div_pos hC hc, ?_⟩
  filter_upwards [hl, hu, eventually_ge_atTop 1] with T h₁ h₂ ht
  have hp := L_pos T
  have hq := ell_pos T
  have hf : 0 < F T := lt_of_lt_of_le (by norm_num) (fractional_half ht)
  rw [div_le_iff₀ hf]
  apply h₂.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [show 5-g_of_s_real s = (2-g_of_s_real s) + (↑(3:ℕ):ℝ) by norm_num; ring,
    rpow_add hp, rpow_natCast]
  apply le_of_eq
  field_simp
  ring

theorem upper_littleO {s e : ℝ} (upper : UpperBound s) (h : g_of_s_real s < e) :
    V =o[atTop] (fun T : ℕ => (T:ℝ)^e) := by
  obtain ⟨C, hC, hu⟩ := upper_scale upper
  have hp : ∀ᶠ T in atTop, 0 < scale C (g_of_s_real s) (2-g_of_s_real s) 0 T := by
    filter_upwards [eventually_ge_atTop 1] with T ht
    exact scale_pos hC _ _ _ ht
  have ho := rate_littleO hp (log_scale_limit hC _ _ _) h
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [ho.def hc, hu, V_eventually_positive, hp] with T hb hv hvp hsp
  exact (show ‖V T‖ ≤ ‖scale C (g_of_s_real s) (2-g_of_s_real s) 0 T‖ by
    rwa [Real.norm_of_nonneg hvp.le, Real.norm_of_nonneg hsp.le]).trans hb

theorem adaptive_littleO (upper : UpperBound sStar) (cap : g_of_s_real sStar ≤ 15999/25999) :
    V =o[atTop] (fun T : ℕ => (T:ℝ)^((8:ℝ)/13)) :=
  upper_littleO upper (cap.trans_lt (by norm_num))

theorem adaptive_littleO_of_pass (upper : UpperBound sStar) (cert : Pass (s_hi:ℝ)) :
    V =o[atTop] (fun T : ℕ => (T:ℝ)^((8:ℝ)/13)) := by
  have hh := (pass_iff (by norm_num [s_hi])).mp cert
  have he := g_real_strictMono.monotoneOn star_pos.le (star_pos.le.trans hh) hh
  apply adaptive_littleO upper
  exact he.trans_eq (by norm_num [g_of_s_real, s_hi])

theorem violation_forces_growth (lower : LowerBound sStar)
    {s : ℝ} (hs : 0 ≤ s) (hv : Violation s) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ T : ℕ in atTop, (T:ℝ) ^ (g_of_s_real s + η) < F T := by
  have hg := (exponent_witness hs).mpr hv
  obtain ⟨b, hb, hb'⟩ := exists_between hg
  obtain ⟨c, hc, h⟩ := lower_scale lower (show (0:ℝ) < 1 by norm_num)
  refine ⟨b-g_of_s_real s, sub_pos.mpr hb, ?_⟩
  have hlim := log_scale_limit hc (g_of_s_real sStar) (-3) (-(3+1))
  filter_upwards [h, hlim.eventually (lt_mem_nhds hb'), eventually_ge_atTop 2] with T hT hr ht
  have hp := scale_pos hc (g_of_s_real sStar) (-3) (-(3+1)) (le_trans (by decide : 1 ≤ 2) ht)
  have hn : (0:ℝ) < T := by positivity
  apply lt_of_lt_of_le _ hT
  rw [add_sub_cancel, ← log_lt_log_iff (rpow_pos_of_pos hn _) hp, log_rpow hn]
  exact (lt_div_iff₀ (alphabet_log_pos ht)).mp hr
end OneExponent
