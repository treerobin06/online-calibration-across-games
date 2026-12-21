import OneExponent.WordPressure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact logarithmic losses from Appendix A, with the natural-number ceiling. -/
noncomputable section
namespace OneExponent
open Filter Topology Real Asymptotics

def L (T : ℕ) : ℝ := 1 + (⌈logb 2 T⌉₊ : ℝ)
def ell (T : ℕ) : ℝ := 1 + logb 2 (L T)
def logRate (f : ℕ → ℝ) (T : ℕ) := log (f T) / log T

theorem L_one (T : ℕ) : 1 ≤ L T := le_add_of_nonneg_right (by positivity)
theorem L_pos (T : ℕ) : 0 < L T := zero_lt_one.trans_le (L_one T)
theorem ell_one (T : ℕ) : 1 ≤ ell T :=
  le_add_of_nonneg_right (logb_nonneg (by norm_num) (L_one T))
theorem ell_pos (T : ℕ) : 0 < ell T := zero_lt_one.trans_le (ell_one T)

theorem log_constant_zero (c : ℝ) :
    Tendsto (fun T : ℕ => c / log T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop log_nat_atTop

theorem log_rate_domination {f h : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ T, 1 ≤ f T) (hh : ∀ᶠ T in atTop, 0 < h T ∧ f T ≤ c * h T)
    (hr : Tendsto (logRate h) atTop (𝓝 0)) : Tendsto (logRate f) atTop (𝓝 0) := by
  have htop : Tendsto (fun T : ℕ => log c / log T + logRate h T) atTop (𝓝 0) := by
    simpa using (log_constant_zero (log c)).add hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
  · filter_upwards [eventually_ge_atTop 2] with T hT
    exact div_nonneg (log_nonneg (hf T)) (alphabet_log_pos hT).le
  · filter_upwards [eventually_ge_atTop 2, hh] with T hT ht
    have hle := log_le_log (zero_lt_one.trans_le (hf T)) ht.2
    rw [log_mul hc.ne' ht.1.ne'] at hle
    unfold logRate
    rw [← add_div]
    exact div_le_div_of_nonneg_right hle (alphabet_log_pos hT).le

theorem log_L_zero : Tendsto (logRate L) atTop (𝓝 0) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have h : Tendsto (logRate (fun T => log T)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_nat_atTop)
  apply log_rate_domination (c := 2 + 1 / log 2) (by positivity) L_one _ h
  filter_upwards [eventually_ge_atTop 2, log_nat_atTop.eventually (eventually_ge_atTop 1)]
    with T hT ht
  have h₁ := Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast (show 1 ≤ T by omega) : (1:ℝ) ≤ T))
  refine ⟨alphabet_log_pos hT, ?_⟩
  change 1 ≤ log T at ht
  unfold L
  rw [logb] at h₁ ⊢
  rw [add_mul, one_div, inv_mul_eq_div]
  linarith

theorem log_ell_zero : Tendsto (logRate ell) atTop (𝓝 0) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  apply log_rate_domination (c := 1 + 1 / log 2) (by positivity) ell_one _ log_L_zero
  filter_upwards with T
  refine ⟨L_pos T, ?_⟩
  rw [ell, logb, add_mul, one_mul, one_div, inv_mul_eq_div]
  apply add_le_add (L_one T)
  exact div_le_div_of_nonneg_right ((log_le_sub_one_of_pos (L_pos T)).trans (by linarith)) hp.le

def scale (c g a b : ℝ) (T : ℕ) :=
  c * (T:ℝ)^g * ((L T)^a * (ell T)^b)

theorem scale_pos {c : ℝ} (hc : 0 < c) (g a b : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    0 < scale c g a b T :=
  mul_pos (mul_pos hc (rpow_pos_of_pos (by exact_mod_cast hT) _))
    (mul_pos (rpow_pos_of_pos (L_pos T) _) (rpow_pos_of_pos (ell_pos T) _))

theorem log_scale_limit {c : ℝ} (hc : 0 < c) (g a b : ℝ) :
    Tendsto (logRate (scale c g a b)) atTop (𝓝 g) := by
  have h : Tendsto (fun T : ℕ => log c / log T + g + (a*logRate L T + b*logRate ell T))
      atTop (𝓝 g) := by
    simpa using ((log_constant_zero (log c)).add (tendsto_const_nhds (x := g))).add
      ((log_L_zero.const_mul a).add (log_ell_zero.const_mul b))
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with T ht
  have hp : (0:ℝ) < T := by positivity
  have hl := L_pos T
  have he := ell_pos T
  have hlog := alphabet_log_pos ht
  unfold logRate scale
  rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hp, log_rpow hl, log_rpow he]
  field_simp

theorem rate_by_squeeze {f l u : ℕ → ℝ} {g : ℝ}
    (hl : Tendsto (logRate l) atTop (𝓝 g)) (hu : Tendsto (logRate u) atTop (𝓝 g))
    (h : ∀ᶠ T in atTop, 0 < l T ∧ l T ≤ f T ∧ f T ≤ u T) :
    Tendsto (logRate f) atTop (𝓝 g) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [h, eventually_ge_atTop 2] with T hh ht
    exact div_le_div_of_nonneg_right (log_le_log hh.1 hh.2.1) (alphabet_log_pos ht).le
  · filter_upwards [h, eventually_ge_atTop 2] with T hh ht
    exact div_le_div_of_nonneg_right (log_le_log (hh.1.trans_le hh.2.1) hh.2.2)
      (alphabet_log_pos ht).le

theorem rate_littleO {f : ℕ → ℝ} {g e : ℝ} (hf : ∀ᶠ T in atTop, 0 < f T)
    (h : Tendsto (logRate f) atTop (𝓝 g)) (he : g < e) :
    f =o[atTop] (fun T : ℕ => (T:ℝ)^e) := by
  obtain ⟨u, hgu, hue⟩ := exists_between he
  have ht : Tendsto (fun T : ℕ => (T:ℝ)^(-(e-u))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hue)).comp tendsto_natCast_atTop_atTop
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [hf, h.eventually (gt_mem_nhds hgu), ht.eventually (gt_mem_nhds hc),
    eventually_ge_atTop 2] with T hpos hrate hpow hT
  have hn : (0:ℝ) < T := by positivity
  have h₁ : f T < (T:ℝ)^u := by
    rw [← log_lt_log_iff hpos (rpow_pos_of_pos hn _), log_rpow hn]
    exact (div_lt_iff₀ (alphabet_log_pos hT)).mp hrate
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (rpow_nonneg hn.le _)]
  apply h₁.le.trans
  have hh := mul_le_mul_of_nonneg_right hpow.le (rpow_nonneg hn.le e)
  rwa [← rpow_add hn, show -(e-u)+e = u by ring] at hh
end OneExponent
