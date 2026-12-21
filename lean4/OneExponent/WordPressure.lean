import OneExponent.StrictSublinear
import OneExponent.RationalBounds

/-! The threshold, exact equality test, and finite strict witnesses. -/
noncomputable section
namespace OneExponent
open Real
variable {s t : ℝ}

def Pass (s : ℝ) := ∀ n : ℕ, 2 ≤ n → D s n ≤ (n:ℝ) ^ s
def Violation (s : ℝ) := ∃ n : ℕ, 2 ≤ n ∧ ∃ w : Word n, (n:ℝ) ^ s < Z s w

theorem d_zero_lower : log (5/4) / log 3 ≤ d 0 := by
  have h : rate 0 3 ≤ d 0 := rate_le_d le_rfl (by decide)
  unfold rate at h
  norm_num only [Nat.cast_ofNat] at h
  exact (div_le_div_of_nonneg_right (log_le_log (by norm_num) three_letter_lower.1)
    (log_pos (by norm_num : (1:ℝ) < 3)).le).trans h

theorem d_zero_pos : 0 < d 0 :=
  (div_pos (log_pos (by norm_num : (1:ℝ) < 5/4)) (log_pos (by norm_num : (1:ℝ) < 3))).trans_le
    d_zero_lower

theorem fixed_exists : ∃ s ∈ Set.Icc (0:ℝ) 1, d s = s := by
  have hc : ContinuousOn (fun x => d x - x) (Set.Icc (0:ℝ) 1) :=
    (d_continuous.mono Set.Icc_subset_Ici_self).sub continuousOn_id
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc' zero_le_one hc
    (show (0:ℝ) ∈ Set.Icc (d 1 - 1) (d 0 - 0) from
      ⟨sub_nonpos.mpr (d_bounds zero_le_one).2, by linarith [d_zero_pos]⟩)
  exact ⟨s, hs, sub_eq_zero.mp h⟩

def sStar := Classical.choose fixed_exists

theorem star_mem : sStar ∈ Set.Icc (0:ℝ) 1 := (Classical.choose_spec fixed_exists).1
theorem star_fixed : d sStar = sStar := (Classical.choose_spec fixed_exists).2

theorem star_pos : 0 < sStar := by
  rcases star_mem.1.eq_or_lt with h | h
  · have hf := star_fixed
    rw [← h] at hf
    linarith [d_zero_pos]
  · exact h

theorem star_unique (hs : 0 ≤ s) (h : d s = s) : s = sStar := by
  rcases le_total s sStar with h₀ | h₀
  · linarith [d_antitone hs h₀, star_fixed]
  · linarith [d_antitone star_pos.le h₀, star_fixed]

theorem pass_iff_d (hs : 0 ≤ s) : Pass s ↔ d s ≤ s := by
  have h : ∀ n : ℕ, 2 ≤ n → (D s n ≤ (n:ℝ)^s ↔ rate s n ≤ s) := by
    intro n hn
    have hp : 0 < (n:ℝ) := by positivity
    rw [← log_le_log_iff (D_pos hs (by omega : 1 ≤ n)) (rpow_pos_of_pos hp s),
      log_rpow hp, rate, div_le_iff₀ (alphabet_log_pos hn)]
  constructor
  · intro hp
    exact ciSup_le (fun n => (h n.val n.property).mp (hp _ n.property))
  · intro hd n hn
    exact (h n hn).mpr ((rate_le_d hs hn).trans hd)

theorem pass_iff (hs : 0 ≤ s) : Pass s ↔ sStar ≤ s := by
  rw [pass_iff_d hs]
  constructor
  · intro h
    by_contra! hh
    linarith [d_antitone hs hh.le, star_fixed]
  · intro h
    exact (d_antitone star_pos.le h).trans (star_fixed.trans_le h)

theorem star_pass : Pass sStar := (pass_iff star_pos.le).mpr le_rfl

theorem star_minimum : IsLeast {s : ℝ | 0 ≤ s ∧ Pass s} sStar :=
  ⟨⟨star_pos.le, star_pass⟩, fun _ h => (pass_iff h.1).mp h.2⟩

theorem violation_iff (hs : 0 ≤ s) : Violation s ↔ s < sStar := by
  rw [← not_le, ← pass_iff hs]
  constructor
  · rintro ⟨n, hn, w, hw⟩ h
    exact (not_le.mpr hw) ((Z_le_D (by linarith) w).trans (h n hn))
  · intro h
    by_contra hv
    apply h
    intro n hn
    exact ciSup_le (fun w => le_of_not_gt (fun hgt => hv ⟨n, hn, w, hgt⟩))

theorem exponent_witness (hs : 0 ≤ s) : g_of_s_real s < g_of_s_real sStar ↔ Violation s := by
  rw [violation_iff hs]
  exact (g_real_strictMono.lt_iff_lt hs star_pos.le)

theorem near_violations {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ sStar - ε < t ∧ t < sStar ∧ Violation t := by
  obtain ⟨x, hx, hx'⟩ := exists_between (max_lt star_pos (sub_lt_self sStar he))
  have hp := (le_max_left _ _).trans hx.le
  exact ⟨x, hp, (le_max_right _ _).trans_lt hx, hx', (violation_iff hp).mpr hx'⟩

theorem star_growth_lower : (1:ℝ)/2 < g_of_s_real sStar := by
  have h := g_real_strictMono (show (0:ℝ) ≤ 0 from le_rfl) star_pos.le star_pos
  norm_num [g_of_s_real] at h ⊢
  exact h

theorem star_lt_one : sStar < 1 :=
  star_fixed.symm.trans_lt ((d_antitone le_rfl star_pos.le).trans_lt d_zero_strict)

theorem star_growth_interval : g_of_s_real sStar ∈ Set.Ioo (1/2:ℝ) (2/3) := by
  refine ⟨star_growth_lower, ?_⟩
  have h := g_real_strictMono star_pos.le (show (0:ℝ) ≤ 1 by norm_num) star_lt_one
  exact h.trans_eq (by norm_num [g_of_s_real])

theorem certified_growth (hl : Violation (s_lo:ℝ)) (hu : Pass (s_hi:ℝ)) :
    (4:ℝ)/7 < (g_lo:ℝ) ∧ (g_lo:ℝ) < g_of_s_real sStar ∧
    g_of_s_real sStar ≤ (g_hi:ℝ) ∧ (g_hi:ℝ) < 8/13 :=
  g_bracket ((violation_iff (by norm_num [s_lo])).mp hl) ((pass_iff (by norm_num [s_hi])).mp hu)
end OneExponent
