import OneExponent.MulticlassSeparation
import OneExponent.V2Bounds
import Mathlib.Tactic.IntervalCases

/-! Scalar exponents from the supplied self-contained certificate, compared to the
existing multiclass curves. No transition matrix, subeigenvector, or improved law
for F3 is assumed or inferred from the scalar data. -/
noncomputable section
namespace OneExponent.Multiclass.SelfContained
open Filter Topology

def g₃ : ℝ := 367154/586571
def powerCurve (D : ℕ) : ℝ := (2*3^D-1)/(3*3^D-1)
def g_self (K : ℕ) : ℝ :=
  if K < 3 then 0 else if K = 3 then g₃ else
    if K ≤ 65536 then powerCurve (K-2) else g_vertex K

/-- Count, guard, penalty, block, score and time powers in the supplied JSON.
Arithmetic of the scalar witness only, not a spectral inequality. -/
theorem seed_power_accounting :
    (153881 + 65536 : ℕ) = 219417 ∧ 3*1024 = (3072 : ℕ) ∧
    2*(219417-3072) = (432690 : ℕ) ∧ 432690-65536 = (367154 : ℕ) ∧
    432690+153881 = (586571 : ℕ) ∧
    ((432690-65536 : ℝ)/(432690+153881)) = g₃ := by norm_num [g₃]

theorem ternary_scalar : g_self 3 = 367154/586571 := by norm_num [g_self,g₃]
theorem ternary_improvements : (5:ℝ)/8 < g_self 3 ∧ (429:ℝ)/686 < g_self 3 := by
  rw [ternary_scalar]; norm_num

theorem coordinate_branch {K : ℕ} (hl : 4 ≤ K) (hu : K ≤ 65536) :
    g_self K = powerCurve (K-2) := by
  simp [g_self, show ¬ K < 3 by omega, show K ≠ 3 by omega, hu]

theorem power_denom_pos (D : ℕ) : (0:ℝ) < 3*3^D-1 := by
  linarith only [one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n := D)]

theorem power_strictMono : StrictMono powerCurve := by
  intro D E h
  unfold powerCurve
  rw [div_lt_div_iff₀ (power_denom_pos D) (power_denom_pos E)]
  nlinarith only [pow_lt_pow_right₀ (show (1:ℝ) < 3 by norm_num) h]

theorem power_lt_ceiling (D : ℕ) : powerCurve D < 2/3 := by
  unfold powerCurve
  apply (div_lt_iff₀ (power_denom_pos D)).2
  linarith

theorem K4 : g_self 4 = 17/26 := by rw [coordinate_branch (by decide) (by decide)]; norm_num [powerCurve]
theorem K16 : g_self 16 = 9565937/14348906 := by
  rw [coordinate_branch (by decide) (by decide)]; norm_num [powerCurve]

theorem coordinate_strictMono : StrictMonoOn g_self (Set.Icc 4 65536) := by
  intro K hK L hL h
  rw [coordinate_branch hK.1 hK.2,coordinate_branch hL.1 hL.2]
  apply power_strictMono
  have hK' := hK.1
  omega

theorem coordinate_gt_five_eighths {K : ℕ} (hl : 4 ≤ K) (hu : K ≤ 65536) :
    (5:ℝ)/8 < g_self K := by
  apply lt_of_lt_of_le _ (coordinate_strictMono.monotoneOn (a := 4) (b := K)
    ⟨le_rfl,by decide⟩ ⟨hl,hu⟩ hl)
  rw [K4]; norm_num

theorem vertex_handoff {K : ℕ} (h : 65537 ≤ K) : g_self K = g_vertex K := by
  simp [g_self,show ¬ K < 3 by omega,show K ≠ 3 by omega,show ¬ K ≤ 65536 by omega]
theorem vertex_handoff_formula {K : ℕ} (h : 65537 ≤ K) :
    g_self K = (vertexParameter K+12)/(vertexParameter K+26) := vertex_handoff h

theorem handoff_exact : g_self 65537 = 2/3 :=
  (vertex_handoff le_rfl).trans g_vertex_boundary

theorem finite_boundary_gap : g_self 65536 < g_self 65537 := by
  rw [coordinate_branch (by decide) le_rfl,handoff_exact]
  exact power_lt_ceiling _

theorem no_coordinate_equality_at_handoff : powerCurve (65537-2) < g_self 65537 := by
  rw [handoff_exact]; exact power_lt_ceiling _

theorem self_tendsto_one : Tendsto g_self atTop (𝓝 1) := by
  apply g_vertex_tendsto_one.congr'
  filter_upwards [eventually_ge_atTop (65537:ℕ)] with K hK
  exact (vertex_handoff hK).symm

/-- The existing coordinate curve is *larger*, not smaller, for K=3 through 9. -/
theorem original_coord_wins_small {K : ℕ} (hl : 3 ≤ K) (hu : K ≤ 9) :
    g_self K < g_coord K := by
  interval_cases K <;> norm_num [g_self,g₃,powerCurve,g_coord]

theorem self_beats_coord_mid {K : ℕ} (hl : 10 ≤ K) (hu : K ≤ 65536) :
    g_coord K < g_self K := by
  apply (g_coord_lt_cap K (by omega)).trans_le
  rw [coordinate_branch (by omega) hu]
  apply le_trans _ (power_strictMono.monotone (a:=8) (b:=K-2) (by omega))
  norm_num [powerCurve]

theorem self_beats_coord_large {K : ℕ} (h : 65537 ≤ K) : g_coord K < g_self K := by
  rw [vertex_handoff h]
  rcases eq_or_lt_of_le h with rfl | hk
  · rw [g_vertex_boundary]
    exact g_coord_lt_two_thirds _ (by decide)
  · exact (g_coord_lt_two_thirds K (by omega)).trans (g_vertex_gt_two_thirds_large K (by omega))

theorem original_coord_crossover {K : ℕ} (hK : 3 ≤ K) :
    g_coord K < g_self K ↔ 10 ≤ K := by
  constructor
  · intro h
    by_contra hh
    exact lt_asymm (original_coord_wins_small hK (by omega)) h
  · intro h
    by_cases hu : K ≤ 65536
    · exact self_beats_coord_mid h hu
    · exact self_beats_coord_large (by omega)

theorem parameter_interval {K : ℕ} (hk : 3 ≤ K) :
    (Nat.log 2 (K-1) : ℝ) ≤ vertexParameter K ∧
      vertexParameter K < (Nat.log 2 (K-1) : ℝ)+1 := by
  have lo := Nat.pow_log_le_self 2 (show K-1 ≠ 0 by omega)
  have hi := Nat.lt_pow_succ_log_self (b:=2) (by decide) (K-1)
  rw [Nat.succ_eq_add_one,pow_succ] at hi
  let t : ℝ := ((2^Nat.log 2 (K-1) : ℕ) : ℝ)
  have tp : 0 < t := by unfold t; positivity
  have hr : t ≤ ((K-1 : ℕ):ℝ) := by unfold t; exact_mod_cast lo
  have hr' : ((K-1 : ℕ):ℝ) < t*2 := by unfold t; exact_mod_cast hi
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hr) tp.le)
  · apply add_lt_add_left
    exact (div_lt_iff₀ tp).2 (by linarith)

theorem parameter_mono {K L : ℕ} (hk : 3 ≤ K) (hkl : K ≤ L) :
    vertexParameter K ≤ vertexParameter L := by
  have hn : K-1 ≤ L-1 := by omega
  have hj := Nat.log_mono_right (b:=2) hn
  rcases eq_or_lt_of_le hj with he | he
  · unfold vertexParameter
    simp only [he]
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_sub_right (by exact_mod_cast hn) _
  · have hr : ((Nat.log 2 (K-1) : ℕ):ℝ)+1 ≤ (Nat.log 2 (L-1) : ℝ) := by
      exact_mod_cast (show Nat.log 2 (K-1)+1 ≤ Nat.log 2 (L-1) by omega)
    exact (parameter_interval hk).2.le.trans (hr.trans (parameter_interval (by omega : 3 ≤ L)).1)

theorem vertex_mono {K L : ℕ} (hk : 3 ≤ K) (hkl : K ≤ L) : g_vertex K ≤ g_vertex L := by
  have h := parameter_mono hk hkl
  have hn : 0 ≤ vertexParameter K :=
    (Nat.cast_nonneg _).trans (parameter_interval hk).1
  unfold g_vertex
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [h]

theorem vertex_before_handoff : g_vertex 65536 = 917503/1376255 := by
  have h : Nat.log 2 65535 = 15 := by apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num
  norm_num [g_vertex,vertexParameter,h]

theorem self_beats_vertex_before {K : ℕ} (hl : 3 ≤ K) (hu : K ≤ 65536) :
    g_vertex K < g_self K := by
  rcases eq_or_lt_of_le hl with rfl | hl'
  · have h : Nat.log 2 2 = 1 := by apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num
    norm_num [ternary_scalar,g_vertex,vertexParameter,h]
  have h4 : 4 ≤ K := by omega
  by_cases h16 : 16 ≤ K
  · apply lt_of_le_of_lt (vertex_mono hl hu)
    apply lt_of_lt_of_le _ (coordinate_strictMono.monotoneOn (a:=16) (b:=K)
      ⟨by decide,by decide⟩ ⟨h4,hu⟩ h16)
    rw [vertex_before_handoff,K16]; norm_num
  · apply lt_of_le_of_lt (vertex_mono hl (by omega : K ≤ 15))
    apply lt_of_lt_of_le _ (coordinate_strictMono.monotoneOn (a:=4) (b:=K)
      ⟨le_rfl,by decide⟩ ⟨h4,hu⟩ h4)
    have h : Nat.log 2 14 = 3 := by apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num
    norm_num [K4,g_vertex,vertexParameter,h]

theorem vertex_equality_iff {K : ℕ} (hK : 3 ≤ K) :
    g_self K = g_vertex K ↔ 65537 ≤ K := by
  refine ⟨?_, vertex_handoff⟩
  intro he
  by_contra hu
  exact (self_beats_vertex_before hK (by omega)).ne he.symm

end OneExponent.Multiclass.SelfContained
