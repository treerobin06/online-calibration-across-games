import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The growth transform, in both scalar fields. -/
namespace OneExponent

def g_of_s (s : ℚ) : ℚ := (1 + s) / (2 + s)
noncomputable def g_of_s_real (s : ℝ) : ℝ := (1 + s) / (2 + s)

theorem g_strictMono : StrictMonoOn g_of_s (Set.Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  unfold g_of_s
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem g_real_strictMono : StrictMonoOn g_of_s_real (Set.Ici 0) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  unfold g_of_s_real
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem g_cast (s : ℚ) : (g_of_s s : ℝ) = g_of_s_real s := by
  simp [g_of_s, g_of_s_real]

end OneExponent
