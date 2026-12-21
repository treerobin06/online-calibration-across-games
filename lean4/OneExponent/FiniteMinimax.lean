import OneExponent.SeparationWeights
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! The open box formulation does not require attainment on either side. -/
noncomputable section
namespace OneExponent

theorem finite_minimax {A Y : Type} [Nonempty A] [Fintype A] [Fintype Y]
    (f : A → Y → ℝ) {c r : ℝ} (hc : c < r)
    (bound : ∀ μ : Law Y, ∀ b : ℝ, (∀ a, b ≤ μ.ev (f a)) → b ≤ c) :
    ∃ Q : Lottery A, ∀ y, Q.avg (fun a => f a y) < r := by
  by_contra hn
  have hd : Disjoint (strictBox Y r) (payoffSet f) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨Q, rfl⟩
    exact hn ⟨Q, h⟩
  obtain ⟨L, u, hlo, hhi⟩ := geometric_hahn_banach_open (convex_box Y r) (open_box Y r)
    (convex_payoff f) hd
  obtain ⟨μ, b, hcb, hb⟩ := separation_law f hc (u := u) L.toLinearMap hlo hhi
  exact (not_le.mpr hcb) (bound μ b hb)

theorem grid_minimax {T : ℕ} {r : ℝ} (hr : B T < r) :
    ∃ Q : Lottery (GridPolicy T), ∀ y, Q.avg (fun a => loss (asPolicy a) y) < r := by
  classical
  exact finite_minimax (fun a : GridPolicy T => loss (asPolicy a)) hr
    (fun μ _ h => grid_bayes_lower μ h)

theorem fractional_le_bayes (T : ℕ) : F T ≤ B T := by
  by_contra! hn
  obtain ⟨r, hr, hr'⟩ := exists_between hn
  obtain ⟨Q, hQ⟩ := grid_minimax hr
  exact (not_le.mpr hr') (fractional_upper (marginal Q) (fun y => (marginal_jensen Q y).trans (hQ y).le))
end OneExponent
