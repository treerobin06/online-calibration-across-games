import Mathlib
import GF1Unified.U25

namespace GF1Unified
namespace U4TransferCore

/-! U4 is the algebraic transfer layer.  Every theorem is finite and
conditional on its certificate hypotheses. -/

theorem scaling_transfer
    {M : ℕ → ℚ} {n k A D : ℕ}
    (hM : 0 ≤ M n)
    (hcompose : M n ^ k ≤ M (n ^ k))
    (hcertificate : M (n ^ k) ^ D ≤
      (n ^ k : ℚ) ^ A) :
    M n ^ (k * D) ≤ (n : ℚ) ^ (k * A) := by
  calc
    M n ^ (k * D) = (M n ^ k) ^ D := by
      rw [pow_mul]
    _ ≤ M (n ^ k) ^ D := by
      have hk : 0 ≤ M n ^ k := pow_nonneg hM _
      exact pow_le_pow_left₀ hk hcompose D
    _ ≤ (n ^ k : ℚ) ^ A := hcertificate
    _ = (n : ℚ) ^ (k * A) := by
      exact (pow_mul (n : ℚ) k A).symm

theorem one_row_transfer
    {M : ℕ → ℚ} {n k : ℕ}
    (hM : 0 ≤ M n)
    (hcompose : M n ^ k ≤ M (n ^ k))
    (hrow : M (n ^ k) ^ PoissonValleyCore.alphaDenominator ≤
      (n ^ k : ℚ) ^ PoissonValleyCore.alphaNumerator) :
    M n ^ (k * PoissonValleyCore.alphaDenominator) ≤
      (n : ℚ) ^ (k * PoissonValleyCore.alphaNumerator) := by
  exact scaling_transfer hM hcompose hrow

/-- Monotonicity of the integer-power certificate in its horizon. -/
theorem finite_restriction
    {M : ℕ → ℚ} {N : ℕ}
    (h : ∀ n : ℕ, 0 ≤ M n →
      M n ^ PoissonValleyCore.alphaDenominator ≤
        (n : ℚ) ^ PoissonValleyCore.alphaNumerator) :
    ∀ n : ℕ, n ≤ N → 0 ≤ M n →
      M n ^ PoissonValleyCore.alphaDenominator ≤
        (n : ℚ) ^ PoissonValleyCore.alphaNumerator := by
  intro n _ hn
  exact h n hn

end U4TransferCore
end GF1Unified
