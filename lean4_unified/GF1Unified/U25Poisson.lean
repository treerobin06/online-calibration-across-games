import Mathlib

namespace GF1Unified
namespace PoissonValleyCore

/-! Exact P2 exponent data and a conditional finite scaling interface.

The analytic Poisson/entropy argument is intentionally not asserted here:
only its exact rational constants and the algebraic transfer step are
formalized. -/

def H : ℚ := 4363 / 10000

def q : ℚ := 1 + H / 2

def alpha : ℚ := H + 1 / 25000

def g : ℚ := (1 + alpha) / (2 + alpha)

def qNumerator : ℕ := 24363

def qDenominator : ℕ := 20000

def alphaNumerator : ℕ := 21817

def alphaDenominator : ℕ := 50000

theorem H_exact : H = (4363 : ℚ) / 10000 := by rfl

theorem q_exact : q = (24363 : ℚ) / 20000 := by
  norm_num [q, H]

theorem alpha_exact : alpha = (21817 : ℚ) / 50000 := by
  norm_num [alpha, H]

theorem q_identity : q = 1 + H / 2 := by rfl

theorem alpha_identity : alpha = H + 1 / 25000 := by rfl

theorem g_exact : g = (71817 : ℚ) / 121817 := by
  norm_num [g, alpha, H]

theorem g_lt_59_100 : g < (59 : ℚ) / 100 := by
  rw [g_exact]
  norm_num

theorem g_gap : (59 : ℚ) / 100 - g = (5503 : ℚ) / 12181700 := by
  rw [g_exact]
  norm_num

theorem q_gt_one : (1 : ℚ) < q := by
  rw [q_exact]
  norm_num

theorem alpha_pos : (0 : ℚ) < alpha := by
  rw [alpha_exact]
  norm_num

/-- The moment/scaling exponent is represented by the exact integer pair
`alphaNumerator/alphaDenominator`; this avoids an unverified real-power
step in the finite Lean core. -/
def alphaBound (M : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, 0 ≤ M n → M n ^ alphaDenominator ≤ (n : ℚ) ^ alphaNumerator

/-- A finite-certificate version of the master bound.  This is a contract:
its hypotheses are the analytic/finite verifier obligations, not axioms. -/
def finiteMasterBound (M : ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ N → 0 ≤ M n → M n ^ alphaDenominator ≤ (n : ℚ) ^ alphaNumerator

theorem finiteMasterBound_is_restriction {M : ℕ → ℚ} {N : ℕ}
    (h : alphaBound M) : finiteMasterBound M N := by
  intro n _ hn
  exact h n hn

/-- Exact scaling transfer for a supermultiplicative pressure.  If a score
at `n` survives iteration to `n^k` and the finite certificate bounds that
iterate, then the corresponding integer-power inequality follows. -/
theorem scaling_transfer_general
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

/-- A one-row finite certificate is enough to instantiate the transfer
lemma at that row; no global master theorem is claimed without the supplied
analytic hypotheses. -/
theorem finite_row_transfer
    {M : ℕ → ℚ} {n k : ℕ}
    (hM : 0 ≤ M n)
    (hcompose : M n ^ k ≤ M (n ^ k))
    (hrow : M (n ^ k) ^ alphaDenominator ≤
      (n ^ k : ℚ) ^ alphaNumerator) :
    M n ^ (k * alphaDenominator) ≤ (n : ℚ) ^ (k * alphaNumerator) :=
  scaling_transfer_general hM hcompose hrow

end PoissonValleyCore
end GF1Unified
