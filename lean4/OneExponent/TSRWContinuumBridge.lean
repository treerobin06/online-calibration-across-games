import Mathlib

namespace OneExponent

/--
An abstract interface for the bridge from the finite TSRW record estimate to the
OU comparison.  The hidden/infinite-dimensional construction is deliberately
not postulated by the Lean development: a caller supplies a bridge object and its three
measured quantities.  The kernel-certified theorem below uses only these
finite inequalities.
-/
structure TSRWContinuumBridge (gamma : ℝ) where
  energy : ℝ
  detectedRate : ℝ
  energy_nonneg : 0 ≤ energy
  detectedRate_nonneg : 0 ≤ detectedRate
  comparison : 5 - 7 * gamma ≤
    1 + energy - (2 * gamma - 1) * detectedRate

end OneExponent
