import GF1Unified.U25

namespace GF1Unified
namespace U14AndP2Core

open U25

/-! This module is the explicit joint face of U14 and P2.  It re-exports
exact finite rows from U25 and names the conditional P2 transfer interface. -/

def u14K4 : ℚ := TransverseGuardK3R32.u14Family 1 13 8192
def u14K5 : ℚ := TransverseGuardK3R32.u14Family 2 21 2097152
def u14K10 : ℚ := TransverseGuardK3R32.u14Family 7 61 2305843009213693952

def p2H : ℚ := PoissonValleyCore.H
def p2q : ℚ := PoissonValleyCore.q
def p2alpha : ℚ := PoissonValleyCore.alpha
def p2g : ℚ := PoissonValleyCore.g

theorem u14K4_exact : u14K4 = (1262911 : ℚ) / 2411010 := by
  exact TransverseGuardK3R32.u14_k4_exact

theorem u14K5_exact : u14K5 = (956305151 : ℚ) / 1811946600 := by
  exact TransverseGuardK3R32.u14_k5_exact

theorem u14K10_exact : u14K10 =
    (10067310578226987829951 : ℚ) / 18940194477681282188550 := by
  exact TransverseGuardK3R32.u14_k10_exact

theorem u14K4_gt_u7 :
    TransverseGuardK3R32.u7Family 1 < u14K4 := by
  exact TransverseGuardK3R32.u14_k4_strict

theorem u14K5_gt_u7 :
    TransverseGuardK3R32.u7Family 2 < u14K5 := by
  exact TransverseGuardK3R32.u14_k5_strict

theorem u14K10_gt_u7 :
    TransverseGuardK3R32.u7Family 7 < u14K10 := by
  exact TransverseGuardK3R32.u14_k10_strict

theorem p2H_exact : p2H = (4363 : ℚ) / 10000 := by
  exact PoissonValleyCore.H_exact

theorem p2q_exact : p2q = (24363 : ℚ) / 20000 := by
  exact PoissonValleyCore.q_exact

theorem p2alpha_exact : p2alpha = (21817 : ℚ) / 50000 := by
  exact PoissonValleyCore.alpha_exact

theorem p2g_exact : p2g = (71817 : ℚ) / 121817 := by
  exact PoissonValleyCore.g_exact

theorem p2g_below_59_percent : p2g < (59 : ℚ) / 100 := by
  exact PoissonValleyCore.g_lt_59_100

/-- The P2 analytic argument is represented by a supplied certificate row. -/
def P2Certificate (M : ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ N → 0 ≤ M n →
    M n ^ PoissonValleyCore.alphaDenominator ≤
      (n : ℚ) ^ PoissonValleyCore.alphaNumerator

theorem p2_certificate_restricts
    {M : ℕ → ℚ} {N : ℕ} (h : ∀ n : ℕ, 0 ≤ M n →
      M n ^ PoissonValleyCore.alphaDenominator ≤
        (n : ℚ) ^ PoissonValleyCore.alphaNumerator) :
    P2Certificate M N := by
  intro n _ hn
  exact h n hn

end U14AndP2Core
end GF1Unified
