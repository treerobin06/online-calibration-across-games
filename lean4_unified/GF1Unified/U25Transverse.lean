import Mathlib

namespace GF1Unified
namespace TransverseGuardK3R32

/-! A small exact-arithmetic core for the rotating three-coordinate board.

This file deliberately formalizes the finite identities and rational
certificates that are independent of the analytic occupation argument.
-/

/-- A cyclic three-block with integer coordinates. -/
structure CyclicBlock where
  a : ℤ
  b : ℤ
  c : ℤ

/-- The coordinate obtained by reading a block at a cyclic index. -/
def CyclicBlock.coord (u : CyclicBlock) (i : Fin 3) : ℤ :=
  match i.1 with
  | 0 => u.a
  | 1 => u.b
  | _ => u.c

/-- The rotating digit used by the three-coordinate guard. -/
def cyclicDigit (anchor x t : ℤ) (i : Fin 3) : ℤ :=
  match i.1 with
  | 0 => anchor + t
  | 1 => x
  | _ => -anchor - t - x

/-- Core cyclic identity: every digit lies in the zero-sum plane. -/
theorem cyclicDigit_sum (anchor x t : ℤ) :
    cyclicDigit anchor x t 0 + cyclicDigit anchor x t 1 +
      cyclicDigit anchor x t 2 = 0 := by
  simp [cyclicDigit]

/-- The same identity for an arbitrary cyclic block. -/
theorem CyclicBlock.coord_sum (u : CyclicBlock) :
    u.coord 0 + u.coord 1 + u.coord 2 = u.a + u.b + u.c := by
  simp [CyclicBlock.coord]

/-- Pascal's recurrence with the lower-side padding used by U7/U14. -/
def boardCount (m l : ℕ) : ℕ := Nat.choose m l

def boardWidth (m l : ℕ) : ℕ := boardCount m l * 2 ^ (m - l)

theorem boardCount_succ_succ (m l : ℕ) :
    boardCount (m + 1) (l + 1) = boardCount m l + boardCount m (l + 1) := by
  simpa [boardCount, Nat.succ_eq_add_one] using Nat.choose_succ_succ m l

/-- Exact recurrence for the padded board width.  The side with one extra
central decision carries the factor two. -/
theorem boardWidth_recurrence {m l : ℕ} (hl : l + 1 ≤ m) :
    boardWidth (m + 1) (l + 1) =
      boardWidth m l + 2 * boardWidth m (l + 1) := by
  unfold boardWidth boardCount
  rw [Nat.choose_succ_succ]
  rw [show m + 1 - (l + 1) = m - l by omega]
  have hrel : m - l = (m - (l + 1)) + 1 := by omega
  rw [hrel, pow_succ]
  ring

/-- Closed U7 family at r=3/2, written as a rational function of
`a = K-3`.  This is the deterministic-grid family in the source proof. -/
def u7Family (a : ℚ) : ℚ := (8 * a + 3) / (15 * a + 6)

theorem u7Family_gt_half {a : ℚ} (ha : 0 < a) :
    (1 : ℚ) / 2 < u7Family a := by
  unfold u7Family
  have hd : 0 < 15 * a + 6 := by positivity
  apply (lt_div_iff₀ hd).2
  nlinarith

theorem u7Family_k4 : u7Family 1 = (11 : ℚ) / 21 := by
  norm_num [u7Family]

theorem u7Family_k5 : u7Family 2 = (19 : ℚ) / 36 := by
  norm_num [u7Family]

theorem u7Family_k10 : u7Family 7 = (59 : ℚ) / 111 := by
  norm_num [u7Family]

/-- The closed U14 scalar-median expression.  The parameters are kept
explicit so that the finite certificate does not hide any rounding.  Here
`t=1/m`, `h=k/m`, `A=a+h`, and `beta=2+4(A-t)` (because r=3/2). -/
def u14Limit (a k m : ℚ) : ℚ :=
  let t := 1 / m
  let h := k / m
  let aa := a + h
  let beta := 2 + 4 * (aa - t)
  (beta / 2 + (aa - t) / (3 / 2)) / (aa + beta)

def u14Family (a k m : ℚ) : ℚ := (u7Family a + u14Limit a k m) / 2

/-- Generic closed-family comparison: once the scalar-median limit exceeds
U7, averaging the two closed constructions preserves the strict inequality. -/
theorem u14Family_gt_u7_of_limit_gt {a k m : ℚ}
    (h : u7Family a < u14Limit a k m) :
    u7Family a < u14Family a k m := by
  unfold u14Family
  linarith

theorem u14_k4_exact :
    u14Family 1 13 8192 = (1262911 : ℚ) / 2411010 := by
  norm_num [u14Family, u14Limit, u7Family]

theorem u14_k5_exact :
    u14Family 2 21 2097152 = (956305151 : ℚ) / 1811946600 := by
  norm_num [u14Family, u14Limit, u7Family]

theorem u14_k10_exact :
    u14Family 7 61 2305843009213693952 =
      (10067310578226987829951 : ℚ) / 18940194477681282188550 := by
  norm_num [u14Family, u14Limit, u7Family]

theorem u14_k4_strict :
    u7Family 1 < u14Family 1 13 8192 := by
  rw [u7Family_k4, u14_k4_exact]
  norm_num

theorem u14_k5_strict :
    u7Family 2 < u14Family 2 21 2097152 := by
  rw [u7Family_k5, u14_k5_exact]
  norm_num

theorem u14_k10_strict :
    u7Family 7 < u14Family 7 61 2305843009213693952 := by
  rw [u7Family_k10, u14_k10_exact]
  norm_num

/-- The K=3,r=3/2 attained certificate from U14. -/
def attainedK3R32 : ℚ :=
  (3 * 270165 + 2 * 80198) / (3 * (3 * 31203 + 2 * 270165))

theorem attainedK3R32_exact :
    attainedK3R32 = (970891 : ℚ) / 1901817 := by
  norm_num [attainedK3R32]

theorem attainedK3R32_gt_51_100 :
    (51 : ℚ) / 100 < attainedK3R32 := by
  rw [attainedK3R32_exact]
  norm_num

/-- The strict excess over 51/100 is itself an exact positive rational. -/
theorem attainedK3R32_excess :
    attainedK3R32 - (51 : ℚ) / 100 = (96433 : ℚ) / 190181700 := by
  rw [attainedK3R32_exact]
  norm_num

/-- Conditional game-exponent form of the certificate.  The analytic
construction supplies the hypothesis `attainedK3R32 ≤ gStar`; this Lean
core then performs the exact order transfer and does not pretend to prove
that analytic hypothesis. -/
theorem gStar_ge_attainedK3R32 {gStar : ℚ}
    (hcert : attainedK3R32 ≤ gStar) :
    (970891 : ℚ) / 1901817 ≤ gStar ∧ (51 : ℚ) / 100 < gStar := by
  constructor
  · rw [attainedK3R32_exact] at hcert
    exact hcert
  · exact lt_of_lt_of_le attainedK3R32_gt_51_100 hcert

end TransverseGuardK3R32
end GF1Unified
