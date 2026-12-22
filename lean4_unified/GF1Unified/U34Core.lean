import Mathlib

namespace GF1Unified
namespace U34Core

/-! U34's certified mixed one-field constants.  The source computation is not
reproved here; only exact rational identities and explicitly scoped inequalities
are exposed. -/

def C : ℚ := 13 / 40
def D : ℚ := 5273 / 100
def H : ℚ := 43597 / 100000
def Kupper : ℚ := 39 / 10
def c : ℚ := 7839 / 250000
def e : ℚ := 75901 / 500000
def eta : ℚ := 3 / 200000
def q : ℚ := 243597 / 200000
def s : ℚ := 436009 / 1000000
def p : ℚ := 424099 / 500000
def gamma : ℚ := 28959 / 100000
def kappa : ℚ := 423009 / 1000000
def g : ℚ := 1436009 / 2436009
def oldG : ℚ := 71817 / 121817
def improvement : ℚ := 16550000 / 296747308353
def insertionSlack : ℚ := 6403 / 8974812500

def bridgeRectangles : ℕ := 170
def bridgeUpperCeilBillionths : ℕ := 249995029
def chordLowerFloorBillionths : ℕ := 2205568

theorem H_exact : H = (43597 : ℚ) / 100000 := by rfl

theorem q_exact : q = (243597 : ℚ) / 200000 := by rfl

theorem q_identity : q = 1 + H / 2 := by
  norm_num [q, H]

theorem g_exact : g = (1436009 : ℚ) / 2436009 := by rfl

theorem g_pos : 0 < g := by norm_num [g]

theorem g_lt_58955 : g < (58955 : ℚ) / 100000 := by
  norm_num [g]

theorem g_gt_589 : (589 : ℚ) / 1000 < g := by
  norm_num [g]

/-- The architecture-specific negative result is a finite certificate, not a
claim about every possible binary-word construction. -/
theorem certified_tier_not_le_5890 : ¬ g ≤ (589 : ℚ) / 1000 := by
  exact not_le_of_gt g_gt_589

theorem improvement_positive : 0 < improvement := by norm_num [improvement]
theorem insertionSlack_positive : 0 < insertionSlack := by norm_num [insertionSlack]

theorem bridgeRectangles_exact : bridgeRectangles = 170 := by rfl

structure Certificate where
  exponent : ℚ
  upperTier : ℚ
  lowerTier : ℚ
  positiveMargin : 0 < upperTier - exponent

/-- The exact U34 certificate row retained as data plus a checked margin. -/
def certificate : Certificate :=
  { exponent := g
    upperTier := (58955 : ℚ) / 100000
    lowerTier := (589 : ℚ) / 1000
    positiveMargin := by
      norm_num [g] }

theorem certificate_margin : 0 < certificate.upperTier - certificate.exponent := by
  exact certificate.positiveMargin

theorem certificate_lower_tier_fails : ¬ certificate.exponent ≤ certificate.lowerTier := by
  exact certified_tier_not_le_5890

end U34Core
end GF1Unified
