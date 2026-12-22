import Mathlib

namespace GF1Unified
namespace U23WallCore

/-! U23's finite wall certificate.  Its role is deliberately limited to the
listed rational floors and strict comparisons; the GPU discovery sweep and the
all-horizon extrapolation remain outside Lean. -/

def allHorizon : ℚ := 649127 / 1000000
def liminfLower : ℚ := 1622818057 / 2500000000
def latestP3 : ℚ := 129823 / 200000
def latestP3Liminf : ℚ := 1298230181 / 2000000000
def gainOver64907 : ℚ := 57 / 1000000
def gainOver6488 : ℚ := 327 / 1000000
def gainOverLatestP3 : ℚ := 3 / 250000
def liminfGainOverLatestP3 : ℚ := 121323 / 10000000000
def betaStrictUpper : ℚ := 6497 / 10000
def coarseBetaStrictUpper : ℚ := 64991 / 100000
def qCoarse : ℚ := 5 / 2
def bCoarse : ℚ := 3 / 50
def rCoarse : ℚ := 1 / 24
def qMethod : ℚ := 11 / 4
def bMethod : ℚ := 81 / 2000
def rMethod : ℚ := 711 / 25000

def oldDriftHeadroom : ℚ := 131 / 250000
def unchangedCubicDriftUpper : ℚ := 311381 / 250000

theorem allHorizon_exact : allHorizon = (649127 : ℚ) / 1000000 := by rfl
theorem liminfLower_exact : liminfLower = (1622818057 : ℚ) / 2500000000 := by rfl
theorem latestP3_exact : latestP3 = (129823 : ℚ) / 200000 := by rfl

theorem allHorizon_gt_6488 : (6488 : ℚ) / 10000 < allHorizon := by
  norm_num [allHorizon]

theorem allHorizon_gt_64907 : (64907 : ℚ) / 100000 < allHorizon := by
  norm_num [allHorizon]

theorem liminf_gt_allHorizon : allHorizon < liminfLower := by
  norm_num [allHorizon, liminfLower]

theorem latestP3_lt_allHorizon : latestP3 < allHorizon := by
  norm_num [latestP3, allHorizon]

theorem liminfGain_positive : 0 < liminfGainOverLatestP3 := by
  norm_num [liminfGainOverLatestP3]

theorem betaStrictUpper_gt_allHorizon : allHorizon < betaStrictUpper := by
  norm_num [allHorizon, betaStrictUpper]

theorem method_wall_below_coarse_wall : betaStrictUpper < coarseBetaStrictUpper := by
  norm_num [coarseBetaStrictUpper, betaStrictUpper]

structure WallCertificate where
  finiteFloor : ℚ
  asymptoticCandidate : ℚ
  candidateBelowFinite : asymptoticCandidate < finiteFloor
  wallUpper : ℚ
  candidateBelowWall : asymptoticCandidate < wallUpper

/-- A compact checked package for the U23 finite/method wall. -/
def certificate : WallCertificate :=
  { finiteFloor := liminfLower
    asymptoticCandidate := allHorizon
    candidateBelowFinite := liminf_gt_allHorizon
    wallUpper := betaStrictUpper
    candidateBelowWall := betaStrictUpper_gt_allHorizon }

theorem certificate_gap : certificate.asymptoticCandidate < certificate.finiteFloor := by
  exact certificate.candidateBelowFinite

theorem certificate_wall : certificate.asymptoticCandidate < certificate.wallUpper := by
  exact certificate.candidateBelowWall

/-- A deliberately conditional transfer interface: a future all-horizon proof
may instantiate this contract, but the finite constants alone do not do so. -/
def AllHorizonClaim (f : ℕ → ℚ) : Prop :=
  ∀ N : ℕ, (N : ℚ) ≤ f N

theorem allHorizon_claim_is_not_implicit (f : ℕ → ℚ)
    (h : AllHorizonClaim f) : (0 : ℚ) ≤ f 0 := by
  have h0 := h 0
  simpa using h0

end U23WallCore
end GF1Unified
