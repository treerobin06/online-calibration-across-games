import OneExponent.OUCertificate
import OneExponent.TSRWContinuumBridge

namespace OneExponent

/--
The exact finite OU certificate forces the strict target lower bound whenever
an external TSRW-to-continuum bridge supplies its comparison inequality and
its audited interval endpoints.  All arithmetic in this theorem is in the
Lean kernel; the bridge itself is an explicit hypothesis, not an added postulate.
-/
theorem v2_lower_ou_0580276
    (gamma : ℝ)
    (bridge : TSRWContinuumBridge gamma)
    (henergy : bridge.energy ≤ energy_upper_0580276)
    (hdetected_lo : detected_lower_0580276 ≤ bridge.detectedRate)
    (hdetected_hi : bridge.detectedRate ≤ detected_upper_0580276)
    (hg_half : (1 / 2 : ℝ) < gamma) :
    gamma0_0580276 < gamma := by
  by_contra hnot
  have hg : gamma ≤ gamma0_0580276 := le_of_not_gt hnot
  have hgamma_nonneg : 0 < 2 * gamma - 1 := by
    nlinarith [hg_half]
  have hB_slope : 0 ≤ 7 - 2 * bridge.detectedRate := by
    nlinarith [slope_nonneg_0580276, hdetected_hi]
  have hgamma_drop : 0 ≤ (gamma0_0580276 - gamma) *
      (7 - 2 * bridge.detectedRate) := by
    exact mul_nonneg (by linarith) hB_slope
  have hB_gain : 0 ≤ (2 * gamma0_0580276 - 1) *
      (bridge.detectedRate - detected_lower_0580276) := by
    exact mul_nonneg (by norm_num [gamma0_0580276]) (by linarith)
  have henergy_gap : 0 ≤ energy_upper_0580276 - bridge.energy := by
    linarith
  have hmaster : 4 - 7 * gamma - bridge.energy +
      (2 * gamma - 1) * bridge.detectedRate ≤ 0 := by
    nlinarith [bridge.comparison]
  have hres := residual_0580276
  nlinarith [hgamma_drop, hB_gain, henergy_gap, hmaster, hres, hgamma_nonneg]

/--
The bridge-oriented form exposes the exact scope: the OU arithmetic is
certified, while the continuum bridge remains a premise supplied by an
external mathematical development.
-/
theorem v2_lower_ou_0580276_of_bridge
    (gamma : ℝ)
    (bridge : TSRWContinuumBridge gamma)
    (henergy : bridge.energy ≤ energy_upper_0580276)
    (hdetected_lo : detected_lower_0580276 ≤ bridge.detectedRate)
    (hdetected_hi : bridge.detectedRate ≤ detected_upper_0580276)
    (hg_half : (1 / 2 : ℝ) < gamma) :
    gamma0_0580276 < gamma := by
  exact v2_lower_ou_0580276 gamma bridge henergy hdetected_lo hdetected_hi hg_half

end OneExponent
