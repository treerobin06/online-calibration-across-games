import Mathlib

namespace OneExponent

/-- Exact target from the cold OU certificate. -/
noncomputable def gamma0_0580276 : ℝ := 46422081 / 80000000

/-- Outward endpoints for the certified energy and detected-rate intervals. -/
noncomputable def energy_upper_0580276 : ℝ := 6474245638 / 1000000000000

noncomputable def detected_lower_0580276 : ℝ := 426069575978 / 1000000000000

noncomputable def detected_upper_0580276 : ℝ := 426069575979 / 1000000000000

/-- Conservative lower endpoint obtained from the comparison residual. -/
noncomputable def lower_endpoint_0580276 : ℝ := 18133625391 / 31250000000

lemma gamma0_half_0580276 : (1 / 2 : ℝ) < gamma0_0580276 := by
  norm_num [gamma0_0580276]

lemma slope_nonneg_0580276 : 0 ≤ 7 - 2 * detected_upper_0580276 := by
  norm_num [detected_upper_0580276]

lemma residual_0580276 :
    0 < 4 - 7 * gamma0_0580276 - energy_upper_0580276 +
      (2 * gamma0_0580276 - 1) * detected_lower_0580276 := by
  norm_num [gamma0_0580276, energy_upper_0580276, detected_lower_0580276]

lemma lower_endpoint_formula_0580276 :
    lower_endpoint_0580276 ≤
      (4 - energy_upper_0580276 - detected_lower_0580276) /
        (7 - 2 * detected_lower_0580276) := by
  norm_num [lower_endpoint_0580276, energy_upper_0580276, detected_lower_0580276]

lemma lower_endpoint_gt_target_0580276 :
    gamma0_0580276 < lower_endpoint_0580276 := by
  norm_num [gamma0_0580276, lower_endpoint_0580276]

lemma residual_exact_0580276 :
    4 - 7 * gamma0_0580276 - energy_upper_0580276 +
      (2 * gamma0_0580276 - 1) * detected_lower_0580276 =
      (1523185109 : ℝ) / 20000000000000000000 := by
  norm_num [gamma0_0580276, energy_upper_0580276, detected_lower_0580276]

end OneExponent
