import OneExponent.RationalBounds
open OneExponent
example : g_lo > (58 : ℚ) / 100 := by
  norm_num [g_lo, g_of_s, s_lo]
