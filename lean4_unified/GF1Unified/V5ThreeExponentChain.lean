import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

namespace GF1Unified
namespace V5ThreeExponentChain

/-! Exact rational verification of the GF1 v5 three-exponent strict separation
chain (binary < 1D interior slice < full K=3 simplex), v5.4 K=3 r=3/2 world
record, and K=5 upper bound. -/

/-- Binary calibration lower bound. -/
def binLB : ℚ := 24216785303321 / 41731742120121

/-- Binary calibration upper bound. -/
def binUB : ℚ := 1436009 / 2436009

/-- Noarov et al. binary upper bound 200 / 329. -/
def noarovUB : ℚ := 200 / 329

/-- Zou et al. binary upper bound 3000 / 4703. -/
def zouUB : ℚ := 3000 / 4703

/-- 1D interior slice lower bound 81 / 127. -/
def sliceLB : ℚ := 81 / 127

/-- 1D interior slice upper bound 9 / 14. -/
def sliceUB : ℚ := 9 / 14

/-- Full K=3 simplex lower bound 649127 / 1000000. -/
def k3LB : ℚ := 649127 / 1000000

/-- Full K=3 simplex liminf lower bound 1622818057 / 2500000000. -/
def k3LB_liminf : ℚ := 1622818057 / 2500000000

/-- Full K=3 simplex upper bound 24061 / 34061. -/
def k3UB : ℚ := 24061 / 34061

/-- K=3 r=3/2 lower bound 970891 / 1901817. -/
def k3r32LB : ℚ := 970891 / 1901817

/-- New v5.4 K=3 r=3/2 upper bound 5734 / 10101. -/
def k3r32UB_v54 : ℚ := 5734 / 10101

/-- Pure-play K=3 r=3/2 upper bound 5677 / 10000. -/
def k3r32UB_pure : ℚ := 5677 / 10000

/-- Prior v3 K=3 r=3/2 upper bound 46 / 81. -/
def k3r32UB_v3 : ℚ := 46 / 81

/-- K=5 upper bound 812499974817 / 1000000000000. -/
def k5UB : ℚ := 812499974817 / 1000000000000

theorem binary_lb_lt_ub : binLB < binUB := by
  unfold binLB binUB
  norm_num

theorem binary_width_lt : binUB - binLB < 92 / 10000 := by
  unfold binLB binUB
  norm_num

theorem binary_ub_lt_59_100 : binUB < 59 / 100 := by
  unfold binUB
  norm_num

theorem binary_ub_lt_three_fifths : binUB < 3 / 5 := by
  unfold binUB
  norm_num

theorem binary_ub_beats_noarov : binUB < noarovUB := by
  unfold binUB noarovUB
  norm_num

theorem binary_ub_beats_zou : binUB < zouUB := by
  unfold binUB zouUB
  norm_num

theorem binary_ub_lt_slice_lb : binUB < sliceLB := by
  unfold binUB sliceLB
  norm_num

theorem slice_lb_gt_6289_10000 : (6289 : ℚ) / 10000 < sliceLB := by
  unfold sliceLB
  norm_num

theorem slice_lb_lt_ub : sliceLB < sliceUB := by
  unfold sliceLB sliceUB
  norm_num

theorem slice_width_exact : sliceUB - sliceLB = 9 / 1778 := by
  unfold sliceLB sliceUB
  norm_num

theorem slice_width_lt : sliceUB - sliceLB < 51 / 10000 := by
  unfold sliceLB sliceUB
  norm_num

theorem slice_ub_lt_k3_lb : sliceUB < k3LB := by
  unfold sliceUB k3LB
  norm_num

theorem k3_lb_lt_liminf : k3LB < k3LB_liminf := by
  unfold k3LB k3LB_liminf
  norm_num

theorem k3_liminf_lt_ub : k3LB_liminf < k3UB := by
  unfold k3LB_liminf k3UB
  norm_num

theorem k3_full_dim_advantage_exact : k3LB - sliceUB = 43889 / 7000000 := by
  unfold k3LB sliceUB
  norm_num

theorem k3_full_dim_advantage_gt : (626 : ℚ) / 100000 < k3LB - sliceUB := by
  unfold k3LB sliceUB
  norm_num

theorem k3_width_lt : k3UB - k3LB < 58 / 1000 := by
  unfold k3UB k3LB
  norm_num

/-- Full three-exponent strict separation chain over ℚ. -/
theorem full_three_exponent_strict_chain :
    binLB < binUB ∧
    binUB < sliceLB ∧
    sliceLB < sliceUB ∧
    sliceUB < k3LB ∧
    k3LB < k3UB := by
  refine ⟨binary_lb_lt_ub, binary_ub_lt_slice_lb, slice_lb_lt_ub,
    slice_ub_lt_k3_lb, ?_⟩
  exact lt_trans k3_lb_lt_liminf k3_liminf_lt_ub

/-- New v5.4 K=3 r=3/2 world record strict chain over ℚ. -/
theorem k3_r32_v54_record_chain :
    (1 : ℚ) / 2 < k3r32LB ∧
    k3r32LB < k3r32UB_v54 ∧
    k3r32UB_v54 < k3r32UB_pure ∧
    k3r32UB_pure < k3r32UB_v3 := by
  unfold k3r32LB k3r32UB_v54 k3r32UB_pure k3r32UB_v3
  norm_num

/-- K=5 upper bound strictly below 13/16. -/
theorem k5_ub_lt_13_16 : k5UB < 13 / 16 := by
  unfold k5UB
  norm_num

end V5ThreeExponentChain
end GF1Unified
