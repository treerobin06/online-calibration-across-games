import OneExponent.GaussianCutMass
import OneExponent.GaussianFreePotential
import OneExponent.GaussianTailIneq
import OneExponent.UpperTransferComplete
import OneExponent.MulticlassSeparation

noncomputable section
namespace OneExponent
namespace GaussianSec3
open Gaussian GaussianSpectral MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Topology ENNReal Classical
set_option maxHeartbeats 1450000

def gaussianPathIngredients (n : ℕ) (hn : 1≤n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    PathIngredients (n+1) := by
  let e := εG
  have he : 0<e := epsilonG_range.1
  have he' : e<1/2 := epsilonG_range.2
  let D := exp (((1/δ)-1)*inverseEnergy e/2)
  let p := 1/2+(1-δ)*(pG-1/2)
  have hp : 1/2<p := by
    dsimp [p]
    linarith [mul_pos (sub_pos.mpr hδ') (sub_pos.mpr pG_range.1)]
  have hp' : p≤1 := by
    dsimp [p]
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr pG_range.1.le),pG_range.2]
  refine {
    P := pathPotential he.le
    A := APath he.le
    B := BPath he.le
    J := JPath he.le
    c := crossingCash e
    C₀ := (D^2)^(pG-1/2)
    p := p
    hc := crossingCash_positive he.le he'
    hC := rpow_nonneg (sq_nonneg D) _
    hp := hp
    hp1 := hp'
    monoP := fun h=>pathPotential_mono he.le he' h
    localA := fun h=>APath_local he.le h
    localB := fun h=>BPath_local he.le h
    putP := fun h=>pathPotential_put he.le he' h
    posA := fun _ _ _=>integral_nonneg (fun _=>ENNReal.toReal_nonneg)
    posB := fun _ _ _=>integral_nonneg (fun _=>ENNReal.toReal_nonneg)
    start := ?_
    cont := ?_
    vanish := ?_
    estimate := fun T i t _ _=>gaussian_tail_estimate he he' hδ hδ' T i t
    cut := path_cut_payment hn he.le he'
  }
  · intro T i hi hi'
    have hN : i.val < n := by omega
    have hA := APath_lower he.le he' T i hi
    have hB := BPath_lower he.le he' T i hN
    rw [pow_two]
    exact mul_le_mul hA hB (crossingCash_positive he.le he').le
      (integral_nonneg (fun _=>ENNReal.toReal_nonneg))
  · intro T i
    exact (section_tail_cont (law n he.le) _ (leftEvent_joint_measurable T i)
      (leftEvent_integrable he.le T i 0)).mul
      (section_tail_cont (law n he.le) _ (rightEvent_joint_measurable T i)
      (rightEvent_integrable he.le T i 0))
  · intro T i
    simpa only [zero_mul] using (section_tail_vanish (law n he.le) _ (leftEvent_joint_measurable T i)
      (leftEvent_integrable he.le T i 0)).mul
      (section_tail_vanish (law n he.le) _ (rightEvent_joint_measurable T i)
      (rightEvent_integrable he.le T i 0))

def pathFamily (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1) (n : ℕ) (hn : 3≤n) :
    PathIngredients n := by
  cases n with
  | zero => omega
  | succ k => exact gaussianPathIngredients k (by omega) hδ hδ'

theorem pathFamily_bounds {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (n : ℕ) (hn : 3≤n) :
    let e := εG
    let D := exp (((1/δ)-1)*inverseEnergy e/2)
    let p := 1/2+(1-δ)*(pG-1/2)
    let K := 5*sqrt (windowConst e)
    (pathFamily δ hδ hδ' n hn).p=p ∧
      crossingCash e≤(pathFamily δ hδ hδ' n hn).c ∧
      (pathFamily δ hδ hδ' n hn).C₀≤(D^2)^(pG-1/2) ∧
      (pathFamily δ hδ hδ' n hn).P (fun _=>⊤)≤K*(n:ℝ)^(1/2-e)*sqrt (log (2*(n:ℝ))) := by
  cases n with
  | zero => omega
  | succ k =>
    dsimp only
    have hk : 1≤k := by omega
    refine ⟨rfl,le_rfl,le_rfl,?_⟩
    change pathPotential epsilonG_range.1.le (fun _ : Fin (k+1)=>⊤)≤_
    exact (free_pathPotential_le_range hk epsilonG_range.1.le epsilonG_range.2).trans
      (gaussian_path_range_bound hk epsilonG_range.1.le epsilonG_range.2)

end GaussianSec3

open Gaussian GaussianSec3 Filter
open scoped Topology

theorem gaussian_pass_unconditional : Pass (442061/1000000) := by
  obtain ⟨δ,hδ,hopt⟩ := delta_slack
  have h := gaussian_of_ingredients_target hopt.1 hopt.2.2.le
    (crossingCash_positive epsilonG_range.1.le epsilonG_range.2)
    (Real.rpow_nonneg (sq_nonneg _) _)
    (mul_nonneg (by norm_num : 0≤(5:ℝ)) (Real.sqrt_nonneg (windowConst εG)))
    (pathFamily δ hδ.1 hδ.2) (pathFamily_bounds hδ.1 hδ.2)
  simpa only [sG_hi] using h

theorem gaussian_upper_bound_unconditional : UpperBound (442061/1000000) :=
  upper_transfer_from_pass (by constructor <;> norm_num) gaussian_pass_unconditional

theorem gaussian_g_lt_59051 : g_of_s_real sStar<59051/100000 :=
  star_bound_of_pass gaussian_pass_unconditional

theorem gaussian_g_lt_three_fifths : g_of_s_real sStar<3/5 :=
  gaussian_g_lt_59051.trans (by norm_num)

theorem binary_vs_ternary_separation_gaussian :
    (fun T : ℕ=>V T) =o[atTop] (fun T : ℕ=>Multiclass.F3 T) := by
  apply Multiclass.binary_vs_ternary_separation (upper_transfer_from_pass star_mem star_pass)
  exact gaussian_g_lt_59051.le.trans (by norm_num)

end OneExponent
