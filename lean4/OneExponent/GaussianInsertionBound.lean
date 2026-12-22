import OneExponent.GaussianPathLaw
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Filter Set
open scoped ENNReal NNReal
set_option maxHeartbeats 650000

theorem square_root_product_integral_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω→ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ x, 0≤f x) (hg₀ : ∀ x, 0≤g x) :
    (∫ x,sqrt (f x*g x) ∂μ)≤sqrt ((∫ x,f x ∂μ)*(∫ x,g x ∂μ)) := by
  have hfM : MemLp (fun x=>sqrt (f x)) 2 μ :=
    (memLp_two_iff_integrable_sq ((continuous_sqrt.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable)).mpr
      (hf.congr (Eventually.of_forall (fun x=>(sq_sqrt (hf₀ x)).symm)))
  have hgM : MemLp (fun x=>sqrt (g x)) 2 μ :=
    (memLp_two_iff_integrable_sq ((continuous_sqrt.measurable.comp_aemeasurable hg.aemeasurable).aestronglyMeasurable)).mpr
      (hg.congr (Eventually.of_forall (fun x=>(sq_sqrt (hg₀ x)).symm)))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p:=2) (q:=2)
    (by norm_num [Real.holderConjugate_iff])
    (Eventually.of_forall (fun x=>sqrt_nonneg (f x))) (Eventually.of_forall (fun x=>sqrt_nonneg (g x)))
    (by simpa using hfM) (by simpa using hgM)
  simp_rw [←sqrt_mul (hf₀ _),rpow_two,sq_sqrt (hf₀ _),sq_sqrt (hg₀ _),←sqrt_eq_rpow] at h
  rwa [←sqrt_mul (integral_nonneg hf₀)] at h

theorem gaussian_integrated_insertion_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g j : Ω→ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hj : Integrable j μ)
    (hf₀ : ∀ x, 0≤f x) (hg₀ : ∀ x, 0≤g x)
    {D p₀ δ : ℝ} (hD : 0<D) (hp : 1/2<p₀) (hδ : δ<1)
    (hfB : ∀ᵐ x ∂μ, f x≤D*(∫ x,f x ∂μ)^(1-δ))
    (hgB : ∀ᵐ x ∂μ, g x≤D*(∫ x,g x ∂μ)^(1-δ))
    (hjB : ∀ᵐ x ∂μ, j x≤(f x*g x)^p₀) :
    (∫ x,j x ∂μ)≤(D^2)^(p₀-1/2)*
      ((∫ x,f x ∂μ)*(∫ x,g x ∂μ))^(1/2+(1-δ)*(p₀-1/2)) := by
  let P := (∫ x,f x ∂μ)*(∫ x,g x ∂μ)
  let p := p₀-1/2
  let U := (D^2)^p*P^((1-δ)*p)
  have hP : 0≤P := mul_nonneg (integral_nonneg hf₀) (integral_nonneg hg₀)
  have hU : 0≤U := mul_nonneg (rpow_nonneg (sq_nonneg _) _) (rpow_nonneg hP _)
  have hRoot : Integrable (fun x=>sqrt (f x*g x)) μ := by
    have hInt : Integrable (fun x=>(f x+g x)/2) μ := (hf.add hg).div_const 2
    have hM : AEStronglyMeasurable (fun x=>sqrt (f x*g x)) μ :=
      (continuous_sqrt.measurable.comp_aemeasurable (hf.aemeasurable.mul hg.aemeasurable)).aestronglyMeasurable
    apply Integrable.mono hInt hM
    exact Eventually.of_forall (fun x=>by
      have h := (sq_sqrt (mul_nonneg (hf₀ x) (hg₀ x)))
      have hm : 0≤(f x+g x)/2 := by linarith [hf₀ x,hg₀ x]
      have hz : sqrt (f x*g x)≤(f x+g x)/2 := by
        apply le_of_sq_le_sq _ hm
        rw [h]
        nlinarith [sq_nonneg (f x-g x)]
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg hm] using hz)
  have hpoint : ∀ᵐ x ∂μ, j x≤U*sqrt (f x*g x) := by
    filter_upwards [hfB,hgB,hjB] with x ha hb hc
    refine hc.trans ?_
    have hp' : 0≤p := by dsimp [p]; linarith
    have hx : 0≤f x*g x := mul_nonneg (hf₀ x) (hg₀ x)
    have hprod : f x*g x≤D^2*P^(1-δ) := by
      refine (mul_le_mul ha hb (hg₀ x) (mul_nonneg hD.le (rpow_nonneg (integral_nonneg hf₀) _))).trans_eq ?_
      unfold P
      rw [mul_rpow (integral_nonneg hf₀) (integral_nonneg hg₀)]
      ring
    calc
      _ = (f x*g x)^p * sqrt (f x*g x) := by
        rw [sqrt_eq_rpow,←rpow_add' hx (by unfold p; linarith)]
        congr 1; unfold p; ring
      _ ≤ (D^2*P^(1-δ))^p * sqrt (f x*g x) :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow hx hprod hp') (sqrt_nonneg _)
      _ = _ := by
        rw [mul_rpow (sq_nonneg _) (rpow_nonneg hP _),←rpow_mul hP]
  have h := integral_mono_ae hj (hRoot.const_mul U) hpoint
  rw [integral_const_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (square_root_product_integral_bound hf hg hf₀ hg₀) hU).trans_eq ?_)
  change U*sqrt P=_
  unfold U
  rw [mul_assoc,sqrt_eq_rpow,←rpow_add' hP (by dsimp [p]; nlinarith)]
  congr 2
  unfold p
  ring

end OneExponent.GaussianSec3
