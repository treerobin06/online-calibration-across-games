import OneExponent.GaussianPathTailOps
import OneExponent.HeatThreeFifths

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian GaussianSpectral MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Topology ENNReal Classical
set_option maxHeartbeats 1000000

theorem measured_section_meas {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E : Set (ℝ×Ω)} (hE : MeasurableSet E) :
    Measurable (fun x=>μ.real (Prod.mk x ⁻¹' E)) :=
  (measurable_measure_prodMk_left hE).ennreal_toReal

theorem measure_real_probability_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Set Ω) : μ.real S≤1 := by
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one] using
    (ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ S)))

def gaussianDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set (ℝ×Ω)) (hE : MeasurableSet E)
    (hI : IntegrableOn (fun y=>μ.real (Prod.mk y ⁻¹' E)) (Ici 0)) : Heat.Density where
  val := fun y=>μ.real (Prod.mk y ⁻¹' E)
  measurable := measured_section_meas μ hE
  integrable := hI.mono_set Ioi_subset_Ici_self
  nonneg := fun _=>ENNReal.toReal_nonneg
  bound := fun _y _=>measure_real_probability_le_one μ _

theorem closed_open_tail_eq (f : ℝ→ℝ) (t : ℝ) :
    (∫ y in Ici t,f y)=(∫ y in Ioi t,f y) := by
  apply setIntegral_congr_set
  exact Ioi_ae_eq_Ici.symm

theorem section_tail_cont {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set (ℝ×Ω)) (hE : MeasurableSet E)
    (hI : IntegrableOn (fun y=>μ.real (Prod.mk y ⁻¹' E)) (Ici 0)) :
    ContinuousOn (fun t=>∫ y in Ici (max 0 t),μ.real (Prod.mk y ⁻¹' E)) (Ici 0) := by
  apply ContinuousOn.congr (Heat.tail_contOn (gaussianDensity μ E hE hI))
  intro t ht
  dsimp only
  rw [max_eq_right (show 0≤t from ht),closed_open_tail_eq]
  rfl

theorem density_tail_atTop (d : Heat.Density) : Tendsto (Heat.tail d.val) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall (fun t=>ha.trans_le (Heat.tail_nonneg d t))
  · intro b hb
    have hN := (Heat.tail_tendsto_nat_zero d).eventually (gt_mem_nhds hb)
    obtain ⟨N,hN'⟩ := eventually_atTop.mp hN
    filter_upwards [eventually_ge_atTop (N:ℝ)] with t ht
    exact (Heat.tail_nonincreasing d (Nat.cast_nonneg N) ht).trans_lt (hN' N le_rfl)

theorem section_tail_vanish {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set (ℝ×Ω)) (hE : MeasurableSet E)
    (hI : IntegrableOn (fun y=>μ.real (Prod.mk y ⁻¹' E)) (Ici 0)) :
    Tendsto (fun t=>∫ y in Ici (max 0 t),μ.real (Prod.mk y ⁻¹' E)) atTop (𝓝 0) := by
  have h := density_tail_atTop (gaussianDensity μ E hE hI)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [max_eq_right ht,closed_open_tail_eq]
  rfl

theorem gaussian_tail_estimate {n : ℕ} {e : ℝ} (he : 0<e) (he' : e<1/2)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ) :
    let D := exp (((1/δ)-1)*inverseEnergy e/2)
    let p₀ := 1/(1+sin (π*e))
    JPath he.le T i t ≤ (D^2)^(p₀-1/2)*
      (APath he.le T i t*BPath he.le T i t)^(1/2+(1-δ)*(p₀-1/2)) := by
  dsimp only
  let D := exp (((1/δ)-1)*inverseEnergy e/2)
  let p₀ := 1/(1+sin (π*e))
  have dPos : 0<D := exp_pos _
  by_cases hi : 0 < i.val ∧ i.val < n
  · let μ := volume.restrict (Ici (max 0 t))
    have hρ : sin (π*e)<1 := by
      have hx : π*e<π/2 := by nlinarith [pi_pos]
      simpa only [sin_pi_div_two] using strictMonoOn_sin
        (show π*e∈Icc (-(π/2)) (π/2) by constructor <;> nlinarith [pi_pos])
        (show π/2∈Icc (-(π/2)) (π/2) by constructor <;> linarith [pi_pos]) hx
    have hp₀ : 1/2<p₀ := (lt_div_iff₀ (by
      have h := sin_nonneg_of_nonneg_of_le_pi (by positivity : 0≤π*e) (by nlinarith [pi_pos])
      linarith : 0<1+sin (π*e))).mpr (by linarith)
    let f (y : ℝ) := (law n he.le).real (leftEvent T i y)
    let g (y : ℝ) := (law n he.le).real (rightEvent T i y)
    let j (y : ℝ) := (law n he.le).real (leftEvent T i y∩rightEvent T i y)
    have hfB : ∀ᵐ y ∂μ, f y≤D*(∫ v,f v ∂μ)^(1-δ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      exact leftEvent_integrated_height he.le he' T i hi.1 hy hδ hδ' (leftEvent_integrable he.le T i _)
    have hgB : ∀ᵐ y ∂μ, g y≤D*(∫ v,g v ∂μ)^(1-δ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      exact rightEvent_integrated_height he.le he' T i hi.2 hy hδ hδ' (rightEvent_integrable he.le T i _)
    exact gaussian_integrated_insertion_ineq
      (leftEvent_integrable he.le T i _) (rightEvent_integrable he.le T i _) (join_integrable he.le T i _)
      (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg) dPos hp₀ hδ' hfB hgB
      (Eventually.of_forall (fun y=>gaussian_path_join_hc he he' T i hi.1 y))
  · have hJ : JPath he.le T i t=0 := by
      have hEmpty (y : ℝ) : leftEvent T i y∩rightEvent T i y=∅ := by
        apply Set.eq_empty_of_forall_not_mem
        intro x hx
        obtain ⟨j,hji,_⟩ := hx.1
        obtain ⟨k,hik,_⟩ := hx.2
        have hl : j.val < i.val := hji
        have hu : i.val < k.val := hik
        have hn := k.isLt
        exact hi (by omega)
      change (∫ y in Ici (max 0 t),(law n he.le).real (leftEvent T i y∩rightEvent T i y))=0
      simp [hEmpty,Measure.real]
    rw [hJ]
    exact mul_nonneg (rpow_nonneg (sq_nonneg _) _) (rpow_nonneg
      (mul_nonneg (integral_nonneg (fun _=>ENNReal.toReal_nonneg)) (integral_nonneg (fun _=>ENNReal.toReal_nonneg))) _)

end OneExponent.GaussianSec3
