import OneExponent.GaussianBand
import OneExponent.GaussianEventTails

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Topology ENNReal Classical
set_option maxHeartbeats 1100000

def verticalTranslate {Ω : Type*} (f : Ω→ℝ) (q : Ω×ℝ) : Ω×ℝ :=
  (q.1,q.2+f q.1)

theorem verticalTranslate_preserving {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] (f : Ω→ℝ) (hf : Measurable f) :
    MeasurePreserving (verticalTranslate f) (μ.prod volume) (μ.prod volume) := by
  have hm : Measurable (verticalTranslate f) :=
    measurable_fst.prodMk (measurable_snd.add (hf.comp measurable_fst))
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro x
  have hx : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  have hh : MeasurePreserving (fun z : ℝ=>z+f x) volume volume := measurePreserving_add_right volume (f x)
  simpa only [Set.preimage_preimage,Function.comp_def,verticalTranslate] using hh.measure_preimage hx.nullMeasurableSet

theorem vertical_event_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E : Set (ℝ×Ω)) (hE : MeasurableSet E) {t : ℝ}
    (hI : IntegrableOn (fun y=>μ.real (Prod.mk y ⁻¹' E)) (Ici t)) :
    let F : Set (Ω×ℝ) := {q | t≤q.2 ∧ (q.2,q.1)∈E}
    MeasurableSet F ∧ Integrable (eventFn F) (μ.prod volume) ∧
      (∫ q,eventFn F q ∂μ.prod volume)=∫ y in Ici t,μ.real (Prod.mk y ⁻¹' E) := by
  let F : Set (Ω×ℝ) := {q | t≤q.2 ∧ (q.2,q.1)∈E}
  have hm : MeasurableSet F :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_swap_iff.mpr hE)
  have hES : MeasurableSet {p : ℝ×Ω | t≤p.1 ∧ p∈E} :=
    (measurableSet_le measurable_const measurable_fst).inter hE
  have hMass : μ.prod volume F = ∫⁻ y in Ici t,μ (Prod.mk y ⁻¹' E) := by
    rw [←Measure.prod_swap,Measure.map_apply measurable_swap hm]
    have hs : Prod.swap ⁻¹' F={p : ℝ×Ω | t≤p.1 ∧ p∈E} := rfl
    rw [hs,Measure.prod_apply hES,←lintegral_indicator measurableSet_Ici]
    apply lintegral_congr
    intro y
    by_cases hy : t≤y
    · have hEq : (Prod.mk y ⁻¹' {p : ℝ×Ω | t≤p.1 ∧ p∈E})=(Prod.mk y ⁻¹' E) := by
        ext x; simp [hy]
      simp [hEq,hy]
    · have hEq : (Prod.mk y ⁻¹' {p : ℝ×Ω | t≤p.1 ∧ p∈E})=∅ := by
        ext x; simp [hy]
      simp [hEq,hy]
  have hFinite : μ.prod volume F<∞ := by
    rw [hMass]
    have hF := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _=>ENNReal.toReal_nonneg))).mp hI.hasFiniteIntegral
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hF
  refine ⟨hm,(integrable_indicator_iff hm).mpr (integrableOn_const.mpr (Or.inr hFinite)),?_⟩
  rw [integral_eventFn _ hm,Measure.real,hMass]
  have hEq := integral_eq_lintegral_of_nonneg_ae
    (μ:=volume.restrict (Ici t)) (f:=fun y=>(μ (Prod.mk y ⁻¹' E)).toReal)
    (Eventually.of_forall (fun _=>ENNReal.toReal_nonneg)) hI.aestronglyMeasurable
  rw [show (∫ y in Ici t,μ.real (Prod.mk y ⁻¹' E)) =
    (∫ y in Ici t,(μ (Prod.mk y ⁻¹' E)).toReal) from rfl,hEq]
  congr 1
  apply lintegral_congr
  exact fun _=>(ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

theorem vertical_event_strict_origin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (E : Set (ℝ×Ω)) (hE : MeasurableSet E) {t : ℝ}
    (hI : IntegrableOn (fun y=>μ.real (Prod.mk y ⁻¹' E)) (Ici (max 0 t))) :
    let F : Set (Ω×ℝ) := {q | 0<q.2 ∧ t≤q.2 ∧ (q.2,q.1)∈E}
    MeasurableSet F ∧ Integrable (eventFn F) (μ.prod volume) ∧
      (∫ q,eventFn F q ∂μ.prod volume)=∫ y in Ici (max 0 t),μ.real (Prod.mk y ⁻¹' E) := by
  let F : Set (Ω×ℝ) := {q | 0<q.2 ∧ t≤q.2 ∧ (q.2,q.1)∈E}
  let G : Set (Ω×ℝ) := {q | max 0 t≤q.2 ∧ (q.2,q.1)∈E}
  have hm : MeasurableSet F := (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_swap_iff.mpr hE))
  have h0 : ∀ᵐ q ∂(μ.prod (volume : Measure ℝ)), q.2≠0 := by
    have heq : {q : Ω×ℝ | ¬q.2≠0} = Set.univ×ˢ({0} : Set ℝ) := by ext q; simp
    rw [ae_iff,heq,Measure.prod_prod,measure_singleton,mul_zero]
  have hFG : eventFn F =ᵐ[μ.prod volume] eventFn G := by
    filter_upwards [h0] with q hq
    have heq : q∈F ↔ q∈G := by
      change (0<q.2 ∧ t≤q.2 ∧ (q.2,q.1)∈E) ↔ max 0 t≤q.2 ∧ (q.2,q.1)∈E
      simp only [max_le_iff]
      exact ⟨fun h=>⟨⟨h.1.le,h.2.1⟩,h.2.2⟩,fun h=>⟨lt_of_le_of_ne h.1.1 (Ne.symm hq),h.1.2,h.2⟩⟩
    by_cases hq' : q∈F
    · simp [eventFn,hq',heq.mp hq']
    · have hn : q∉G := fun h=>hq' (heq.mpr h)
      simp [eventFn,hq',hn]
  obtain ⟨_,hInt,hEq⟩ := vertical_event_prob E hE hI
  exact ⟨hm,hInt.congr hFG.symm,(integral_congr_ae hFG).trans hEq⟩

end OneExponent.GaussianSec3
