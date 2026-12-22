import OneExponent.GaussianVertical
import OneExponent.GaussianSplitEvents
import OneExponent.GaussianInsertionBound

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian GaussianSpectral MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Topology ENNReal Classical
set_option maxHeartbeats 1100000

def eventTail {n : ℕ} {e : ℝ} (he : 0≤e) (E : Set (ℝ×(Fin n→ℝ))) (t : ℝ) :=
  ∫ y in Ici (max 0 t), (law n he).real (Prod.mk y ⁻¹' E)

def leftFamily {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) : Set (ℝ×(Fin n→ℝ)) :=
  {q | q.2∈leftEvent T i q.1}

def rightFamily {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) : Set (ℝ×(Fin n→ℝ)) :=
  {q | q.2∈rightEvent T i q.1}

def APath {n : ℕ} {e : ℝ} (he : 0≤e) (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ) :=
  eventTail he (leftFamily T i) t

def BPath {n : ℕ} {e : ℝ} (he : 0≤e) (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ) :=
  eventTail he (rightFamily T i) t

def JPath {n : ℕ} {e : ℝ} (he : 0≤e) (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ) :=
  eventTail he (leftFamily T i ∩ rightFamily T i) t

def liftedTail {n : ℕ} (E : Set (ℝ×(Fin n→ℝ))) (i : Fin (n+1)) (t : ℝ) :
    Set ((Fin n→ℝ)×ℝ) :=
  {q | 0<pathY q.1 q.2 i ∧ t≤pathY q.1 q.2 i ∧ (pathY q.1 q.2 i,q.1)∈E}

theorem tail_lift {n : ℕ} {e : ℝ} (he : 0≤e) (E : Set (ℝ×(Fin n→ℝ)))
    (hE : MeasurableSet E) (i : Fin (n+1)) (t : ℝ)
    (hI : IntegrableOn (fun y=>(law n he).real (Prod.mk y ⁻¹' E)) (Ici (max 0 t))) :
    MeasurableSet (liftedTail E i t) ∧
      Integrable (eventFn (liftedTail E i t)) (pathMeasure he) ∧
      (∫ q,eventFn (liftedTail E i t) q ∂pathMeasure he)=eventTail he E t := by
  let F : Set ((Fin n→ℝ)×ℝ) := {q | 0<q.2 ∧ t≤q.2 ∧ (q.2,q.1)∈E}
  obtain ⟨hm,hInt,hEq⟩ := vertical_event_strict_origin (μ:=law n he) E hE hI
  let tr := verticalTranslate (partialSum n i.val)
  have hTr : MeasurePreserving tr (pathMeasure he) (pathMeasure he) :=
    verticalTranslate_preserving (partialSum n i.val) (dot_measurable _)
  have hFE : (eventFn F) ∘ tr = eventFn (liftedTail E i t) := by
    funext q
    rfl
  have hL : tr ⁻¹' F=liftedTail E i t := rfl
  rw [←hL]
  refine ⟨hTr.measurable hm,hFE ▸ (hTr.integrable_comp (eventFn_meas hm).aestronglyMeasurable).mpr hInt,?_⟩
  rw [←hL] at hFE
  rw [←hFE]
  have h := integral_map (μ:=pathMeasure he) hTr.measurable.aemeasurable (eventFn_meas hm).aestronglyMeasurable
  rw [hTr.map_eq] at h
  exact h.symm.trans hEq

theorem left_lift {n : ℕ} {e : ℝ} (he : 0≤e) (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ) :
    MeasurableSet (liftedTail (leftFamily T i) i t) ∧
      Integrable (eventFn (liftedTail (leftFamily T i) i t)) (pathMeasure he) ∧
      (∫ q,eventFn (liftedTail (leftFamily T i) i t) q ∂pathMeasure he)=APath he T i t :=
  tail_lift he _ (leftEvent_joint_measurable T i) i t (leftEvent_integrable he T i _)

theorem right_lift {n : ℕ} {e : ℝ} (he : 0≤e) (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ) :
    MeasurableSet (liftedTail (rightFamily T i) i t) ∧
      Integrable (eventFn (liftedTail (rightFamily T i) i t)) (pathMeasure he) ∧
      (∫ q,eventFn (liftedTail (rightFamily T i) i t) q ∂pathMeasure he)=BPath he T i t :=
  tail_lift he _ (rightEvent_joint_measurable T i) i t (rightEvent_integrable he T i _)

theorem join_integrable {n : ℕ} {e : ℝ} (he : 0≤e) (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ) :
    IntegrableOn (fun y=>(law n he).real (leftEvent T i y∩rightEvent T i y)) (Ici t) :=
  section_prob_integrable_of_range (law n he) _
    ((leftEvent_joint_measurable T i).inter (rightEvent_joint_measurable T i)) _
    (pathRange_measurable n) (pathRange_integrable he) t (fun y x h=>leftEvent_range T i y x h.1)

theorem join_lift {n : ℕ} {e : ℝ} (he : 0≤e) (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ) :
    MeasurableSet (liftedTail (leftFamily T i∩rightFamily T i) i t) ∧
      Integrable (eventFn (liftedTail (leftFamily T i∩rightFamily T i) i t)) (pathMeasure he) ∧
      (∫ q,eventFn (liftedTail (leftFamily T i∩rightFamily T i) i t) q ∂pathMeasure he)=JPath he T i t :=
  tail_lift he _ ((leftEvent_joint_measurable T i).inter (rightEvent_joint_measurable T i)) i t (join_integrable he T i _)

theorem leftEvent_threshold_congr {n : ℕ} {T U : Threshold (n+1)} {i : Fin (n+1)} (y : ℝ)
    (h : ∀ j < i,T j=U j) : leftEvent T i y=leftEvent U i y := by
  ext x
  simp only [leftEvent,Set.mem_setOf_eq]
  constructor <;> rintro ⟨j,hj,h₀,hP⟩
  · exact ⟨j,hj,h₀,fun k hjk hki=>by simpa only [h k hki] using hP k hjk hki⟩
  · exact ⟨j,hj,h₀,fun k hjk hki=>by simpa only [h k hki] using hP k hjk hki⟩

theorem rightEvent_threshold_congr {n : ℕ} {T U : Threshold (n+1)} {i : Fin (n+1)} (y : ℝ)
    (h : ∀ j, i < j → T j=U j) : rightEvent T i y=rightEvent U i y := by
  ext x
  simp only [rightEvent,Set.mem_setOf_eq]
  constructor <;> rintro ⟨j,hj,h₀,hP⟩
  · exact ⟨j,hj,h₀,fun k hik hkj=>by simpa only [h k hik] using hP k hik hkj⟩
  · exact ⟨j,hj,h₀,fun k hik hkj=>by simpa only [h k hik] using hP k hik hkj⟩

theorem startEvent_subset_lift {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) :
    startEvent i ⊆ liftedTail (leftFamily T i) i 0 := by
  intro q h
  obtain ⟨h0,j,hj,hj0⟩ := h
  have hji : j < i := by change j.val < i.val; omega
  refine ⟨h0,h0.le,?_⟩
  change q.1∈leftEvent T i (pathY q.1 q.2 i)
  refine ⟨j,hji,by simpa only [centered_at_height] using hj0,fun k hjk hki=>?_⟩
  have h₁ : j.val < k.val := hjk
  have h₂ : k.val < i.val := hki
  omega

theorem endEvent_subset_lift {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) :
    endEvent i ⊆ liftedTail (rightFamily T i) i 0 := by
  intro q h
  obtain ⟨h0,j,hj,hj0⟩ := h
  have hji : i < j := by change i.val < j.val; omega
  refine ⟨h0,h0.le,?_⟩
  change q.1∈rightEvent T i (pathY q.1 q.2 i)
  refine ⟨j,hji,by simpa only [centered_at_height] using hj0,fun k hik hkj=>?_⟩
  have h₁ : i.val < k.val := hik
  have h₂ : k.val < j.val := hkj
  omega

theorem eventFn_mono {Ω : Type*} {E F : Set Ω} (h : E ⊆ F) (x : Ω) :
    eventFn E x≤eventFn F x := by
  by_cases he : x∈E
  · simp [eventFn,he,h he]
  · exact (by simpa [eventFn,he] using (eventFn_bounds F x).1)

theorem APath_lower {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (T : Threshold (n+1)) (i : Fin (n+1)) (hi : 0 < i.val) :
    crossingCash e≤APath he T i 0 := by
  obtain ⟨hI,hEq⟩ := startEvent_cash he he' hi
  obtain ⟨_,hI',hEq'⟩ := left_lift he T i 0
  rw [←hEq,←hEq']
  exact integral_mono hI hI' (eventFn_mono (startEvent_subset_lift T i))

theorem BPath_lower {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (T : Threshold (n+1)) (i : Fin (n+1)) (hi : i.val < n) :
    crossingCash e≤BPath he T i 0 := by
  obtain ⟨hI,hEq⟩ := endEvent_cash he he' hi
  obtain ⟨_,hI',hEq'⟩ := right_lift he T i 0
  rw [←hEq,←hEq']
  exact integral_mono hI hI' (eventFn_mono (endEvent_subset_lift T i))

end OneExponent.GaussianSec3
