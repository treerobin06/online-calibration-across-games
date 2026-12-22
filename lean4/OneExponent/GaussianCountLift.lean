import OneExponent.GaussianCountMass
import OneExponent.GaussianPathTailOps

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Topology ENNReal Classical
set_option maxHeartbeats 1000000

theorem cnt_one_at {m : ℕ} (Y : Fin m→ℝ) (i : Fin m) (Q : Gaussian.Interval m→Prop)
    (hQ : ∀ r,Q r→inside r i) :
    cnt Y Q=(if ∃ r,IsRun Y r∧ Q r then 1 else 0) := by
  rw [cnt_expand]
  by_cases h : ∃ r,IsRun Y r∧Q r
  · rw [if_pos h]
    obtain ⟨r,hr,hQ'⟩ := h
    rw [Finset.sum_eq_single r]
    · simp [hr,hQ']
    · intro u _ hu
      have hF : ¬(IsRun Y u ∧ Q u) := by
        rintro ⟨hR,hq⟩
        exact hu (run_unique_at hR hr (hQ _ hq) (hQ _ hQ'))
      simp [hF]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro u _
    have hF : ¬(IsRun Y u∧Q u) := fun hR=>h ⟨u,hR⟩
    simp [hF]

theorem join_run_event {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ)
    (hf : T i=⊤) (q : (Fin n→ℝ)×ℝ) :
    (↑(cnt (pathY q.1 q.2)
      (fun r=>inside r i ∧ t≤pathY q.1 q.2 i ∧ EL (pathY q.1 q.2) T r i ∧ ER (pathY q.1 q.2) T r i)) : ℝ)
      =eventFn (liftedTail (leftFamily T i∩rightFamily T i) i t) q := by
  have hQ (r : Gaussian.Interval (n+1)) :
      (inside r i ∧ t≤pathY q.1 q.2 i ∧ EL (pathY q.1 q.2) T r i ∧ ER (pathY q.1 q.2) T r i) →
        inside r i := fun h=>h.1
  rw [cnt_one_at _ i _ hQ]
  have he : (∃ r, IsRun (pathY q.1 q.2) r ∧ inside r i ∧ t≤pathY q.1 q.2 i ∧
      EL (pathY q.1 q.2) T r i ∧ ER (pathY q.1 q.2) T r i) ↔
      q∈liftedTail (leftFamily T i∩rightFamily T i) i t := by
    constructor
    · rintro ⟨r,hr,hi,ht,hL,hR⟩
      exact ⟨hr.2.1 _ hi,ht,⟨(leftEvent_iff_EL T q.1 q.2 hr hi hf).mpr hL,
        (rightEvent_iff_ER T q.1 q.2 hr hi hf).mpr hR⟩⟩
    · rintro ⟨hy,ht,hL,hR⟩
      obtain ⟨r,hr,hi⟩ := run_exists_at _ i hy
      exact ⟨r,hr,hi,ht,(leftEvent_iff_EL T q.1 q.2 hr hi hf).mp hL,
        (rightEvent_iff_ER T q.1 q.2 hr hi hf).mp hR⟩
  by_cases h : q∈liftedTail (leftFamily T i∩rightFamily T i) i t
  · rw [if_pos (he.mpr h)]; simp [eventFn,h]
  · rw [if_neg (mt he.mp h)]; simp [eventFn,h]

theorem first_run_event {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ)
    (hf : T i=⊤) (q : (Fin n→ℝ)×ℝ) :
    (↑(cnt (pathY q.1 q.2) (fun r=>firstAt (pathY q.1 q.2) (Function.update T i (t : WithTop ℝ)) r i)) : ℝ)
      =eventFn (liftedTail (leftFamily T i) i t) q := by
  simp_rw [new_first hf]
  rw [cnt_one_at _ i _ (fun _ h=>h.1)]
  have he : (∃ r, IsRun (pathY q.1 q.2) r ∧ inside r i ∧ t≤pathY q.1 q.2 i ∧ EL (pathY q.1 q.2) T r i) ↔
      q∈liftedTail (leftFamily T i) i t := by
    constructor
    · rintro ⟨r,hr,hi,ht,hL⟩
      exact ⟨hr.2.1 _ hi,ht,(leftEvent_iff_EL T q.1 q.2 hr hi hf).mpr hL⟩
    · rintro ⟨hy,ht,hL⟩
      obtain ⟨r,hr,hi⟩ := run_exists_at _ i hy
      exact ⟨r,hr,hi,ht,(leftEvent_iff_EL T q.1 q.2 hr hi hf).mp hL⟩
  by_cases h : q∈liftedTail (leftFamily T i) i t
  · rw [if_pos (he.mpr h)]; simp [eventFn,h]
  · rw [if_neg (mt he.mp h)]; simp [eventFn,h]

theorem last_run_event {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) (t : ℝ)
    (hf : T i=⊤) (q : (Fin n→ℝ)×ℝ) :
    (↑(cnt (pathY q.1 q.2) (fun r=>lastAt (pathY q.1 q.2) (Function.update T i (t : WithTop ℝ)) r i)) : ℝ)
      =eventFn (liftedTail (rightFamily T i) i t) q := by
  simp_rw [new_last hf]
  rw [cnt_one_at _ i _ (fun _ h=>h.1)]
  have he : (∃ r, IsRun (pathY q.1 q.2) r ∧ inside r i ∧ t≤pathY q.1 q.2 i ∧ ER (pathY q.1 q.2) T r i) ↔
      q∈liftedTail (rightFamily T i) i t := by
    constructor
    · rintro ⟨r,hr,hi,ht,hL⟩
      exact ⟨hr.2.1 _ hi,ht,(rightEvent_iff_ER T q.1 q.2 hr hi hf).mpr hL⟩
    · rintro ⟨hy,ht,hL⟩
      obtain ⟨r,hr,hi⟩ := run_exists_at _ i hy
      exact ⟨r,hr,hi,ht,(rightEvent_iff_ER T q.1 q.2 hr hi hf).mp hL⟩
  by_cases h : q∈liftedTail (rightFamily T i) i t
  · rw [if_pos (he.mpr h)]; simp [eventFn,h]
  · rw [if_neg (mt he.mp h)]; simp [eventFn,h]

theorem APath_local {n : ℕ} {e : ℝ} (he : 0≤e) {T U : Threshold (n+1)}
    {i : Fin (n+1)} {t : ℝ} (h : ∀ j < i,T j=U j) : APath he T i t=APath he U i t := by
  have hEq : leftFamily T i=leftFamily U i := by
    ext q
    change q.2∈leftEvent T i q.1 ↔ q.2∈leftEvent U i q.1
    rw [leftEvent_threshold_congr q.1 h]
  simp [APath,hEq]

theorem BPath_local {n : ℕ} {e : ℝ} (he : 0≤e) {T U : Threshold (n+1)}
    {i : Fin (n+1)} {t : ℝ} (h : ∀ j,i < j → T j=U j) : BPath he T i t=BPath he U i t := by
  have hEq : rightFamily T i=rightFamily U i := by
    ext q
    change q.2∈rightEvent T i q.1 ↔ q.2∈rightEvent U i q.1
    rw [rightEvent_threshold_congr q.1 h]
  simp [BPath,hEq]

theorem pathPotential_put {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    {T : Threshold (n+1)} {i : Fin (n+1)} {t : ℝ} (hf : T i=⊤) :
    pathPotential he (Function.update T i (t : WithTop ℝ))=pathPotential he T+JPath he T i t := by
  let U := Function.update T i (t : WithTop ℝ)
  let E := liftedTail (leftFamily T i∩rightFamily T i) i t
  have hP (q : (Fin n→ℝ)×ℝ) : CFn U q+eventFn E q=CFn T q := by
    have h := insertion_exact (pathY q.1 q.2) T i t hf
    rw [←join_run_event T i t hf q]
    unfold CFn U
    exact_mod_cast h
  obtain ⟨_,hI,hEq⟩ := join_lift he T i t
  have h := integral_add (CFn_integrable he he' U) hI
  change (∫ q,CFn U q+eventFn E q ∂pathMeasure he) = (∫ q,CFn U q ∂pathMeasure he)+(∫ q,eventFn E q ∂pathMeasure he) at h
  simp_rw [hP] at h
  simp only [pathPotential]
  rw [←hEq]
  change (n-1:ℕ)*crossingCash e-∫ q,CFn U q ∂pathMeasure he =
    (n-1:ℕ)*crossingCash e-(∫ q,CFn T q ∂pathMeasure he)+(∫ q,eventFn E q ∂pathMeasure he)
  linarith

end OneExponent.GaussianSec3
