import OneExponent.GaussianCoordinateCash
import OneExponent.GaussianRunCount
import OneExponent.GaussianDilationEstimate

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian MeasureTheory ProbabilityTheory Real Matrix Filter Set Finset
open scoped Matrix Topology ENNReal Classical
set_option maxHeartbeats 1000000

def pathMeasure {n : ℕ} {e : ℝ} (he : 0≤e) := (law n he).prod (volume : Measure ℝ)

def band {Ω : Type*} (a b : Ω→ℝ) : Set (Ω×ℝ) :=
  {q | q.2∈Set.Ioc (a q.1) (b q.1)}

theorem band_meas {Ω : Type*} [MeasurableSpace Ω] {a b : Ω→ℝ}
    (ha : Measurable a) (hb : Measurable b) : MeasurableSet (band a b) :=
  (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hb.comp measurable_fst))

theorem band_indicator_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b : Ω→ℝ} (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (fun x=>max (b x-a x) 0) μ) :
    Integrable (eventFn (band a b)) (μ.prod volume) := by
  have hS := band_meas ha hb
  have hB : μ.prod volume (band a b) =
      ∫⁻ x, ENNReal.ofReal (b x-a x) ∂μ := by
    rw [Measure.prod_apply hS]
    apply lintegral_congr
    intro x
    change volume (Set.Ioc (a x) (b x))=_
    rw [Real.volume_Ioc]
  apply (integrable_indicator_iff hS).mpr
  apply integrableOn_const.mpr
  right
  rw [hB]
  refine (lintegral_mono (μ:=μ) (f:=fun x=>ENNReal.ofReal (b x-a x))
    (g:=fun x=>ENNReal.ofReal (max (b x-a x) 0))
    (fun x=>ENNReal.ofReal_le_ofReal (le_max_left (b x-a x) 0))).trans_lt ?_
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _=>le_max_right _ _))).mp hi.hasFiniteIntegral

theorem band_indicator_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b : Ω→ℝ} (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (fun x=>max (b x-a x) 0) μ) :
    (∫ q,eventFn (band a b) q ∂μ.prod volume) = ∫ x,max (b x-a x) 0 ∂μ := by
  rw [integral_prod _ (band_indicator_integrable ha hb hi)]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x=>?_ )
  have hE : (fun w=>eventFn (band a b) (x,w))=eventFn (Set.Ioc (a x) (b x)) := by
    funext w
    have hw : (x,w)∈band a b ↔ w∈Set.Ioc (a x) (b x) := Iff.rfl
    by_cases h : w∈Set.Ioc (a x) (b x)
    · rw [eventFn,eventFn,Set.indicator_of_mem (hw.mpr h),Set.indicator_of_mem h]
    · rw [eventFn,eventFn,Set.indicator_of_not_mem (mt hw.mp h),Set.indicator_of_not_mem h]
  change (∫ w,eventFn (band a b) (x,w))=_
  rw [hE,integral_eventFn _ measurableSet_Ioc,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal']

theorem adjacentPartialSum {n : ℕ} (x : Fin n→ℝ) (j : Fin n) :
    partialSum n (j.val+1) x-partialSum n j.val x=x j := by
  rw [partialSum_diff _ _ _ (by omega)]
  have h : windowCoeff n j.val (j.val+1)=Pi.single j 1 := by
    funext i
    by_cases hj : i=j
    · subst i; simp [windowCoeff]
    · have hEq : ¬(j.val ≤ i.val ∧ i.val < j.val+1) := by
        intro h
        have hV : i.val=j.val := by omega
        exact hj (Fin.ext hV)
      simp only [windowCoeff,if_neg hEq,Pi.single_eq_of_ne hj]
  rw [h,single_dotProduct,one_mul]

def startEvent {n : ℕ} (i : Fin (n+1)) : Set ((Fin n→ℝ)×ℝ) :=
  {q | startAt (pathY q.1 q.2) i}

def endEvent {n : ℕ} (i : Fin (n+1)) : Set ((Fin n→ℝ)×ℝ) :=
  {q | endAt (pathY q.1 q.2) i}

theorem startEvent_band {n : ℕ} {i : Fin (n+1)} (hi : 0 < i.val) :
    startEvent i=band (fun x=> -partialSum n i.val x) (fun x=> -partialSum n (i.val-1) x) := by
  ext q
  change startAt (pathY q.1 q.2) i ↔ q.2∈Set.Ioc _ _
  simp only [startAt,pathY,Set.mem_Ioc]
  constructor
  · rintro ⟨h, j,hj,hj0⟩
    have hj' : j.val=i.val-1 := by omega
    rw [hj'] at hj0
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    let j : Fin (n+1) := ⟨i.val-1,by have := i.isLt; omega⟩
    exact ⟨by linarith,⟨j,by dsimp [j]; omega,by dsimp [j]; linarith⟩⟩

theorem endEvent_band {n : ℕ} {i : Fin (n+1)} (hi : i.val < n) :
    endEvent i=band (fun x=> -partialSum n i.val x) (fun x=> -partialSum n (i.val+1) x) := by
  ext q
  change endAt (pathY q.1 q.2) i ↔ q.2∈Set.Ioc _ _
  simp only [endAt,pathY,Set.mem_Ioc]
  constructor
  · rintro ⟨h, j,hj,hj0⟩
    rw [←hj] at hj0
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    let j : Fin (n+1) := ⟨i.val+1,by omega⟩
    exact ⟨by linarith,⟨j,rfl,by dsimp [j]; linarith⟩⟩

theorem startEvent_cash {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) {i : Fin (n+1)}
    (hi : 0 < i.val) :
    Integrable (eventFn (startEvent i)) (pathMeasure (n:=n) he) ∧
      (∫ q,eventFn (startEvent i) q ∂pathMeasure he)=crossingCash e := by
  rw [startEvent_band hi]
  let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
  have hsub : ∀ x : Fin n→ℝ,
      -partialSum n (i.val-1) x - -partialSum n i.val x=x j := by
    intro x
    have hh := adjacentPartialSum x j
    change partialSum n ((i.val-1)+1) x-partialSum n (i.val-1) x=x j at hh
    rw [show (i.val-1)+1=i.val by omega] at hh
    linarith
  have hI : Integrable (fun x=>max (-partialSum n (i.val-1) x - -partialSum n i.val x) 0) (law n he) := by
    simpa only [hsub] using coordinate_pospart_integrable he j
  have ma : Measurable (fun x : Fin n→ℝ=> -partialSum n i.val x) := (dot_measurable _).neg
  have mb : Measurable (fun x : Fin n→ℝ=> -partialSum n (i.val-1) x) := (dot_measurable _).neg
  exact ⟨band_indicator_integrable ma mb hI,
    (band_indicator_expectation ma mb hI).trans (by simp_rw [hsub]; exact coordinate_pospart_expectation he he' j)⟩

theorem endEvent_cash {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) {i : Fin (n+1)}
    (hi : i.val < n) :
    Integrable (eventFn (endEvent i)) (pathMeasure (n:=n) he) ∧
      (∫ q,eventFn (endEvent i) q ∂pathMeasure he)=crossingCash e := by
  rw [endEvent_band hi]
  let j : Fin n := ⟨i.val,hi⟩
  have hsub : ∀ x : Fin n→ℝ,
      -partialSum n (i.val+1) x - -partialSum n i.val x= -(x j) := by
    intro x
    have hh := adjacentPartialSum x j
    change partialSum n (i.val+1) x-partialSum n i.val x=x j at hh
    linarith
  have hI : Integrable (fun x=>max (-partialSum n (i.val+1) x - -partialSum n i.val x) 0) (law n he) := by
    simpa only [hsub] using coordinate_negpart_integrable he j
  have ma : Measurable (fun x : Fin n→ℝ=> -partialSum n i.val x) := (dot_measurable _).neg
  have mb : Measurable (fun x : Fin n→ℝ=> -partialSum n (i.val+1) x) := (dot_measurable _).neg
  exact ⟨band_indicator_integrable ma mb hI,
    (band_indicator_expectation ma mb hI).trans (by simp_rw [hsub]; exact coordinate_negpart_expectation he he' j)⟩

end OneExponent.GaussianSec3
