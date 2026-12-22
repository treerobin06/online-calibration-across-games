import OneExponent.GaussianPathLaw

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Set Filter Finset
open scoped Matrix ENNReal Topology
set_option maxHeartbeats 900000

theorem centeredHeight_joint_measurable {n : ℕ} (i j : Fin (n+1)) :
    Measurable (fun q : ℝ×(Fin n→ℝ)=>centeredHeight q.2 i j q.1) :=
  (measurable_fst.add ((dot_measurable _).comp measurable_snd)).sub
    ((dot_measurable _).comp measurable_snd)

theorem leftEvent_joint_measurable {n : ℕ} (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) :
    MeasurableSet {q : ℝ×(Fin n→ℝ) | q.2∈leftEvent T i q.1} := by
  apply Measurable.setOf
  unfold leftEvent
  simp only [Set.mem_setOf_eq]
  apply Measurable.exists
  intro j
  refine measurable_const.and (Measurable.and ?_ ?_)
  · exact measurableSet_setOf.mp (measurableSet_le (centeredHeight_joint_measurable i j) measurable_const)
  · apply Measurable.forall
    intro k
    apply Measurable.imp measurable_const
    apply Measurable.imp measurable_const
    exact (measurableSet_setOf.mp (measurableSet_lt measurable_const (centeredHeight_joint_measurable i k))).and
      (measurableSet_setOf.mp (measurable_under_threshold (centeredHeight_joint_measurable i k) (T k)))

theorem rightEvent_joint_measurable {n : ℕ} (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) :
    MeasurableSet {q : ℝ×(Fin n→ℝ) | q.2∈rightEvent T i q.1} := by
  apply Measurable.setOf
  unfold rightEvent
  simp only [Set.mem_setOf_eq]
  apply Measurable.exists
  intro j
  refine measurable_const.and (Measurable.and ?_ ?_)
  · exact measurableSet_setOf.mp (measurableSet_le (centeredHeight_joint_measurable i j) measurable_const)
  · apply Measurable.forall
    intro k
    apply Measurable.imp measurable_const
    apply Measurable.imp measurable_const
    exact (measurableSet_setOf.mp (measurableSet_lt measurable_const (centeredHeight_joint_measurable i k))).and
      (measurableSet_setOf.mp (measurable_under_threshold (centeredHeight_joint_measurable i k) (T k)))

theorem pathRange_integrable {n : ℕ} {e : ℝ} (he : 0≤e) :
    Integrable (pathRange n) (law n he) := by
  let A (j : Fin (n+1)) := prefixCoeff n j.val
  have hInt := maxAbs_integrable (hm:=Nat.zero_lt_succ n) he A
  apply Integrable.mono (hInt.const_mul (2:ℝ)) (pathRange_measurable _).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    change ‖pathRange n x‖≤‖2*maxAbs _ A x‖
    rw [norm_of_nonneg (pathRange_nonneg x),norm_of_nonneg (mul_nonneg (by norm_num) (maxAbs_nonneg A x))]
    exact pathRange_le_maxAbs x)

theorem pathRange_bounds_difference {n : ℕ} (x : Fin n→ℝ) (i j : Fin (n+1)) :
    partialSum n i.val x-partialSum n j.val x≤pathRange n x := by
  have h₁ : partialSum n i.val x≤pathMax n x := le_sup' (fun k : Fin (n+1)=>partialSum n k.val x) (mem_univ i)
  have h₂ : -partialSum n j.val x≤pathNegMax n x := le_sup' (fun k : Fin (n+1)=> -partialSum n k.val x) (mem_univ j)
  unfold pathRange; linarith

theorem leftEvent_range {n : ℕ} (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (y : ℝ)
    (x : Fin n→ℝ) (hx : x∈leftEvent T i y) : y≤pathRange n x := by
  obtain ⟨j,_,hj,_⟩ := hx
  unfold centeredHeight at hj
  linarith [pathRange_bounds_difference x i j]

theorem rightEvent_range {n : ℕ} (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (y : ℝ)
    (x : Fin n→ℝ) (hx : x∈rightEvent T i y) : y≤pathRange n x := by
  obtain ⟨j,_,hj,_⟩ := hx
  unfold centeredHeight at hj
  linarith [pathRange_bounds_difference x i j]

theorem section_prob_integrable_of_range {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set (ℝ×Ω)) (hE : MeasurableSet E)
    (R : Ω→ℝ) (hR : Measurable R) (hI : Integrable R μ) (t : ℝ)
    (hER : ∀ y x, (y,x)∈E → y≤R x) :
    IntegrableOn (fun y=>μ.real (Prod.mk y ⁻¹' E)) (Ici t) := by
  let ν : Measure ℝ := volume.restrict (Ici t)
  let F (p : ℝ×Ω) : ℝ≥0∞ := E.indicator 1 p
  let G (p : ℝ×Ω) : ℝ≥0∞ := {q : ℝ×Ω | q.1≤R q.2}.indicator 1 p
  have hF : Measurable F := measurable_const.indicator hE
  have hG : Measurable G := measurable_const.indicator (measurableSet_le measurable_fst (hR.comp measurable_snd))
  have hFG (p : ℝ×Ω) : F p≤G p := by
    by_cases h : p∈E
    · have hh := hER p.1 p.2 h
      simp [F,G,h,hh]
    · simp [F,h]
  have hmain :
      (∫⁻ y,μ (Prod.mk y ⁻¹' E) ∂ν) ≤ ∫⁻ x,ENNReal.ofReal (R x-t) ∂μ := by
    calc
      _ = ∫⁻ p, F p ∂ν.prod μ := by
        rw [lintegral_prod _ hF.aemeasurable]
        apply lintegral_congr
        intro y
        change μ (Prod.mk y ⁻¹' E)=∫⁻ x,E.indicator 1 (y,x) ∂μ
        have hEq : (fun x=> E.indicator (1 : ℝ×Ω→ℝ≥0∞) (y,x)) =
            (Prod.mk y ⁻¹' E).indicator 1 := by
          funext x
          by_cases h : (y,x)∈E <;> simp [h]
        rw [hEq,lintegral_indicator (measurable_prodMk_left hE)]
        change μ _ = ∫⁻ x in _, (1:ℝ≥0∞) ∂μ
        simp
      _ ≤ ∫⁻ p,G p ∂ν.prod μ := lintegral_mono hFG
      _ = _ := by
        rw [lintegral_prod_symm _ hG.aemeasurable]
        apply lintegral_congr
        intro x
        change (∫⁻ y,{q : ℝ×Ω | q.1≤R q.2}.indicator 1 (y,x) ∂ν) = _
        have hEq : (fun y=>{q : ℝ×Ω | q.1≤R q.2}.indicator (1 : ℝ×Ω→ℝ≥0∞) (y,x)) =
            (Iic (R x)).indicator 1 := by
          funext y
          by_cases h : y≤R x <;> simp [h]
        rw [hEq]
        rw [lintegral_indicator measurableSet_Iic]
        change (∫⁻ y in Iic (R x), (1:ℝ≥0∞) ∂ν) = _
        simp only [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
        rw [show ν (Iic (R x))=volume (Iic (R x)∩Ici t) by
          exact Measure.restrict_apply measurableSet_Iic]
        rw [Iic_inter_Ici,Real.volume_Icc]
  refine ⟨(measurable_measure_prodMk_left hE).ennreal_toReal.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs,Measure.real,abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine hmain.trans_lt ?_
  have hh := ((hasFiniteIntegral_iff_norm _).mp (hI.sub (integrable_const t)).hasFiniteIntegral)
  exact (lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal (le_abs_self (R x-t)))).trans_lt (by simpa only [Real.norm_eq_abs] using hh)

theorem leftEvent_integrable {n : ℕ} {e : ℝ} (he : 0≤e)
    (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (t : ℝ) :
    IntegrableOn (fun y=>(law n he).real (leftEvent T i y)) (Ici t) :=
  section_prob_integrable_of_range (law n he) _ (leftEvent_joint_measurable T i) _
    (pathRange_measurable n) (pathRange_integrable he) t (fun y x h=>leftEvent_range T i y x h)

theorem rightEvent_integrable {n : ℕ} {e : ℝ} (he : 0≤e)
    (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (t : ℝ) :
    IntegrableOn (fun y=>(law n he).real (rightEvent T i y)) (Ici t) :=
  section_prob_integrable_of_range (law n he) _ (rightEvent_joint_measurable T i) _
    (pathRange_measurable n) (pathRange_integrable he) t (fun y x h=>rightEvent_range T i y x h)

end OneExponent.GaussianSec3
