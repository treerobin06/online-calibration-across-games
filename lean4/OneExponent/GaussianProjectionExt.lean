import OneExponent.GaussianPathLaw

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Matrix Topology ENNReal RealInnerProductSpace
set_option maxHeartbeats 800000

def euclideanMeas (ι : Type*) [Fintype ι] : (ι→ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι=>ℝ)).symm.toHomeomorph.toMeasurableEquiv

theorem finite_pair_measure_ext_dot {n m : ℕ}
    {μ ν : Measure ((Fin n→ℝ)×(Fin m→ℝ))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (a : Fin n→ℝ) (b : Fin m→ℝ),
      (∫ q,Complex.exp (↑(a ⬝ᵥ q.1+b ⬝ᵥ q.2)*Complex.I) ∂μ)=
        ∫ q,Complex.exp (↑(a ⬝ᵥ q.1+b ⬝ᵥ q.2)*Complex.I) ∂ν) : μ=ν := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m=>ℝ)).symm.trans
    (euclideanMeas (Fin n ⊕ Fin m))
  haveI : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map _ _
  have he : μ.map e=ν.map e := by
    apply Measure.ext_of_charFun
    funext t
    have hF : Continuous (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin m)=>
      Complex.exp ((↑⟪x,t⟫)*Complex.I)) := by fun_prop
    rw [charFun_apply,charFun_apply,integral_map e.measurable.aemeasurable hF.measurable.aestronglyMeasurable,
      integral_map e.measurable.aemeasurable hF.measurable.aestronglyMeasurable]
    let a (i : Fin n) := (euclideanMeas (Fin n ⊕ Fin m)).symm t (.inl i)
    let b (i : Fin m) := (euclideanMeas (Fin n ⊕ Fin m)).symm t (.inr i)
    have hIP (q : (Fin n→ℝ)×(Fin m→ℝ)) : ⟪e q,t⟫=a ⬝ᵥ q.1+b ⬝ᵥ q.2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      change (∑ i : Fin n ⊕ Fin m, (euclideanMeas _).symm t i *
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m=>ℝ)).symm q) i) = _
      rw [Fintype.sum_sum_type]
      rfl
    simp_rw [hIP]
    exact h a b
  have he' := congrArg (Measure.map e.symm) he
  simpa only [MeasurableEquiv.map_symm_map] using he'

theorem dot_std_exp {n : ℕ} (u : Fin n→ℝ) :
    (∫ x,Complex.exp (↑(u ⬝ᵥ x)*Complex.I) ∂std n) =
      Complex.exp (-(↑(∑ j,(u j)^2):ℂ)/2) := by
  have h : Continuous (fun v : ℝ=>Complex.exp ((v:ℂ)*Complex.I)) := by fun_prop
  have hEq := charFun_gaussianReal (μ:=0) (v:=energySq u) 1
  rw [←dot_standard_law u,charFun_apply_real] at hEq
  simp only [Complex.ofReal_one,one_mul] at hEq
  rw [
    integral_map (dot_measurable u).aemeasurable h.measurable.aestronglyMeasurable] at hEq
  simpa [energySq,neg_div] using hEq

end OneExponent.GaussianSec3
