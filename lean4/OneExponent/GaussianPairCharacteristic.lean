import OneExponent.GaussianTensorHC
import OneExponent.GaussianProjectionExt
import OneExponent.GaussianDilationMatrix

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped Matrix Topology ENNReal
set_option maxHeartbeats 800000

theorem pairPi_integral_prod {n : ℕ} {K : Type*} [RCLike K]
    (f : Fin n → ℝ×ℝ → K) :
    (∫ x, ∏ i, f i (x i) ∂pairPi n) = ∏ i, ∫ u, f i u ∂gaussPair := by
  letI : MeasureSpace (ℝ×ℝ) := {toMeasurableSpace := inferInstance, volume := gaussPair}
  letI : SigmaFinite (volume : Measure (ℝ×ℝ)) := by change SigmaFinite gaussPair; infer_instance
  have h := integral_fintype_prod_eq_prod (E:=fun _ : Fin n=>ℝ×ℝ) (Fin n) f
  rw [volume_pi] at h
  simpa only [pairPi] using h

theorem scalar_charOne (x : ℝ) :
    (∫ z : ℝ,Complex.exp (↑x*↑z*Complex.I) ∂gaussOne)=Complex.exp (-((↑x:ℂ)^2)/2) := by
  rw [←charFun_apply_real,gaussOne,charFun_gaussianReal]
  simp [neg_div]

theorem pairPi_dot_exp {n : ℕ} (u v : Fin n→ℝ) :
    (∫ q,Complex.exp (↑(u ⬝ᵥ pairLeft n q+v ⬝ᵥ (fun i=>(q i).2))*Complex.I) ∂pairPi n) =
      Complex.exp (-(↑(energyR u+energyR v):ℂ)/2) := by
  have hProd (q : Fin n→ℝ×ℝ) :
      Complex.exp (↑(u ⬝ᵥ pairLeft n q+v ⬝ᵥ (fun i=>(q i).2))*Complex.I) =
        ∏ i, Complex.exp (↑(u i)*(↑(q i).1)*Complex.I)*Complex.exp (↑(v i)*(↑(q i).2)*Complex.I) := by
    simp only [←Complex.exp_add]
    rw [←Complex.exp_sum]
    congr 1
    simp only [dotProduct,pairLeft,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,add_mul,sum_mul,Finset.sum_add_distrib]
  simp_rw [hProd]
  rw [pairPi_integral_prod (fun i (q : ℝ×ℝ)=>Complex.exp (↑(u i)*↑q.1*Complex.I)*Complex.exp (↑(v i)*↑q.2*Complex.I))]
  have hF (i : Fin n) :
      (∫ q : ℝ×ℝ,Complex.exp (↑(u i)*(↑q.1)*Complex.I)*Complex.exp (↑(v i)*(↑q.2)*Complex.I) ∂gaussPair) =
       Complex.exp (-(↑(u i):ℂ)^2/2 + -(↑(v i):ℂ)^2/2) := by
    unfold gaussPair
    rw [integral_prod_mul (fun z : ℝ=>Complex.exp (↑(u i)*↑z*Complex.I))
      (fun z : ℝ=>Complex.exp (↑(v i)*↑z*Complex.I)),scalar_charOne,scalar_charOne,Complex.exp_add]
  simp_rw [hF]
  rw [←Complex.exp_sum]
  congr 1
  simp only [energyR_sum,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_pow,Finset.sum_add_distrib]
  simp only [div_eq_mul_inv,neg_mul,←Finset.sum_mul,Finset.sum_neg_distrib]
  ring

theorem pairPi_left_preserving (n : ℕ) : MeasurePreserving (pairLeft n) (pairPi n) (std n) :=
  measurePreserving_pi _ _ (fun _ : Fin n=>scalar_fst_preserving)

theorem pairPi_right_preserving (n : ℕ) {r c : ℝ} (hrc : r^2+c^2=1) :
    MeasurePreserving (pairRight n r c) (pairPi n) (std n) :=
  measurePreserving_pi _ _ (fun _ : Fin n=>scalar_right_preserving r c hrc)

theorem meas_matrix_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun x : Fin n→ℝ=> A*ᵥ x) :=
  measurable_pi_lambda _ (fun i=>dot_measurable (A i))

end OneExponent.GaussianSec3
