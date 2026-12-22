import OneExponent.GaussianPairCharacteristic

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Matrix Finset Filter Set
open scoped Matrix Topology ENNReal
set_option maxHeartbeats 1100000

def directRead {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (x : Fin n→ℝ) : (Fin m→ℝ)×(Fin k→ℝ) :=
  (A*ᵥ x,B*ᵥ x)

def dilatedRead {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin k) (Fin n) ℝ) (E : Matrix (Fin k) (Fin k) ℝ) (r c : ℝ)
    (q : (Fin n→ℝ×ℝ)×(Fin k→ℝ)) : (Fin m→ℝ)×(Fin k→ℝ) :=
  (A*ᵥ pairLeft n q.1,D*ᵥ pairRight n r c q.1+E*ᵥ q.2)

theorem directRead_meas {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) : Measurable (directRead A B) :=
  (meas_matrix_mulVec A).prodMk (meas_matrix_mulVec B)

theorem dilatedRead_meas {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin k) (Fin n) ℝ) (E : Matrix (Fin k) (Fin k) ℝ) (r c : ℝ) :
    Measurable (dilatedRead A D E r c) :=
  ((meas_matrix_mulVec A).comp ((pairLeft_meas n).comp measurable_fst)).prodMk
    (((meas_matrix_mulVec D).comp ((pairRight_meas n r c).comp measurable_fst)).add
      ((meas_matrix_mulVec E).comp measurable_snd))

theorem dot_matrix_move {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin m→ℝ) (x : Fin n→ℝ) : a ⬝ᵥ (A*ᵥ x)=(Aᵀ*ᵥ a) ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]

theorem pairRight_split {n : ℕ} (r c : ℝ) (q : Fin n→ℝ×ℝ) :
    pairRight n r c q=r • pairLeft n q+c • (fun i=>(q i).2) := rfl

theorem gaussian_same_law_by_dilation {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B D : Matrix (Fin k) (Fin n) ℝ)
    (E : Matrix (Fin k) (Fin k) ℝ) {r c : ℝ} (hrc : r^2+c^2=1)
    (hCross : r • (A*Dᵀ)=A*Bᵀ) (hDiag : D*Dᵀ+E*Eᵀ=B*Bᵀ) :
    (std n).map (directRead A B) =
      ((pairPi n).prod (std k)).map (dilatedRead A D E r c) := by
  letI : IsProbabilityMeasure ((std n).map (directRead A B)) :=
    isProbabilityMeasure_map (directRead_meas A B).aemeasurable
  letI : IsProbabilityMeasure (((pairPi n).prod (std k)).map (dilatedRead A D E r c)) :=
    isProbabilityMeasure_map (dilatedRead_meas A D E r c).aemeasurable
  apply finite_pair_measure_ext_dot
  intro a b
  let u := Aᵀ*ᵥ a
  let v := Bᵀ*ᵥ b
  let d := Dᵀ*ᵥ b
  let e := Eᵀ*ᵥ b
  let F (q : (Fin m→ℝ)×(Fin k→ℝ)) := Complex.exp (↑(a ⬝ᵥ q.1+b ⬝ᵥ q.2)*Complex.I)
  have hF : Measurable F := by
    exact Complex.continuous_exp.measurable.comp (
      (Complex.continuous_ofReal.measurable.comp (((dot_measurable a).comp measurable_fst).add
        ((dot_measurable b).comp measurable_snd))).mul_const _)
  change (∫ x,F x ∂((std n).map (directRead A B)))=(∫ x,F x ∂(((pairPi n).prod (std k)).map (dilatedRead A D E r c)))
  rw [integral_map (directRead_meas A B).aemeasurable hF.aestronglyMeasurable,
    integral_map (dilatedRead_meas A D E r c).aemeasurable hF.aestronglyMeasurable]
  have hDirect (x : Fin n→ℝ) : F (directRead A B x)=Complex.exp (↑((u+v) ⬝ᵥ x)*Complex.I) := by
    simp only [F,directRead,dot_matrix_move,u,v,add_dotProduct]
  have hDil (q : (Fin n→ℝ×ℝ)×(Fin k→ℝ)) :
      F (dilatedRead A D E r c q)=
        Complex.exp (↑((u+r • d) ⬝ᵥ pairLeft n q.1+(c • d) ⬝ᵥ (fun i=>(q.1 i).2))*Complex.I)*
        Complex.exp (↑(e ⬝ᵥ q.2)*Complex.I) := by
    unfold F dilatedRead
    simp only [dotProduct_add,dot_matrix_move,add_dotProduct, pairRight_split, smul_dotProduct,dotProduct_smul,u,d,e]
    rw [←Complex.exp_add]
    congr 1
    push_cast; ring
  simp_rw [hDirect,hDil]
  rw [dot_std_exp,integral_prod_mul
    (fun q : Fin n→ℝ×ℝ=>Complex.exp (↑((u+r • d) ⬝ᵥ pairLeft n q+(c • d) ⬝ᵥ (fun i=>(q i).2))*Complex.I))
    (fun x : Fin k→ℝ=>Complex.exp (↑(e ⬝ᵥ x)*Complex.I)),pairPi_dot_exp,dot_std_exp,←Complex.exp_add]
  have hEq₁ : u ⬝ᵥ v=r*(u ⬝ᵥ d) := by
    unfold u v d
    rw [←gram_linear A B,←gram_linear A D,←hCross,Matrix.smul_mulVec_assoc,dotProduct_smul]
    rfl
  have hEq₂ : energyR v=energyR d+energyR e := by
    unfold v d e
    rw [←gram_quadratic B,←gram_quadratic D,←gram_quadratic E,←hDiag,
      Matrix.add_mulVec,dotProduct_add]
  have hNorm : energyR (u+v)=energyR (u+r • d)+energyR (c • d)+energyR e := by
    rw [energyR_add,energyR_add,dotProduct_smul,energyR_smul,energyR_smul,hEq₁,hEq₂]
    simp only [smul_eq_mul]
    nlinarith [congrArg (fun x : ℝ=>x*energyR d) hrc]
  rw [←energyR_sum,←energyR_sum,hNorm]
  congr 1
  push_cast; ring

end OneExponent.GaussianSec3
