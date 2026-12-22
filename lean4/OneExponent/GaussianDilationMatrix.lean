import OneExponent.GaussianPathLaw

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Matrix Finset
open scoped Matrix Topology ENNReal
set_option maxHeartbeats 1000000

def energyR {n : ℕ} (x : Fin n→ℝ) := x ⬝ᵥ x

theorem energyR_nonneg {n : ℕ} (x : Fin n→ℝ) : 0≤energyR x := by
  unfold energyR dotProduct
  exact Finset.sum_nonneg (fun i _=>mul_self_nonneg (x i))

theorem energyR_smul {n : ℕ} (b : ℝ) (v : Fin n→ℝ) : energyR (b • v)=b^2*energyR v := by
  unfold energyR
  simp [smul_dotProduct,dotProduct_smul,pow_two,mul_assoc]

theorem energyR_sum {n : ℕ} (v : Fin n→ℝ) : energyR v=∑ i,(v i)^2 := by
  simp [energyR,dotProduct,pow_two]

theorem energyR_add {n : ℕ} (u v : Fin n→ℝ) :
    energyR (u+v)=energyR u+2*(u ⬝ᵥ v)+energyR v := by
  simp only [energyR,add_dotProduct,dotProduct_add]
  rw [dotProduct_comm v u]
  ring

theorem gram_quadratic {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (a : Fin m→ℝ) :
    a ⬝ᵥ ((M*Mᵀ)*ᵥ a)=energyR (Mᵀ*ᵥ a) := by
  simp only [energyR,Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,Matrix.transpose_mul]

theorem gram_linear {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (a : Fin m→ℝ) (b : Fin k→ℝ) :
    a ⬝ᵥ ((A*Bᵀ)*ᵥ b)=(Aᵀ*ᵥ a) ⬝ᵥ (Bᵀ*ᵥ b) := by
  simp only [Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,Matrix.transpose_mul]

def rowProjection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :=
  Aᵀ * (A*Aᵀ)⁻¹ * A

theorem rowProjection_symm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (rowProjection A)ᵀ=rowProjection A := by
  simp [rowProjection,Matrix.transpose_mul,Matrix.transpose_nonsing_inv,Matrix.mul_assoc]

theorem rowProjection_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : IsUnit (A*Aᵀ).det) : A*rowProjection A=A := by
  calc
    _ = ((A*Aᵀ)*(A*Aᵀ)⁻¹)*A := by simp only [rowProjection,Matrix.mul_assoc]
    _ = A := by rw [Matrix.mul_nonsing_inv _ hA,Matrix.one_mul]

theorem rowProjection_idempotent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : IsUnit (A*Aᵀ).det) : rowProjection A*rowProjection A=rowProjection A := by
  conv_lhs => left; unfold rowProjection
  rw [Matrix.mul_assoc,rowProjection_right A hA]
  rfl

theorem project_sqrt_bound {u v r : ℝ} (hu : 0≤u) (hv : 0≤v) (_hr : 0≤r)
    (h : u≤r*sqrt u*sqrt v) : u≤r^2*v := by
  rcases hu.eq_or_lt with h0|hpos
  · rw [←h0]; positivity
  have h₁ : sqrt u≤r*sqrt v := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hpos)
    calc
      sqrt u*sqrt u=u := by rw [←pow_two,sq_sqrt hu]
      _ ≤ r*sqrt u*sqrt v := h
      _ = (r*sqrt v)*sqrt u := by ring
  have h₂ := pow_le_pow_left₀ (sqrt_nonneg _) h₁ 2
  rwa [sq_sqrt hu,mul_pow,sq_sqrt hv] at h₂

theorem rowProjection_energy_bound {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (hA : IsUnit (A*Aᵀ).det) {ρ : ℝ} (hρ : 0≤ρ)
    (hCross : ∀ a b,
      |(Aᵀ*ᵥ a) ⬝ᵥ (Bᵀ*ᵥ b)|≤ρ*sqrt (energyR (Aᵀ*ᵥ a))*sqrt (energyR (Bᵀ*ᵥ b)))
    (b : Fin k→ℝ) :
    energyR (rowProjection A*ᵥ (Bᵀ*ᵥ b))≤ρ^2*energyR (Bᵀ*ᵥ b) := by
  let P := rowProjection A
  let z := Bᵀ*ᵥ b
  let a := (A*Aᵀ)⁻¹*ᵥ (A*ᵥ z)
  have hPa : Aᵀ*ᵥ a=P*ᵥ z := by
    simp only [a,P,rowProjection,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have hP : (P*ᵥ z) ⬝ᵥ z=energyR (P*ᵥ z) := by
    unfold energyR
    symm
    calc
      _ = (Pᵀ*ᵥ (P*ᵥ z)) ⬝ᵥ z := by rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
      _ = _ := by rw [show Pᵀ=P from rowProjection_symm A,Matrix.mulVec_mulVec,
        show P*P=P from rowProjection_idempotent A hA]
  have h := hCross a b
  change |(Aᵀ*ᵥ a) ⬝ᵥ z|≤ρ*sqrt (energyR (Aᵀ*ᵥ a))*sqrt (energyR z) at h
  rw [hPa,hP,abs_of_nonneg (energyR_nonneg _)] at h
  exact project_sqrt_bound (energyR_nonneg _) (energyR_nonneg _) hρ h

theorem cross_dilation_matrices {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (hA : IsUnit (A*Aᵀ).det) {ρ : ℝ} (hρ : 0<ρ)
    (hCross : ∀ a b,
      |(Aᵀ*ᵥ a) ⬝ᵥ (Bᵀ*ᵥ b)|≤ρ*sqrt (energyR (Aᵀ*ᵥ a))*sqrt (energyR (Bᵀ*ᵥ b))) :
    ∃ (D : Matrix (Fin k) (Fin n) ℝ) (E : Matrix (Fin k) (Fin k) ℝ),
      ρ • (A*Dᵀ)=A*Bᵀ ∧ D*Dᵀ+E*Eᵀ=B*Bᵀ := by
  let P := rowProjection A
  let D : Matrix (Fin k) (Fin n) ℝ := ρ⁻¹ • (B*P)
  let G := B*Bᵀ-D*Dᵀ
  have hD : Dᵀ=ρ⁻¹ • (P*Bᵀ) := by simp [D,P,Matrix.transpose_mul,Matrix.transpose_smul,rowProjection_symm]
  have hCross' : ρ • (A*Dᵀ)=A*Bᵀ := by
    rw [hD,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,←Matrix.mul_assoc,rowProjection_right _ hA]
  have hEn (b : Fin k→ℝ) : energyR (Dᵀ*ᵥ b)≤energyR (Bᵀ*ᵥ b) := by
    rw [hD,Matrix.smul_mulVec_assoc,← Matrix.mulVec_mulVec,energyR_smul]
    have hh := mul_le_mul_of_nonneg_left
      (rowProjection_energy_bound A B hA hρ.le hCross b) (sq_nonneg ρ⁻¹)
    refine hh.trans_eq ?_
    rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ hρ.ne',one_pow,one_mul]
  have hG : G.PosSemidef := by
    constructor
    · rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [G,Matrix.transpose_sub,Matrix.transpose_mul]
    · intro b
      simp only [star_trivial,G,Matrix.sub_mulVec,dotProduct_sub,gram_quadratic]
      exact sub_nonneg.mpr (hEn b)
  let E := hG.sqrt
  have hET : Eᵀ=E := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hG.posSemidef_sqrt.1
  refine ⟨D,E,hCross',?_⟩
  rw [hET,←pow_two,hG.sq_sqrt]
  simp [G]

end OneExponent.GaussianSec3
