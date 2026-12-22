import OneExponent.GaussianDilationMatrix

noncomputable section
namespace OneExponent.GaussianSec3
open GaussianSpectral MeasureTheory ProbabilityTheory Real Matrix Finset Filter Set
open scoped Matrix ComplexConjugate Topology ENNReal
set_option maxHeartbeats 1100000

def leftIdx {n : ℕ} (k : ℕ) (hk : k≤n) (i : Fin k) : Fin n := ⟨k-1-i.val,by omega⟩

def rightIdx {n : ℕ} (k : ℕ) (i : Fin (n-k)) : Fin n := ⟨k+i.val,by have := i.isLt; omega⟩

theorem leftIdx_injective {n : ℕ} (k : ℕ) (hk : k≤n) : Function.Injective (leftIdx k hk) := by
  intro i j h
  have he := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  change k-1-i.val=k-1-j.val at he
  omega

def leftRead {n : ℕ} {e : ℝ} (he : 0≤e) (k : ℕ) (hk : k≤n) :
    Matrix (Fin k) (Fin n) ℝ := (rootMatrix n he).submatrix (leftIdx k hk) id

def rightRead {n : ℕ} {e : ℝ} (he : 0≤e) (k : ℕ) :
    Matrix (Fin (n-k)) (Fin n) ℝ := (rootMatrix n he).submatrix (rightIdx k) id

theorem row_covariance {n m k : ℕ} {e : ℝ} (he : 0≤e) (a : Fin m→Fin n) (b : Fin k→Fin n) :
    (rootMatrix n he).submatrix a id * ((rootMatrix n he).submatrix b id)ᵀ =
      (toeplitz e n).submatrix a b := by
  ext i j
  change ((rootMatrix n he)*(rootMatrix n he)ᵀ) (a i) (b j)=_
  rw [rootMatrix_symm,rootMatrix_sq]
  rfl

theorem row_posdef {n m : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (a : Fin m→Fin n) (ha : Function.Injective a) : ((toeplitz e n).submatrix a a).PosDef := by
  let S : Matrix (Fin n) (Fin m) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id a
  have hS : Function.Injective (fun x=>S*ᵥ x) := by
    intro x y h
    funext i
    have hrow (z : Fin m→ℝ) : (S*ᵥ z) (a i)=z i := by
      simp only [S,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,id_eq,Matrix.one_apply]
      have hE (j : Fin m) : (if a i=a j then (1:ℝ) else 0)*z j = if i=j then z j else 0 := by
        by_cases hj : i=j
        · simp [hj]
        · have hh : a i≠a j := fun h=>hj (ha h)
          simp [hj,hh]
      simp_rw [hE]
      simp
    simpa only [hrow] using congrFun h (a i)
  have h := (toeplitz_pd n he he').conjTranspose_mul_mul_same (B:=S) hS
  have hL : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix a id * toeplitz e n =
      (toeplitz e n).submatrix a id := by
    calc
      _ = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix a id * (toeplitz e n).submatrix id id := by rw [Matrix.submatrix_id_id]
      _ = _ := by rw [←Matrix.submatrix_mul (he₂:=Function.bijective_id),Matrix.one_mul]
  have hEq : Sᴴ * toeplitz e n * S=(toeplitz e n).submatrix a a := by
    unfold S
    rw [Matrix.conjTranspose_submatrix,conjTranspose_one,hL,
      ←Matrix.submatrix_mul (he₂:=Function.bijective_id),Matrix.mul_one]
  exact hEq ▸ h

theorem gram_common_unit {m k : ℕ} (e : ℝ) (q : ℝ→ℂ) (hq : ∀ t, ‖q t‖=1)
    (f : Fin m→ℝ→ℂ) (g : Fin k→ℝ→ℂ) :
    gram e (fun i t=>q t*f i t) (fun j t=>q t*g j t)=gram e f g := by
  ext i j
  unfold gram covariance
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall (fun t=>?_ )
  dsimp only
  have hUnit : (starRingEnd ℂ) (q t)*q t=1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hq]
    norm_num
  rw [map_mul]
  have h : (starRingEnd ℂ) (q t) * (starRingEnd ℂ) (f i t) * (q t * g j t) =
      ((starRingEnd ℂ) (q t)*q t) * ((starRingEnd ℂ) (f i t)*g j t) := by ring
  rw [h,hUnit,one_mul]

theorem left_wave_shift {n : ℕ} {k : ℕ} (hk : k≤n) (i : Fin k) (t : ℝ) :
    wave (leftIdx k hk i) t=z t^(k-1)*lBasis i t := by
  change z t^(k-1-i.val)=z t^(k-1)*conj (z t^i.val)
  have hi := i.isLt
  have hp : k-1=(k-1-i.val)+i.val := by omega
  have hU : z t^i.val*conj (z t^i.val)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,nz]
    norm_num
  conv_rhs => left; rw [hp,pow_add]
  rw [mul_assoc,hU,mul_one]

theorem right_wave_shift {n : ℕ} {k : ℕ} (hk : 0<k) (i : Fin (n-k)) (t : ℝ) :
    wave (rightIdx k i) t=z t^(k-1)*rBasis i t := by
  change z t^(k+i.val)=z t^(k-1)*(z t*z t^i.val)
  have hp : k+i.val=(k-1)+1+i.val := by omega
  rw [hp,pow_add,pow_add,pow_one,mul_assoc]

theorem split_cross_correlation {n k : ℕ} {e : ℝ} (he : 0<e) (he' : e≤1/2)
    (hk : k≤n) (hk₀ : 0<k) (a : Fin k→ℝ) (b : Fin (n-k)→ℝ) :
    |((leftRead he.le k hk)ᵀ*ᵥ a) ⬝ᵥ ((rightRead he.le k)ᵀ*ᵥ b)|≤
      sin (π*e)*sqrt (energyR ((leftRead he.le k hk)ᵀ*ᵥ a))*
        sqrt (energyR ((rightRead he.le k)ᵀ*ᵥ b)) := by
  have hL : (fun i : Fin k=>wave (leftIdx k hk i))=(fun i t=>z t^(k-1)*lBasis i t) :=
    funext (fun i=>funext (left_wave_shift hk i))
  have hR : (fun i : Fin (n-k)=>wave (rightIdx k i))=(fun i t=>z t^(k-1)*rBasis i t) :=
    funext (fun i=>funext (right_wave_shift hk₀ i))
  have hq (t : ℝ) : ‖z t^(k-1)‖=1 := by simp [norm_pow,nz]
  have hl : (leftRead he.le k hk)*(leftRead he.le k hk)ᵀ=gram e lBasis lBasis := by
    rw [leftRead,row_covariance]
    change gram e (fun i : Fin k=>wave (leftIdx k hk i)) (fun i : Fin k=>wave (leftIdx k hk i))=_
    rw [hL,gram_common_unit e _ hq]
  have hr : (rightRead (n:=n) he.le k)*(rightRead he.le k)ᵀ=gram e rBasis rBasis := by
    rw [rightRead,row_covariance]
    change gram e (fun i : Fin (n-k)=>wave (rightIdx k i)) (fun i : Fin (n-k)=>wave (rightIdx k i))=_
    rw [hR,gram_common_unit e _ hq]
  have hc : (leftRead he.le k hk)*(rightRead he.le k)ᵀ=gram e lBasis rBasis := by
    rw [leftRead,rightRead,row_covariance]
    change gram e (fun i : Fin k=>wave (leftIdx k hk i)) (fun i : Fin (n-k)=>wave (rightIdx k i))=_
    rw [hL,hR,gram_common_unit e _ hq]
  rw [←gram_linear,←gram_quadratic,←gram_quadratic,hl,hr,hc]
  exact matrix_correlation he he' a b

end OneExponent.GaussianSec3
