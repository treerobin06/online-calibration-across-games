import OneExponent.GaussianSplit
import OneExponent.GaussianDilationEstimate

noncomputable section
namespace OneExponent.GaussianSec3
open GaussianSpectral Gaussian MeasureTheory ProbabilityTheory Real Matrix Finset Filter Set
open scoped Matrix Topology ENNReal
set_option maxHeartbeats 1100000

def leftView {n : ℕ} (k : ℕ) (hk : k≤n) (x : Fin n→ℝ) : Fin k→ℝ :=
  fun i=>x (leftIdx k hk i)

def rightView {n : ℕ} (k : ℕ) (x : Fin n→ℝ) : Fin (n-k)→ℝ :=
  fun i=>x (rightIdx k i)

def leftEmbed {n : ℕ} (k : ℕ) (u : Fin k→ℝ) (j : Fin n) : ℝ :=
  if h : j.val < k then u ⟨k-1-j.val,by omega⟩ else 0

def rightEmbed {n : ℕ} (k : ℕ) (u : Fin (n-k)→ℝ) (j : Fin n) : ℝ :=
  if h : k ≤ j.val then u ⟨j.val-k,by have := j.isLt; omega⟩ else 0

theorem leftEmbed_meas {n : ℕ} (k : ℕ) : Measurable (@leftEmbed n k) := by
  apply measurable_pi_lambda
  intro j
  unfold leftEmbed
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem rightEmbed_meas {n : ℕ} (k : ℕ) : Measurable (@rightEmbed n k) := by
  apply measurable_pi_lambda
  intro j
  unfold rightEmbed
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem leftEmbed_view {n : ℕ} (k : ℕ) (hk : k≤n) (x : Fin n→ℝ) (j : Fin n) (hj : j.val < k) :
    leftEmbed k (leftView k hk x) j=x j := by
  simp only [leftEmbed,dif_pos hj,leftView]
  congr 1
  apply Fin.ext
  change k-1-(k-1-j.val)=j.val
  omega

theorem rightEmbed_view {n : ℕ} (k : ℕ) (x : Fin n→ℝ) (j : Fin n) (hj : k ≤ j.val) :
    rightEmbed k (rightView k x) j=x j := by
  simp only [rightEmbed,dif_pos hj,rightView]
  congr 1
  apply Fin.ext
  change k+(j.val-k)=j.val
  omega

theorem centeredHeight_dep_left {n : ℕ} (i j : Fin (n+1)) (hj : j < i) (y : ℝ)
    (x x' : Fin n→ℝ) (h : ∀ k : Fin n, k.val < i.val → x k=x' k) :
    centeredHeight x i j y=centeredHeight x' i j y := by
  have hji : j.val ≤ i.val := hj.le
  have hp : partialSum n i.val x-partialSum n j.val x=partialSum n i.val x'-partialSum n j.val x' := by
    rw [partialSum_diff _ _ _ hji,partialSum_diff _ _ _ hji]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.val < i.val
    · rw [h k hk]
    · simp [windowCoeff,hk]
  unfold centeredHeight
  linarith

theorem centeredHeight_dep_right {n : ℕ} (i j : Fin (n+1)) (hj : i < j) (y : ℝ)
    (x x' : Fin n→ℝ) (h : ∀ k : Fin n, i.val≤k.val → x k=x' k) :
    centeredHeight x i j y=centeredHeight x' i j y := by
  have hji : i.val ≤ j.val := hj.le
  have hp : partialSum n j.val x-partialSum n i.val x=partialSum n j.val x'-partialSum n i.val x' := by
    rw [partialSum_diff _ _ _ hji,partialSum_diff _ _ _ hji]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : i.val≤k.val
    · rw [h k hk]
    · simp [windowCoeff,hk]
  unfold centeredHeight
  linarith

theorem leftEvent_dep_left {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) (y : ℝ)
    (x x' : Fin n→ℝ) (h : ∀ k : Fin n, k.val < i.val → x k=x' k) :
    x∈leftEvent T i y ↔ x'∈leftEvent T i y := by
  unfold leftEvent
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨j,hj,h0,hP⟩
  · exact ⟨j,hj,centeredHeight_dep_left i j hj y x x' h ▸ h0,
      fun k hjk hki=>centeredHeight_dep_left i k hki y x x' h ▸ hP k hjk hki⟩
  · exact ⟨j,hj,(centeredHeight_dep_left i j hj y x x' h).symm ▸ h0,
      fun k hjk hki=>(centeredHeight_dep_left i k hki y x x' h).symm ▸ hP k hjk hki⟩

theorem rightEvent_dep_right {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) (y : ℝ)
    (x x' : Fin n→ℝ) (h : ∀ k : Fin n, i.val≤k.val → x k=x' k) :
    x∈rightEvent T i y ↔ x'∈rightEvent T i y := by
  unfold rightEvent
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨j,hj,h0,hP⟩
  · exact ⟨j,hj,centeredHeight_dep_right i j hj y x x' h ▸ h0,
      fun k hik hkj=>centeredHeight_dep_right i k hik y x x' h ▸ hP k hik hkj⟩
  · exact ⟨j,hj,(centeredHeight_dep_right i j hj y x x' h).symm ▸ h0,
      fun k hik hkj=>(centeredHeight_dep_right i k hik y x x' h).symm ▸ hP k hik hkj⟩

theorem gaussian_path_join_hc {n : ℕ} {e : ℝ} (he : 0<e) (he' : e<1/2)
    (T : Threshold (n+1)) (i : Fin (n+1)) (hi : 0 < i.val) (y : ℝ) :
    (law n he.le).real (leftEvent T i y ∩ rightEvent T i y) ≤
      ((law n he.le).real (leftEvent T i y)*(law n he.le).real (rightEvent T i y))^
        (1/(1+sin (π*e))) := by
  let k := i.val
  have hk : k≤n := by have := i.isLt; omega
  let A := leftRead he.le k hk
  let B := rightRead (n:=n) he.le k
  let L := leftEmbed k ⁻¹' leftEvent T i y
  let R := rightEmbed k ⁻¹' rightEvent T i y
  have mL : MeasurableSet L := leftEmbed_meas k (leftEvent_measurable T i y)
  have mR : MeasurableSet R := rightEmbed_meas k (rightEvent_measurable T i y)
  have hA : IsUnit (A*Aᵀ).det := by
    apply isUnit_iff_ne_zero.mpr
    have h : A*Aᵀ=(toeplitz e n).submatrix (leftIdx k hk) (leftIdx k hk) :=
      row_covariance he.le _ _
    rw [h]
    exact (row_posdef he.le he' _ (leftIdx_injective k hk)).det_pos.ne'
  have hr : 0<sin (π*e) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos he)
    (mul_lt_of_lt_one_right pi_pos (by linarith))
  have h := gaussian_matrix_event_hc A B hA hr (sin_le_one _)
    (split_cross_correlation he he'.le hk hi) mL mR
  let M := rootMatrix n he.le
  have hL : (fun x=>A*ᵥ x) ⁻¹' L = (fun x=>M*ᵥ x) ⁻¹' leftEvent T i y := by
    ext x
    change leftEmbed k (leftView k hk (M*ᵥ x))∈leftEvent T i y ↔ M*ᵥ x∈leftEvent T i y
    exact leftEvent_dep_left T i y _ _ (fun j hj=>leftEmbed_view k hk _ j hj)
  have hR : (fun x=>B*ᵥ x) ⁻¹' R = (fun x=>M*ᵥ x) ⁻¹' rightEvent T i y := by
    ext x
    change rightEmbed k (rightView k (M*ᵥ x))∈rightEvent T i y ↔ M*ᵥ x∈rightEvent T i y
    exact rightEvent_dep_right T i y _ _ (fun j hj=>rightEmbed_view k _ j hj)
  have hJ : directRead A B ⁻¹' (L×ˢR) = (fun x=>M*ᵥ x) ⁻¹' (leftEvent T i y ∩ rightEvent T i y) := by
    rw [Set.preimage_inter,←hL,←hR]
    rfl
  rw [hL,hR,hJ] at h
  unfold Measure.real law
  rw [Measure.map_apply (matrix_action_measurable M) (leftEvent_measurable T i y),
    Measure.map_apply (matrix_action_measurable M) (rightEvent_measurable T i y),
    Measure.map_apply (matrix_action_measurable M) ((leftEvent_measurable T i y).inter (rightEvent_measurable T i y))]
  exact h

end OneExponent.GaussianSec3
