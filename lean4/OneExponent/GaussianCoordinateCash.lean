import OneExponent.GaussianPathLaw

noncomputable section
namespace OneExponent.GaussianSec3
open GaussianSpectral MeasureTheory ProbabilityTheory Real Matrix Filter Set Finset
open scoped Matrix Topology ENNReal NNReal
set_option maxHeartbeats 850000

theorem diag_toeplitz_uniform {n : ℕ} (e : ℝ) (j : Fin n) :
    toeplitz e n j j=toeplitz e 1 0 0 := by
  rw [toeplitz_cos,toeplitz_cos]
  simp

theorem diag_toeplitz_pos {e : ℝ} (he : 0≤e) (he' : e<1/2) : 0<toeplitz e 1 0 0 := by
  have hne : (Pi.single (0 : Fin 1) (1:ℝ))≠(0 : Fin 1→ℝ) := by
    intro h; have h' := congrFun h 0; simp at h'
  have h := (toeplitz_pd 1 he he').2 _ hne
  simpa [Matrix.mulVec_single_one,dotProduct_single] using h

def diagVar (e : ℝ) : ℝ≥0 := Real.toNNReal (toeplitz e 1 0 0)

theorem diagVar_ne_zero {e : ℝ} (he : 0≤e) (he' : e<1/2) : diagVar e≠0 :=
  ne_of_gt (Real.toNNReal_pos.mpr (diag_toeplitz_pos he he'))

theorem coordinate_projection {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) (i : Fin n) :
    (law n he).map (fun x=>x i)=gaussianReal 0 (diagVar e) := by
  let a : Fin n→ℝ := Pi.single i 1
  have ha (x : Fin n→ℝ) : a ⬝ᵥ x=x i := by simp [a,single_dotProduct]
  have h := law_projection he a
  simp_rw [ha] at h
  rw [h]
  congr 1
  apply NNReal.eq
  rw [variance_parameter,diagVar,Real.coe_toNNReal _ (diag_toeplitz_pos he he').le]
  simpa [a,Matrix.mulVec_single_one,single_dotProduct] using diag_toeplitz_uniform e i

theorem coordinate_integrable {n : ℕ} {e : ℝ} (he : 0≤e) (i : Fin n) :
    Integrable (fun x : Fin n→ℝ=>x i) (law n he) := by
  let a : Fin n→ℝ := Pi.single i 1
  have ha (x : Fin n→ℝ) : a ⬝ᵥ x=x i := by simp [a,single_dotProduct]
  have h₁ := projection_exp_integrable he a 1
  have h₂ := projection_exp_integrable he a (-1)
  simp only [ha,one_mul,neg_mul,neg_one_mul] at h₁ h₂
  apply Integrable.mono (h₁.add h₂) (measurable_pi_apply i).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    change ‖x i‖≤‖exp (x i)+exp (-x i)‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (exp_nonneg _) (exp_nonneg _))]
    rw [abs_le]
    constructor <;> linarith [add_one_le_exp (x i),add_one_le_exp (-x i),exp_nonneg (x i),exp_nonneg (-x i)])

def crossingCash (e : ℝ) : ℝ := ∫ v,max v 0 ∂gaussianReal 0 (diagVar e)

theorem coordinate_pospart_integrable {n : ℕ} {e : ℝ} (he : 0≤e) (i : Fin n) :
    Integrable (fun x : Fin n→ℝ=>max (x i) 0) (law n he) := by
  apply Integrable.mono (coordinate_integrable he i) ((measurable_pi_apply i).max measurable_const).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _))

theorem coordinate_negpart_integrable {n : ℕ} {e : ℝ} (he : 0≤e) (i : Fin n) :
    Integrable (fun x : Fin n→ℝ=>max (-(x i)) 0) (law n he) := by
  apply Integrable.mono (coordinate_integrable he i).neg (((measurable_pi_apply i).neg).max measurable_const).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    change ‖max (-(x i)) 0‖≤‖-(x i)‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _))

theorem coordinate_mean_zero {n : ℕ} {e : ℝ} (he : 0≤e) (i : Fin n) :
    (∫ x : Fin n→ℝ,x i ∂law n he)=0 := by
  have h := (projection_first_two he (Pi.single i 1)).1
  simpa only [single_dotProduct,one_mul] using h

theorem coordinate_pospart_expectation {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) (i : Fin n) :
    (∫ x : Fin n→ℝ,max (x i) 0 ∂law n he)=crossingCash e := by
  unfold crossingCash
  rw [←coordinate_projection he he' i]
  have mi : Measurable (fun x : Fin n→ℝ=>x i) := measurable_pi_apply i
  exact (integral_map mi.aemeasurable
    (f:=fun y : ℝ=>max y 0) ((measurable_id.max measurable_const).aestronglyMeasurable)).symm

theorem coordinate_negpart_expectation {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) (i : Fin n) :
    (∫ x : Fin n→ℝ,max (-(x i)) 0 ∂law n he)=crossingCash e := by
  have hI := integral_sub (coordinate_pospart_integrable he i) (coordinate_negpart_integrable he i)
  have hF (x : Fin n→ℝ) : max (x i) 0-max (-(x i)) 0=x i := by
    by_cases h : 0≤x i
    · rw [max_eq_left h,max_eq_right (by linarith)]; ring
    · have hh : x i≤0 := le_of_not_ge h
      rw [max_eq_right hh,max_eq_left (by linarith)]; ring
  simp_rw [hF] at hI
  rw [coordinate_mean_zero,coordinate_pospart_expectation he he' i] at hI
  linarith

theorem crossingCash_positive {e : ℝ} (he : 0≤e) (he' : e<1/2) : 0<crossingCash e := by
  let a : Fin 1 := 0
  have hI := coordinate_pospart_integrable he a
  rw [←coordinate_pospart_expectation he he' a]
  apply (integral_pos_iff_support_of_nonneg (fun _=>le_max_right _ _) hI).mpr
  apply pos_iff_ne_zero.mpr
  intro hZ
  let T : Set ℝ := Ioo 0 1
  have hT : MeasurableSet T := measurableSet_Ioo
  have hSub : (fun x : Fin 1→ℝ=>x a) ⁻¹' T ⊆ Function.support (fun x : Fin 1→ℝ=>max (x a) 0) := by
    intro x hx
    exact (lt_of_lt_of_le hx.1 (le_max_left _ _)).ne'
  have hz' : (law 1 he) ((fun x : Fin 1→ℝ=>x a) ⁻¹' T)=0 :=
    measure_mono_null hSub hZ
  rw [←Measure.map_apply (measurable_pi_apply a) hT,coordinate_projection he he' a] at hz'
  have hAC := gaussianReal_absolutelyContinuous' 0 (diagVar_ne_zero he he')
  have hz'' := hAC hz'
  have hn : volume T=1 := by simp [T]
  rw [hn] at hz''
  exact one_ne_zero hz''

end OneExponent.GaussianSec3
