import Mathlib.Data.Complex.ExponentialBounds
import OneExponent.GaussianSpectral
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Algebra.GeomSum
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OneExponent.GaussianAccounting

noncomputable section
namespace OneExponent.GaussianSec3
open GaussianSpectral MeasureTheory ProbabilityTheory Finset
open scoped Matrix ComplexConjugate NNReal ComplexOrder Topology
set_option maxHeartbeats 1000000

def std (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _=> gaussianReal 0 1)

instance std_probability (n : ℕ) : IsProbabilityMeasure (std n) := by unfold std; infer_instance

theorem std_integral_prod {n : ℕ} {K : Type*} [RCLike K] (f : Fin n → ℝ → K) :
    (∫ x, ∏ i, f i (x i) ∂std n) = ∏ i, ∫ u, f i u ∂gaussianReal 0 1 := by
  letI : MeasureSpace ℝ := {toMeasurableSpace := inferInstance, volume := gaussianReal 0 1}
  letI : SigmaFinite (volume : Measure ℝ) := by change SigmaFinite (gaussianReal 0 1); infer_instance
  have h := integral_fintype_prod_eq_prod (E:=fun _ : Fin n=>ℝ) (Fin n) f
  rw [volume_pi] at h
  simpa only [std] using h

theorem dot_measurable {n : ℕ} (a : Fin n→ℝ) : Measurable (fun x : Fin n→ℝ=>a ⬝ᵥ x) := by
  unfold dotProduct; fun_prop

def energySq {n : ℕ} (a : Fin n → ℝ) : ℝ≥0 :=
  ⟨∑ i,a i^2,sum_nonneg (fun _i _=>sq_nonneg _)⟩

theorem dot_standard_law {n : ℕ} (a : Fin n→ℝ) :
    (std n).map (fun x=>a ⬝ᵥ x)=gaussianReal 0 (energySq a) := by
  letI : IsProbabilityMeasure ((std n).map (fun x=>a ⬝ᵥ x)) :=
    MeasureTheory.isProbabilityMeasure_map (dot_measurable a).aemeasurable
  apply Measure.ext_of_charFun
  funext t
  have hmeas : Continuous (fun x : ℝ=>Complex.exp (↑t*↑x*Complex.I)) :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  rw [charFun_apply_real,integral_map (dot_measurable a).aemeasurable hmeas.measurable.aestronglyMeasurable,
    charFun_gaussianReal]
  have hF (x : Fin n → ℝ) :
      Complex.exp (↑t*↑(a ⬝ᵥ x)*Complex.I) =
        ∏ j, Complex.exp (↑(t*a j)*↑(x j)*Complex.I) := by
    rw [←Complex.exp_sum]
    congr 1
    simp only [dotProduct, Complex.ofReal_sum, mul_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    push_cast; ring
  simp_rw [hF]
  rw [std_integral_prod (f:=fun (i : Fin n) (u : ℝ) => Complex.exp (↑(t*a i)*↑u*Complex.I))]
  have hJ (i : Fin n) :
      (∫ u : ℝ, Complex.exp (↑(t*a i)*↑u*Complex.I) ∂gaussianReal 0 1) =
        -0+Complex.exp (-((↑(t*a i):ℂ)^2/2)) := by
    rw [neg_zero,zero_add,← charFun_apply_real,charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp_rw [hJ,neg_zero,zero_add]
  rw [←Complex.exp_sum]
  congr 1
  simp only [energySq,NNReal.coe_mk,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
  calc
    _ = ∑ i : Fin n, (-(↑t : ℂ)^2/2)*(↑(a i):ℂ)^2 := by
      apply sum_congr rfl
      intro i _; ring
    _ = _ := by rw [←mul_sum]; push_cast; ring

def wave {n : ℕ} (i : Fin n) (t : ℝ) : ℂ := z t^i.val

theorem wave_cont {n : ℕ} (i : Fin n) : Continuous (wave i) := cz.pow _

def toeplitz (e : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  gram e wave wave

theorem spectral_var_eq_covariance (e : ℝ) (f : ℝ→ℂ) :
    covariance e f f=GaussianSpectral.variance e f := by
  simp [covariance, GaussianSpectral.variance,←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_mul,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq, ←Complex.ofReal_pow]

theorem covariance_symm (e : ℝ) (f g : ℝ→ℂ) : covariance e f g=covariance e g f := by
  unfold covariance
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by simp [Complex.mul_re, mul_comm,add_comm])

theorem toeplitz_form {n : ℕ} {e : ℝ} (he : 0≤e) (a : Fin n→ℝ) :
    a ⬝ᵥ (toeplitz e n *ᵥ a)=GaussianSpectral.variance e (lin a wave) := by
  rw [←spectral_var_eq_covariance]
  exact (gram_form he a a _ _ wave_cont wave_cont).symm

theorem toeplitz_psd (n : ℕ) {e : ℝ} (he : 0≤e) : (toeplitz e n).PosSemidef := by
  constructor
  · rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,toeplitz,gram]
    exact covariance_symm e (wave j) (wave i)
  · intro a
    change 0≤a ⬝ᵥ (toeplitz e n *ᵥ a)
    rw [toeplitz_form he a]
    exact div_nonneg (integral_nonneg (fun _=>mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))
      Real.two_pi_pos.le

theorem toeplitz_diag {n : ℕ} (e : ℝ) (i : Fin n) :
    toeplitz e n i i = (∫ t,w e t ∂GaussianSpectral.μ)/(2*Real.pi) := by
  rw [toeplitz,gram,spectral_var_eq_covariance]
  simp only [GaussianSpectral.variance,wave,norm_pow,nz,one_pow,one_mul]

def rootMatrix (n : ℕ) {e : ℝ} (he : 0≤e) : Matrix (Fin n) (Fin n) ℝ :=
  (toeplitz_psd n he).sqrt

theorem rootMatrix_symm (n : ℕ) {e : ℝ} (he : 0≤e) :
    (rootMatrix n he)ᵀ=rootMatrix n he :=
  (toeplitz_psd n he).posSemidef_sqrt.isHermitian

theorem rootMatrix_sq (n : ℕ) {e : ℝ} (he : 0≤e) :
    rootMatrix n he*rootMatrix n he=toeplitz e n :=
  (toeplitz_psd n he).sqrt_mul_self

def law (n : ℕ) {e : ℝ} (he : 0≤e) : Measure (Fin n→ℝ) :=
  (std n).map (fun x=>rootMatrix n he *ᵥ x)

theorem matrix_action_measurable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun x=>M *ᵥ x) := by
  apply measurable_pi_lambda
  intro i
  exact dot_measurable (M i)

instance law_probability (n : ℕ) {e : ℝ} (he : 0≤e) : IsProbabilityMeasure (law n he) :=
  MeasureTheory.isProbabilityMeasure_map (matrix_action_measurable _).aemeasurable

theorem variance_parameter {n : ℕ} {e : ℝ} (he : 0≤e) (a : Fin n→ℝ) :
    (energySq (rootMatrix n he *ᵥ a):ℝ)=a ⬝ᵥ (toeplitz e n *ᵥ a) := by
  let M := rootMatrix n he
  calc
    _ = (M *ᵥ a) ⬝ᵥ (M *ᵥ a) := by simp [energySq,dotProduct,pow_two,M]
    _ = a ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ a)) := by rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,dotProduct_comm]
    _ = _ := by rw [rootMatrix_symm, Matrix.mulVec_mulVec,rootMatrix_sq]

theorem law_projection {n : ℕ} {e : ℝ} (he : 0≤e) (a : Fin n→ℝ) :
    (law n he).map (fun x=>a ⬝ᵥ x) = gaussianReal 0 (energySq (rootMatrix n he *ᵥ a)) := by
  rw [law,Measure.map_map (dot_measurable _) (matrix_action_measurable _)]
  have hh : ((fun x=>a ⬝ᵥ x) ∘ fun x=>rootMatrix n he *ᵥ x) =
      (fun x=>(rootMatrix n he *ᵥ a) ⬝ᵥ x) := by
    funext x
    change (a ⬝ᵥ (rootMatrix n he *ᵥ x))=_
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,rootMatrix_symm]
  rw [hh,dot_standard_law]

theorem projection_mgf {n : ℕ} {e : ℝ} (he : 0≤e) (a : Fin n→ℝ) (t : ℝ) :
    mgf (fun x=>a ⬝ᵥ x) (law n he) t =
      Real.exp ((a ⬝ᵥ (toeplitz e n *ᵥ a))*t^2/2) := by
  rw [mgf_gaussianReal (law_projection he a),variance_parameter he a,zero_mul,zero_add]

end OneExponent.GaussianSec3

namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Set Real Filter Finset
open scoped Matrix NNReal Topology

theorem projection_exp_integrable {n : ℕ} {e : ℝ} (he : 0≤e) (a : Fin n→ℝ) (t : ℝ) :
    Integrable (fun x=>exp (t*(a ⬝ᵥ x))) (law n he) := by
  by_contra h
  have hh : mgf (fun x=>a ⬝ᵥ x) (law n he) t=0 := integral_undef h
  rw [projection_mgf he a t] at hh
  exact (exp_ne_zero _) hh

theorem projection_exp_set {n : ℕ} {e : ℝ} (he : 0≤e) (a : Fin n→ℝ) :
    integrableExpSet (fun x=>a ⬝ᵥ x) (law n he)=univ :=
  Set.eq_univ_of_forall (projection_exp_integrable he a)

theorem projection_first_two {n : ℕ} {e : ℝ} (he : 0≤e) (a : Fin n→ℝ) :
    (∫ x, a ⬝ᵥ x ∂law n he)=0 ∧
      (∫ x, (a ⬝ᵥ x)^2 ∂law n he)=a ⬝ᵥ (toeplitz e n *ᵥ a) := by
  let q := a ⬝ᵥ (toeplitz e n *ᵥ a)
  have hInt : 0∈interior (integrableExpSet (fun x=>a ⬝ᵥ x) (law n he)) := by
    rw [projection_exp_set he a,interior_univ]; trivial
  have hM : mgf (fun x=>a ⬝ᵥ x) (law n he) = (fun t=>exp (q*t^2/2)) :=
    funext (projection_mgf he a)
  have hD (t : ℝ) : HasDerivAt (fun t=>exp (q*t^2/2)) (q*t*exp (q*t^2/2)) t := by
    convert ((((hasDerivAt_id t).pow 2).const_mul q).div_const 2).exp using 1
    simp only [id_eq]; ring
  constructor
  · rw [← deriv_mgf_zero hInt,hM,(hD 0).deriv]; simp
  · have hDD : deriv (fun t=>exp (q*t^2/2)) = (fun t=>q*t*exp (q*t^2/2)) :=
      funext (fun t=>(hD t).deriv)
    have hZ : HasDerivAt (fun t=>q*t*exp (q*t^2/2)) q 0 := by
      convert (((hasDerivAt_id (0:ℝ)).const_mul q).mul (hD 0)) using 1
      simp
    change (∫ x, ((fun y => a ⬝ᵥ y)^2) x ∂law n he) = _
    rw [← iteratedDeriv_mgf_zero hInt 2,hM,iteratedDeriv_succ',iteratedDeriv_one,hDD,hZ.deriv]

theorem projection_upper_tail {n : ℕ} {e : ℝ} (he : 0≤e) (a : Fin n→ℝ)
    (u : ℝ) {t : ℝ} (ht : 0≤t) :
    (law n he).real {x | u≤a ⬝ᵥ x} ≤
      exp (-t*u+(a ⬝ᵥ (toeplitz e n *ᵥ a))*t^2/2) := by
  have h := measure_ge_le_exp_mul_mgf u ht (projection_exp_integrable he a t)
  rw [projection_mgf he a t,← exp_add] at h
  exact h

theorem projection_lower_tail {n : ℕ} {e : ℝ} (he : 0≤e) (a : Fin n→ℝ)
    (u : ℝ) {t : ℝ} (ht : t≤0) :
    (law n he).real {x | a ⬝ᵥ x≤u} ≤
      exp (-t*u+(a ⬝ᵥ (toeplitz e n *ᵥ a))*t^2/2) := by
  have h := measure_le_le_exp_mul_mgf u ht (projection_exp_integrable he a t)
  rw [projection_mgf he a t,← exp_add] at h
  exact h

end OneExponent.GaussianSec3

namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Set Real Filter Finset
open scoped Matrix Topology
set_option maxHeartbeats 1000000

def maxAbs {m n : ℕ} (hm : 0<m) (A : Fin m → Fin n→ℝ) (x : Fin n→ℝ) :=
  univ.sup' ⟨⟨0,hm⟩,mem_univ _⟩ (fun i=>|A i ⬝ᵥ x|)

theorem le_maxAbs {m n : ℕ} {hm : 0<m} (A : Fin m → Fin n→ℝ) (x : Fin n→ℝ) (i : Fin m) :
    |A i ⬝ᵥ x|≤maxAbs hm A x := by
  exact le_sup' (fun i=>|A i ⬝ᵥ x|) (mem_univ i)

theorem maxAbs_nonneg {m n : ℕ} {hm : 0<m} (A : Fin m → Fin n→ℝ) (x : Fin n→ℝ) :
    0≤maxAbs hm A x := (abs_nonneg _).trans (le_maxAbs A x ⟨0,hm⟩)

theorem maxAbs_measurable {m n : ℕ} {hm : 0<m} (A : Fin m → Fin n→ℝ) :
    Measurable (maxAbs hm A) := by
  have h : Measurable ((univ : Finset (Fin m)).sup' ⟨⟨0,hm⟩,mem_univ _⟩ (fun i x=>|A i ⬝ᵥ x|)) :=
    Finset.measurable_sup' _ (fun i _ => (dot_measurable (A i)).abs)
  convert h using 1
  funext x; rw [Finset.sup'_apply]; rfl

def expPile {m n : ℕ} (A : Fin m→Fin n→ℝ) (t : ℝ) (x : Fin n→ℝ) :=
  ∑ i, (exp (t*(A i ⬝ᵥ x))+exp (-t*(A i ⬝ᵥ x)))

theorem expPile_integrable {m n : ℕ} {e : ℝ} (he : 0≤e) (A : Fin m→Fin n→ℝ) (t : ℝ) :
    Integrable (expPile A t) (law n he) := by
  exact integrable_finset_sum _ (fun i _=>(projection_exp_integrable he (A i) t).add
    (projection_exp_integrable he (A i) (-t)))

theorem exp_maxAbs_le_pile {m n : ℕ} {hm : 0<m} (A : Fin m→Fin n→ℝ) {t : ℝ} (_ht : 0≤t)
    (x : Fin n→ℝ) : exp (t*maxAbs hm A x)≤expPile A t x := by
  obtain ⟨i,hi,hE⟩ := exists_mem_eq_sup' ⟨⟨0,hm⟩,mem_univ _⟩ (fun i=>|A i ⬝ᵥ x|)
  change maxAbs hm A x=|A i ⬝ᵥ x| at hE
  rw [hE]
  have hp : exp (t*|A i ⬝ᵥ x|)≤exp (t*(A i ⬝ᵥ x))+exp (-t*(A i ⬝ᵥ x)) := by
    rcases le_total 0 (A i ⬝ᵥ x) with h | h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le
  apply hp.trans
  exact single_le_sum (f:=fun j=>exp (t*(A j ⬝ᵥ x))+exp (-t*(A j ⬝ᵥ x)))
      (fun j _=>add_nonneg (exp_pos _).le (exp_pos _).le) hi

theorem maxAbs_integrable {m n : ℕ} {hm : 0<m} {e : ℝ} (he : 0≤e) (A : Fin m→Fin n→ℝ) :
    Integrable (maxAbs hm A) (law n he) := by
  apply Integrable.mono (expPile_integrable he A 1) (maxAbs_measurable A).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x=>by
    rw [norm_of_nonneg (maxAbs_nonneg A x),norm_of_nonneg
      (show 0≤expPile A 1 x from sum_nonneg (fun i _=>add_nonneg (exp_pos _).le (exp_pos _).le))]
    exact (by linarith [add_one_le_exp (maxAbs hm A x)] : maxAbs hm A x≤exp (maxAbs hm A x)).trans (by simpa using exp_maxAbs_le_pile A (t:=1) zero_le_one x))

theorem integral_expPile_le {m n : ℕ} {e : ℝ} (he : 0≤e) (A : Fin m→Fin n→ℝ)
    {σ : ℝ} (hv : ∀ i, A i ⬝ᵥ (toeplitz e n *ᵥ A i)≤σ^2) (t : ℝ) :
    (∫ x, expPile A t x ∂law n he)≤(2*(m:ℝ))*exp (σ^2*t^2/2) := by
  unfold expPile
  rw [integral_finset_sum univ (f:=fun i x=>exp (t*(A i ⬝ᵥ x))+exp (-t*(A i ⬝ᵥ x)))
    (fun i _ => (projection_exp_integrable he (A i) t).add (projection_exp_integrable he (A i) (-t)))]
  have h (i : Fin m) : (∫ x, exp (t*(A i ⬝ᵥ x))+exp (-t*(A i ⬝ᵥ x)) ∂law n he) ≤
      2*exp (σ^2*t^2/2) := by
    rw [integral_add (projection_exp_integrable he (A i) t) (projection_exp_integrable he (A i) (-t))]
    change mgf (fun x=>A i ⬝ᵥ x) (law n he) t + mgf (fun x=>A i ⬝ᵥ x) (law n he) (-t)≤_
    rw [projection_mgf,projection_mgf,neg_sq]
    have hh := exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hv i) (sq_nonneg t)) (by norm_num : (0:ℝ)≤2))
    linarith
  exact (sum_le_sum (fun i _=>h i)).trans_eq (by simp [nsmul_eq_mul]; ring)

theorem expectation_maxAbs {m n : ℕ} {e : ℝ} (he : 0≤e) (hm : 2≤m)
    (A : Fin m→Fin n→ℝ) {σ : ℝ} (hσ : 0<σ)
    (hv : ∀ i, A i ⬝ᵥ (toeplitz e n *ᵥ A i)≤σ^2) :
    (∫ x, maxAbs (show 0<m by omega) A x ∂law n he)≤(5/2)*σ*sqrt (log (2*(m:ℝ))) := by
  let L := log (2*(m:ℝ))
  let R := sqrt L
  have hM : (2:ℝ)≤m := by exact_mod_cast hm
  have hL : 1≤L := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have he1 := Real.exp_one_lt_d9
    linarith
  have hR : 1≤R := by simpa [R] using sqrt_le_sqrt hL
  have hR2 : R^2=L := sq_sqrt (by linarith)
  let r := R/σ
  let u := (3/2:ℝ)*σ*R
  have hr : 0<r := by dsimp [r]; positivity
  have hu : 0≤u := by dsimp [u]; positivity
  let C := (exp (-r*u))/r
  have hC : 0≤C := div_nonneg (exp_pos _).le hr.le
  have hpoint (x : Fin n→ℝ) :
      maxAbs (show 0<m by omega) A x ≤ u+C*expPile A r x := by
    have h1 : r*(maxAbs (show 0<m by omega) A x-u)≤exp (r*(maxAbs (show 0<m by omega) A x-u)) := by
      linarith [add_one_le_exp (r*(maxAbs (show 0<m by omega) A x-u))]
    have h3 := div_le_div_of_nonneg_right (exp_maxAbs_le_pile (hm:=show 0<m by omega) A hr.le x) (exp_pos (r*u)).le
    have h4 := div_le_div_of_nonneg_right h3 hr.le
    have h2 := div_le_div_of_nonneg_right h1 hr.le
    rw [show r*(maxAbs (show 0<m by omega) A x-u)/r = maxAbs (show 0<m by omega) A x-u by
      field_simp [hr.ne'],mul_sub,exp_sub] at h2
    have hh := h2.trans h4
    have hE : expPile A r x/exp (r*u)/r = C*expPile A r x := by
      unfold C; rw [show -r*u= -(r*u) by ring,exp_neg]; ring
    rw [hE] at hh
    linarith
  have hInt := integral_mono (maxAbs_integrable (hm:=show 0<m by omega) he A)
    ((integrable_const u).add ((expPile_integrable he A r).const_mul C)) hpoint
  dsimp only [Pi.add_apply,Pi.mul_apply] at hInt
  rw [integral_add (integrable_const u) ((expPile_integrable he A r).const_mul C),
    integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul] at hInt
  have hProd := mul_le_mul_of_nonneg_left (integral_expPile_le he A hv r) hC
  have hArg : -r*u+σ^2*r^2/2 = -L := by
    dsimp [r,u]
    field_simp [hσ.ne']
    nlinarith [congrArg (fun v : ℝ=>v*σ^2) hR2]
  have hUnit : C*((2*(m:ℝ))*exp (σ^2*r^2/2))=1/r := by
    dsimp [C]
    calc
      _ = (2*(m:ℝ))*exp (-r*u+σ^2*r^2/2)/r := by rw [exp_add]; ring
      _ = _ := by
        rw [hArg,exp_neg,show exp L=2*(m:ℝ) by exact exp_log (by positivity),mul_inv_cancel₀ (by positivity : (2*(m:ℝ))≠0)]
  rw [hUnit] at hProd
  have hInv : 1/r≤σ*R := by
    apply (div_le_iff₀ hr).mpr
    dsimp [r]
    have heq : σ*R*(R/σ)=R^2 := by field_simp [hσ.ne']; ring
    rw [heq,hR2]; exact hL
  change (∫ x, maxAbs (show 0<m by omega) A x ∂law n he) ≤ (5/2)*σ*R
  have hf := hInt.trans (add_le_add_left (hProd.trans hInv) u)
  exact hf.trans_eq (by dsimp [u]; ring)

end OneExponent.GaussianSec3

namespace OneExponent.GaussianSec3
open GaussianSpectral Complex MeasureTheory Set Finset Filter
open scoped ComplexConjugate Matrix Topology
set_option maxHeartbeats 1000000

theorem conj_z_mul (t : ℝ) : conj (z t)*z t=1 := by
  rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,nz]
  norm_num

theorem conj_pow_times_pow (t : ℝ) {i j : ℕ} (h : i≤j) :
    conj (z t^i)*z t^j=z t^(j-i) := by
  rw [map_pow,← Nat.add_sub_of_le h,pow_add,←mul_assoc,←mul_pow,conj_z_mul,one_pow,one_mul]
  congr 1
  omega

theorem z_pow_integral (k : ℕ) (hk : 0<k) :
    (∫ t, z t^k ∂GaussianSpectral.μ)=0 := by
  let f (v : ℂ) := v^(k-1)
  have h := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    (f:=f) (c:=0) (s:=∅) (show (0:ℝ) ≤ 1 by norm_num) countable_empty
    (by fun_prop) (by intro x hx; exact (differentiableAt_id'.pow _))
  rw [circleIntegral_def_Icc] at h
  have h' : Complex.I*(∫ t,z t^k ∂GaussianSpectral.μ)=0 := by
    rw [←integral_const_mul]
    convert h using 1
    apply integral_congr_ae
    filter_upwards with t
    simp only [deriv_circleMap,smul_eq_mul,z,f]
    have hh : (circleMap 0 1 t)^k = (circleMap 0 1 t)^(k-1)*circleMap 0 1 t := by
      conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
    rw [hh]
    ring
  exact (mul_eq_zero.mp h').resolve_left I_ne_zero

theorem fourier_orthogonal {n : ℕ} (i j : Fin n) :
    (∫ t,conj (wave i t)*wave j t ∂GaussianSpectral.μ) =
      if i=j then ((2*Real.pi:ℝ):ℂ) else (0:ℂ) := by
  by_cases hij : i=j
  · subst j
    simp only [if_pos rfl]
    have hh (t : ℝ) : conj (wave i t)*wave i t=1 := by simp [wave,map_pow,← mul_pow,conj_z_mul]
    simp only [hh,integral_const,smul_eq_mul,mul_one,GaussianSpectral.μ,Measure.restrict_apply_univ,
      measureReal_def,Real.volume_Icc,sub_zero]
    norm_num [Real.two_pi_pos.le]
  · rw [if_neg hij]
    by_cases h : i.val≤j.val
    · have hh : 0 < j.val-i.val := by
        have h' : i.val≠j.val := fun he=>hij (Fin.ext he)
        omega
      simpa only [wave,conj_pow_times_pow _ h] using z_pow_integral (j.val-i.val) hh
    · have he : j.val ≤ i.val := by omega
      have hh : 0 < i.val-j.val := by omega
      have hf (t : ℝ) : conj (wave i t)*wave j t=conj (z t^(i.val-j.val)) := by
        have hx := congrArg (fun z : ℂ=>conj z) (conj_pow_times_pow t he)
        simpa [wave,mul_comm] using hx
      simp_rw [hf]
      calc
        _ = conj (∫ t,z t^(i.val-j.val) ∂GaussianSpectral.μ) := integral_conj
        _ = _ := by rw [z_pow_integral _ hh,map_zero]

theorem fourier_extract {n : ℕ} (a : Fin n→ℝ) (i : Fin n) :
    (∫ t, conj (wave i t)*lin a wave t ∂GaussianSpectral.μ) = (2*Real.pi:ℝ)*(a i:ℂ) := by
  simp only [lin,mul_sum]
  rw [integral_finset_sum (μ:=GaussianSpectral.μ) univ (f:=fun j t=>conj (wave i t)*((a j:ℂ)*wave j t))
    (fun j _=>((continuous_conj.comp (wave_cont i)).mul (continuous_const.mul (wave_cont j))).integrableOn_Icc)]
  have hh (j : Fin n) : (∫ t, conj (wave i t)*((a j:ℂ)*wave j t) ∂GaussianSpectral.μ) =
      (a j:ℂ)*(if i=j then ((2*Real.pi:ℝ):ℂ) else (0:ℂ)) := by
    calc
      _ = (∫ t, (a j:ℂ)*(conj (wave i t)*wave j t) ∂GaussianSpectral.μ) := by
        apply integral_congr_ae; exact Filter.Eventually.of_forall (fun t=>by ring)
      _ = _ := by rw [integral_const_mul,fourier_orthogonal]
  simp_rw [hh]
  simp [mul_ite,mul_comm]

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open GaussianSpectral MeasureTheory Set Real Finset Filter
open scoped ComplexConjugate Topology
set_option maxHeartbeats 1000000

def chord (t : ℝ) : ℝ := ‖(1:ℂ)-z t‖

theorem exp_z (t : ℝ) : z t=Complex.exp ((t:ℂ)*Complex.I) := by
  simp [z,circleMap]

theorem chord_formula (t : ℝ) : chord t=2*|sin (t/2)| := by
  have h : chord t ^ 2=(2*|sin (t/2)|)^2 := by
    rw [chord,Complex.sq_norm,Complex.normSq_apply, exp_z]
    simp [Complex.exp_re,Complex.exp_im,mul_pow,sq_abs]
    have hc := cos_two_mul (t/2)
    rw [show 2*(t/2)=t by ring] at hc
    nlinarith [sin_sq_add_cos_sq t,sin_sq_add_cos_sq (t/2)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

theorem chord_mirror (t : ℝ) : chord (2*π-t)=chord t := by
  rw [chord_formula,chord_formula,show (2*π-t)/2=π-t/2 by ring,sin_pi_sub]

theorem chord_bound_half {t : ℝ} (ht : t∈Icc 0 π) :
    2/π*t≤chord t ∧ chord t≤t := by
  have h0 : 0≤t/2 := by linarith [ht.1]
  have h1 : t/2≤π/2 := by linarith [ht.2]
  have hS : 0≤sin (t/2) := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [ht.2,pi_pos])
  rw [chord_formula,abs_of_nonneg hS]
  constructor
  · linarith [mul_le_sin h0 h1]
  · linarith [sin_le h0]

def edgeDist (t : ℝ) : ℝ := min t (2*π-t)

theorem chord_bound {t : ℝ} (ht : t∈Icc 0 (2*π)) :
    2/π*edgeDist t≤chord t ∧ chord t≤edgeDist t := by
  by_cases hh : t≤π
  · simpa [edgeDist,min_eq_left (show t≤2*π-t by linarith)] using chord_bound_half ⟨ht.1,hh⟩
  · have h' : 2*π-t∈Icc 0 π := ⟨by linarith [ht.2],by linarith⟩
    simpa [edgeDist,min_eq_right (show 2*π-t≤t by linarith),chord_mirror] using chord_bound_half h'

theorem chord_pos {t : ℝ} (ht : t∈Ioo 0 (2*π)) : 0<chord t := by
  have h := (chord_bound (Set.Ioo_subset_Icc_self ht)).1
  have hp : 0<edgeDist t := lt_min ht.1 (sub_pos.mpr ht.2)
  exact (mul_pos (div_pos (by norm_num) pi_pos) hp).trans_le h

theorem edge_rpow_integrable {r : ℝ} (hr : -1<r) :
    IntegrableOn (fun t => (edgeDist t)^r) (Icc 0 (2*π)) := by
  have h : IntervalIntegrable (fun t : ℝ=>t^r) volume 0 π := by
    exact intervalIntegral.intervalIntegrable_rpow' hr
  have hr' : IntervalIntegrable (fun t : ℝ=>(2*π-t)^r) volume π (2*π) := by
    have hh := h.comp_sub_left (2*π)
    convert hh.symm using 1 <;> ring
  have h₁ : IntegrableOn (fun t=>(edgeDist t)^r) (Icc 0 π) := by
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le pi_pos.le).mp h).congr_fun _ measurableSet_Icc
    intro t ht
    have hm : t≤2*π-t := by linarith [ht.2]
    simp [edgeDist,min_eq_left hm]
  have h₂ : IntegrableOn (fun t=>(edgeDist t)^r) (Icc π (2*π)) := by
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mp hr').congr_fun _ measurableSet_Icc
    intro t ht
    have hm : 2*π-t≤t := by linarith [ht.1]
    simp [edgeDist,min_eq_right hm]
  rw [←Icc_union_Icc_eq_Icc pi_pos.le (by linarith [pi_pos])]
  exact h₁.union h₂

theorem inverse_chord_integrable {β : ℝ} (h₀ : 0≤β) (h₁ : β<1) :
    Integrable (fun t=>chord t^(-β)) GaussianSpectral.μ := by
  have hdensity : GaussianSpectral.μ = volume.restrict (Ioo (0:ℝ) (2*π)) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  rw [hdensity]
  have hF : Integrable (fun t=>edgeDist t^(-β)) (volume.restrict (Ioo 0 (2*π))) :=
    Integrable.mono_measure (edge_rpow_integrable (r:= -β) (by linarith)) (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
  refine Integrable.mono (hF.const_mul ((2/π:ℝ)^(-β))) ?_ ?_
  · exact (((continuous_const.sub cz).norm.measurable).pow_const _).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (fun t ht => ?_))
    have hd : 0<edgeDist t := lt_min ht.1 (sub_pos.mpr ht.2)
    have hf : 0<(2/π:ℝ) := div_pos (by norm_num) pi_pos
    have h := rpow_le_rpow_of_exponent_nonpos (mul_pos hf hd) (chord_bound (Set.Ioo_subset_Icc_self ht)).1
      (neg_nonpos.mpr h₀)
    rw [mul_rpow hf.le hd.le] at h
    simpa only [Real.norm_of_nonneg (rpow_nonneg (chord_pos ht).le _),
      Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hf.le _) (rpow_nonneg hd.le _))] using h

def geom (l : ℕ) (t : ℝ) : ℂ := ∑ j ∈ range l, z t^j

theorem geom_norm_le (l : ℕ) (t : ℝ) : ‖geom l t‖≤(l:ℝ) := by
  unfold geom
  have h := norm_sum_le (range l) (fun j=>z t^j)
  simpa [norm_pow,nz] using h

theorem chord_geom_bound (l : ℕ) (t : ℝ) : chord t*‖geom l t‖ ≤2 := by
  have hh : (1-z t)*geom l t=1-z t^l := by
    unfold geom; linear_combination -(mul_geom_sum (z t) l)
  rw [chord,←norm_mul,hh]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,nz,one_pow,norm_one]; norm_num)

end OneExponent.GaussianSec3

namespace OneExponent.GaussianSec3
open GaussianSpectral MeasureTheory Set Real Finset
open scoped Topology
set_option maxHeartbeats 1000000

def simpleEnvelope (e L x : ℝ) : ℝ :=
  if x≤1/L then L^2*x^(2*e) else π^2*x^(2*e-2)

def spectralEnvelope (e L t : ℝ) : ℝ := simpleEnvelope e L (edgeDist t)

theorem envelope_pointwise {e : ℝ} (he : 0≤e) {l : ℕ} (hl : 1≤l)
    {t : ℝ} (ht : t∈Icc 0 (2*π)) :
    ‖geom l t‖^2*w e t≤spectralEnvelope e l t := by
  have hlR : (1:ℝ)≤l := by exact_mod_cast hl
  have hlP : (0:ℝ)<l := by positivity
  have hdist : 0≤edgeDist t := le_min ht.1 (sub_nonneg.mpr ht.2)
  have hch := chord_bound ht
  have hpow : w e t ≤ edgeDist t^(2*e) :=
    rpow_le_rpow (norm_nonneg _) hch.2 (by linarith)
  unfold spectralEnvelope simpleEnvelope
  split
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (geom_norm_le _ _) 2) hpow
      (rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  · next h =>
    have hd : 0<edgeDist t := (one_div_pos.mpr hlP).trans (not_le.mp h)
    have h₁ : (2/π*edgeDist t)*‖geom l t‖≤2 :=
      (mul_le_mul_of_nonneg_right hch.1 (norm_nonneg _)).trans (chord_geom_bound l t)
    have h₂ : ‖geom l t‖≤π/edgeDist t := by
      rw [le_div_iff₀ hd]
      have heq : (2/π*edgeDist t)*‖geom l t‖ = (2/π)*(‖geom l t‖*edgeDist t) := by ring
      rw [heq] at h₁
      have hm := mul_le_mul_of_nonneg_left h₁ pi_pos.le
      have hC : π*(2/π)=2 := by field_simp [pi_pos.ne']
      rw [←mul_assoc,hC] at hm
      linarith
    have hm := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) hpow
      (rpow_nonneg (norm_nonneg _) _) (by positivity : 0≤(π/edgeDist t)^2)
    apply hm.trans_eq
    rw [div_pow]
    have Hr : (edgeDist t)^2=(edgeDist t)^(2:ℝ) := by rw [rpow_two]
    rw [Hr, rpow_sub hd]
    ring

theorem integral_simpleEnvelope {e L : ℝ} (he : 0≤e) (he' : e<1/2) (hL : 1≤L) :
    IntervalIntegrable (simpleEnvelope e L) volume 0 π ∧
      (∫ x in (0:ℝ)..π,simpleEnvelope e L x)≤
        (1/(2*e+1)+π^2/(1-2*e))*L^(1-2*e) := by
  let a := 1/L
  have hLP : 0<L := by linarith
  have ha : 0<a := one_div_pos.mpr hLP
  have haπ : a≤π := (div_le_iff₀ hLP).mpr (by nlinarith [pi_gt_three])
  have h₁I : IntervalIntegrable (fun x=>L^2*x^(2*e)) volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' (r:=2*e) (by linarith)).const_mul _
  have hNZ : (0:ℝ)∉Set.uIcc a π := by
    rw [uIcc_of_le haπ]
    intro h; exact not_le_of_gt ha h.1
  have h₂I : IntervalIntegrable (fun x=>π^2*x^(2*e-2)) volume a π :=
    (intervalIntegral.intervalIntegrable_rpow (r:=2*e-2) (Or.inr hNZ)).const_mul _

  have heq1 : Set.EqOn (simpleEnvelope e L) (fun x=>L^2*x^(2*e)) (Ioc 0 a) :=
    fun x hx=>if_pos hx.2
  have heq2 : Set.EqOn (simpleEnvelope e L) (fun x=>π^2*x^(2*e-2)) (Ioc a π) :=
    fun x hx=>if_neg (not_le_of_gt hx.1)
  have hs₁ : IntervalIntegrable (simpleEnvelope e L) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    exact h₁I.1.congr_fun (fun x hx=>(heq1 hx).symm) measurableSet_Ioc
  have hs₂ : IntervalIntegrable (simpleEnvelope e L) volume a π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haπ]
    exact h₂I.1.congr_fun (fun x hx=>(heq2 hx).symm) measurableSet_Ioc
  refine ⟨hs₁.trans hs₂,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals hs₁ hs₂]
  have he1 : (∫ x in (0:ℝ)..a,simpleEnvelope e L x) = L^2 * (a^(2*e+1)/(2*e+1)) := by
    rw [intervalIntegral.integral_of_le ha.le,
      setIntegral_congr_fun measurableSet_Ioc heq1,
      ←intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1<2*e)),zero_rpow (by linarith),sub_zero]
  have he2 : (∫ x in a..π,simpleEnvelope e L x) = π^2*((π^(2*e-1)-a^(2*e-1))/(2*e-1)) := by
    rw [intervalIntegral.integral_of_le haπ,
      setIntegral_congr_fun measurableSet_Ioc heq2,
      ←intervalIntegral.integral_of_le haπ,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith,hNZ⟩)]
    ring_nf
  have hA : L^2*a^(2*e+1)=L^(1-2*e) := by
    rw [show a=L⁻¹ by simp [a,one_div], inv_rpow hLP.le,← rpow_neg hLP.le,←rpow_two L,←rpow_add hLP]
    congr 1; ring
  have hB : a^(2*e-1)=L^(1-2*e) := by
    rw [show a=L⁻¹ by simp [a,one_div],inv_rpow hLP.le,←rpow_neg hLP.le]; congr 1; ring
  rw [he1,he2,←mul_div_assoc, hA, hB]
  have hh : π^(2*e-1)-L^(1-2*e) ≥ -L^(1-2*e) := by linarith [rpow_nonneg pi_pos.le (2*e-1)]
  have ha' : (π^(2*e-1)-L^(1-2*e))/(2*e-1) ≤ L^(1-2*e)/(1-2*e) := by
    have hden : 0<1-2*e := by linarith
    rw [show 2*e-1= -(1-2*e) by ring,div_neg_eq_neg_div]
    rw [← neg_div,div_le_div_iff_of_pos_right hden]
    linarith [rpow_nonneg pi_pos.le (-(1-2*e))]
  have hC := mul_le_mul_of_nonneg_left ha' (sq_nonneg π)
  linarith only [hC,show L^(1-2*e)/(2*e+1) + π^2*(L^(1-2*e)/(1-2*e)) =
    (1/(2*e+1)+π^2/(1-2*e))*L^(1-2*e) by ring]

theorem envelope_whole {e L : ℝ} (he : 0≤e) (he' : e<1/2) (hL : 1≤L) :
    Integrable (spectralEnvelope e L) GaussianSpectral.μ ∧
      (∫ t,spectralEnvelope e L t ∂GaussianSpectral.μ)≤
        2*(1/(2*e+1)+π^2/(1-2*e))*L^(1-2*e) := by
  obtain ⟨hi,hb⟩ := integral_simpleEnvelope he he' hL
  have hrev : IntervalIntegrable (fun t=>simpleEnvelope e L (2*π-t)) volume π (2*π) := by
    have h := hi.comp_sub_left (2*π)
    convert h.symm using 1 <;> ring
  have hL' : IntervalIntegrable (spectralEnvelope e L) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
    apply hi.1.congr_fun _ measurableSet_Ioc
    intro t ht
    simp [spectralEnvelope,edgeDist,min_eq_left (show t≤2*π-t by linarith [ht.2])]
  have hR' : IntervalIntegrable (spectralEnvelope e L) volume π (2*π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos] : π≤2*π)]
    apply hrev.1.congr_fun _ measurableSet_Ioc
    intro t ht
    simp [spectralEnvelope,edgeDist,min_eq_right (show 2*π-t≤t by linarith [ht.1])]
  have hTwo : 0≤2*π := Real.two_pi_pos.le
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hTwo).mp (hL'.trans hR'),?_⟩
  change (∫ t in Icc 0 (2*π), spectralEnvelope e L t) ≤ _
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hTwo,
    ←intervalIntegral.integral_add_adjacent_intervals hL' hR']
  have hEqL : (∫ t in (0:ℝ)..π,spectralEnvelope e L t)=∫ t in (0:ℝ)..π,simpleEnvelope e L t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le pi_pos.le] at ht
    simp [spectralEnvelope,edgeDist,min_eq_left (show t≤2*π-t by linarith [ht.2])]
  have hEqR : (∫ t in π..(2*π),spectralEnvelope e L t)=∫ t in (0:ℝ)..π,simpleEnvelope e L t := by
    calc
      _ = ∫ t in π..(2*π),simpleEnvelope e L (2*π-t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith [pi_pos] : π≤2*π)] at ht
        simp [spectralEnvelope,edgeDist,min_eq_right (show 2*π-t≤t by linarith [ht.1])]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left,sub_self,show 2*π-π=π by ring]
  rw [hEqL,hEqR]
  linarith

def windowConst (e : ℝ) := (1/(2*e+1)+π^2/(1-2*e))/π

theorem geom_variance_bound {e : ℝ} (he : 0≤e) (he' : e<1/2) {l : ℕ} (hl : 1≤l) :
    GaussianSpectral.variance e (geom l)≤windowConst e*(l:ℝ)^(1-2*e) := by
  have hL : (1:ℝ)≤l := by exact_mod_cast hl
  obtain ⟨hi,hb⟩ := envelope_whole he he' hL
  have hW : Continuous (w e) := (continuous_rpow_const (by linarith : 0≤2*e)).comp
    (continuous_const.sub cz).norm
  have hG : Continuous (geom l) := continuous_finset_sum _ (fun j _=>cz.pow _)
  have hI : Integrable (fun t=>‖geom l t‖^2*w e t) GaussianSpectral.μ :=
    ((hG.norm.pow 2).mul hW).integrableOn_Icc
  have hh := integral_mono_ae hI hi ((ae_restrict_iff' measurableSet_Icc).mpr
    (Filter.Eventually.of_forall (fun t ht=>envelope_pointwise he hl ht)))
  unfold GaussianSpectral.variance windowConst
  apply (div_le_iff₀ Real.two_pi_pos).mpr
  exact (hh.trans hb).trans_eq (by field_simp [pi_pos.ne']; ring)

end OneExponent.GaussianSec3

namespace OneExponent.GaussianSec3
open GaussianSpectral MeasureTheory ProbabilityTheory Set Real Finset Filter
open scoped Matrix ComplexConjugate Topology
set_option maxHeartbeats 850000

theorem wave_exp {n : ℕ} (i : Fin n) (t : ℝ) :
    wave i t=Complex.exp (((i.val:ℝ)*t:ℝ)*Complex.I) := by
  rw [wave,exp_z,←Complex.exp_nat_mul]
  congr 1
  push_cast; ring

theorem toeplitz_cos (n : ℕ) (e : ℝ) (i j : Fin n) :
    toeplitz e n i j = (∫ t, cos (((j.val:ℝ)-(i.val:ℝ))*t)*w e t ∂GaussianSpectral.μ)/(2*π) := by
  unfold toeplitz gram covariance
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall (fun t=>?_ )
  dsimp only
  rw [wave_exp,wave_exp,←Complex.exp_conj,←Complex.exp_add]
  have h : conj (↑((i.val:ℝ)*t)*Complex.I)+↑((j.val:ℝ)*t)*Complex.I =
      ↑(((j.val:ℝ)-(i.val:ℝ))*t)*Complex.I := by
    push_cast; simp [map_mul]; ring
  rw [h,Complex.mul_re,Complex.exp_re]
  simp

def windowCoeff (n j k : ℕ) (i : Fin n) : ℝ :=
  if j ≤ i.val ∧ i.val<k then 1 else 0

theorem window_fourier (n j k : ℕ) (hjk : j≤k) (hkn : k≤n) (t : ℝ) :
    lin (windowCoeff n j k) wave t=z t^j*geom (k-j) t := by
  classical
  have hc (i : Fin n) : ((windowCoeff n j k i : ℝ) : ℂ)*wave i t =
      if j ≤ i.val ∧ i.val<k then wave i t else 0 := by
    by_cases hi : j ≤ i.val ∧ i.val<k <;> simp [windowCoeff,hi]
  simp_rw [lin,hc,←Finset.sum_filter]
  unfold geom
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun r hr => (⟨j+r,by have hh:=Finset.mem_range.mp hr; omega⟩ : Fin n))
  · intro r hr
    have hh := Finset.mem_range.mp hr
    exact mem_filter.mpr ⟨mem_univ _,by change j ≤ j+r ∧ j+r<k; constructor <;> omega⟩
  · intro a ha b hb eq
    have hf := congrArg Fin.val eq
    simp only at hf
    omega
  · intro i hi
    have hh := (mem_filter.mp hi).2
    refine ⟨i.val-j,mem_range.mpr (by omega),?_⟩
    exact Fin.ext (by dsimp; omega)
  · intro r hr
    simp [wave,pow_add]

theorem window_variance {n j k : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (hjk : j<k) (hkn : k≤n) :
    windowCoeff n j k ⬝ᵥ (toeplitz e n *ᵥ windowCoeff n j k) ≤
      windowConst e*((k-j:ℕ):ℝ)^(1-2*e) := by
  rw [toeplitz_form he]
  have hh : lin (windowCoeff n j k) wave = (fun t=>z t^j*geom (k-j) t) :=
    funext (window_fourier n j k hjk.le hkn)
  rw [hh]
  simpa [GaussianSpectral.variance,norm_mul,norm_pow,nz] using
    geom_variance_bound he he' (show 1≤k-j by omega)

def prefixCoeff (n j : ℕ) (i : Fin n) : ℝ := if i.val<j then 1 else 0

def partialSum (n j : ℕ) (x : Fin n→ℝ) : ℝ := prefixCoeff n j ⬝ᵥ x

theorem prefix_diff_coeff (n j k : ℕ) (hjk : j≤k) :
    prefixCoeff n k-prefixCoeff n j=windowCoeff n j k := by
  funext i
  by_cases h : i.val<j
  · have h' : i.val<k := h.trans_le hjk
    simp [prefixCoeff,windowCoeff,h,h',not_le.mpr h]
  · simp [prefixCoeff,windowCoeff,h,Nat.le_of_not_gt h]

theorem partialSum_diff (n j k : ℕ) (hjk : j≤k) (x : Fin n→ℝ) :
    partialSum n k x-partialSum n j x=windowCoeff n j k ⬝ᵥ x := by
  rw [←prefix_diff_coeff n j k hjk,sub_dotProduct]
  rfl

theorem partialSum_variance {n j k : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (hjk : j<k) (hkn : k≤n) :
    (∫ x, partialSum n k x-partialSum n j x ∂law n he)=0 ∧
    (∫ x, (partialSum n k x-partialSum n j x)^2 ∂law n he)≤
      windowConst e*((k-j:ℕ):ℝ)^(1-2*e) := by
  simp_rw [partialSum_diff n j k hjk.le]
  exact ⟨(projection_first_two he _).1,
    (projection_first_two he _).2.le.trans (window_variance he he' hjk hkn)⟩

theorem windowConst_pos {e : ℝ} (he : 0≤e) (he' : e<1/2) : 0<windowConst e := by
  unfold windowConst
  exact div_pos (add_pos (one_div_pos.mpr (by linarith)) (div_pos (sq_pos_of_ne_zero pi_pos.ne') (by linarith))) pi_pos

def pathMax (n : ℕ) (x : Fin n→ℝ) :=
  univ.sup' ⟨(0 : Fin (n+1)),mem_univ _⟩ (fun j : Fin (n+1)=>partialSum n j.val x)

def pathNegMax (n : ℕ) (x : Fin n→ℝ) :=
  univ.sup' ⟨(0 : Fin (n+1)),mem_univ _⟩ (fun j : Fin (n+1)=> -partialSum n j.val x)

def pathRange (n : ℕ) (x : Fin n→ℝ) := pathMax n x+pathNegMax n x

theorem pathRange_nonneg {n : ℕ} (x : Fin n→ℝ) : 0≤pathRange n x := by
  have h0 : partialSum n 0 x=0 := by
    have hz : prefixCoeff n 0=0 := by funext i; simp [prefixCoeff]
    simp [partialSum,hz]
  have h₁ : (0:ℝ)≤pathMax n x := by
    have h := le_sup' (fun j : Fin (n+1)=>partialSum n j.val x) (mem_univ (0 : Fin (n+1)))
    simpa [h0,pathMax] using h
  have h₂ : (0:ℝ)≤pathNegMax n x := by
    have h := le_sup' (fun j : Fin (n+1)=> -partialSum n j.val x) (mem_univ (0 : Fin (n+1)))
    simpa [h0,pathNegMax] using h
  exact add_nonneg h₁ h₂

theorem pathRange_le_maxAbs {n : ℕ} (x : Fin n→ℝ) :
    pathRange n x≤2*maxAbs (Nat.zero_lt_succ n) (fun j=>prefixCoeff n j.val) x := by
  have h₁ : pathMax n x≤maxAbs (Nat.zero_lt_succ n) (fun j=>prefixCoeff n j.val) x := by
    apply Finset.sup'_le
    intro j _
    exact (le_abs_self _).trans (le_maxAbs (fun i : Fin (n+1)=>prefixCoeff n i.val) x j)
  have h₂ : pathNegMax n x≤maxAbs (Nat.zero_lt_succ n) (fun j=>prefixCoeff n j.val) x := by
    apply Finset.sup'_le
    intro j _
    exact (neg_le_abs _).trans (le_maxAbs (fun i : Fin (n+1)=>prefixCoeff n i.val) x j)
  unfold pathRange
  linarith

theorem pathRange_measurable (n : ℕ) : Measurable (pathRange n) := by
  have h₁ : Measurable (pathMax n) := by
    have h : Measurable ((univ : Finset (Fin (n+1))).sup' ⟨0,mem_univ _⟩ (fun j x=>partialSum n j.val x)) :=
      Finset.measurable_sup' _ (fun i _=>dot_measurable _)
    convert h using 1
    funext x; rw [Finset.sup'_apply]; rfl
  have h₂ : Measurable (pathNegMax n) := by
    have h : Measurable ((univ : Finset (Fin (n+1))).sup' ⟨0,mem_univ _⟩ (fun j x=> -partialSum n j.val x)) :=
      Finset.measurable_sup' _ (fun i _=>(dot_measurable _).neg)
    convert h using 1
    funext x; rw [Finset.sup'_apply]; rfl
  exact h₁.add h₂

theorem gaussian_path_range_bound {n : ℕ} (hn : 1≤n) {e : ℝ} (he : 0≤e) (he' : e<1/2) :
    (∫ x,pathRange n x ∂law n he)≤
      5*sqrt (windowConst e)*(↑(n+1):ℝ)^(1/2-e)*sqrt (log (2*(↑(n+1):ℝ))) := by
  let A (j : Fin (n+1)) := prefixCoeff n j.val
  let s := sqrt (windowConst e)*((n+1:ℕ):ℝ)^(1/2-e)
  have hs : 0<s := mul_pos (sqrt_pos.mpr (windowConst_pos he he')) (rpow_pos_of_pos (by positivity) _)
  have hss : s^2=windowConst e*((n+1:ℕ):ℝ)^(1-2*e) := by
    unfold s; rw [mul_pow,sq_sqrt (windowConst_pos he he').le,
      ←rpow_two (((n+1:ℕ):ℝ)^(1/2-e)),←rpow_mul (by positivity : 0≤((n+1:ℕ):ℝ))]
    congr 2; ring
  have hv (i : Fin (n+1)) : A i ⬝ᵥ (toeplitz e n *ᵥ A i) ≤ s^2 := by
    by_cases h0 : i.val=0
    · have heq : A i=0 := by funext j; simp [A,h0,prefixCoeff]
      rw [heq,zero_dotProduct]; positivity
    · have hP : 0 < i.val := Nat.pos_of_ne_zero h0
      have heq : A i=windowCoeff n 0 i.val := by funext j; simp [A,prefixCoeff,windowCoeff]
      rw [heq,hss]
      have h := window_variance he he' hP (show i.val≤n by omega)
      simp only [Nat.sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show i.val≤n+1 by omega)) (by linarith))
        (windowConst_pos he he').le)
  have hMax := expectation_maxAbs he (by omega : 2≤n+1) A hs hv
  have hInt := maxAbs_integrable (hm:=Nat.zero_lt_succ n) he A
  have hRange : Integrable (pathRange n) (law n he) := by
    apply Integrable.mono (hInt.const_mul (2:ℝ)) (pathRange_measurable _).aestronglyMeasurable
    exact Eventually.of_forall (fun x=>by
      change ‖pathRange n x‖≤‖2*maxAbs _ A x‖
      rw [norm_of_nonneg (pathRange_nonneg x),norm_of_nonneg (mul_nonneg (by norm_num) (maxAbs_nonneg A x))]
      exact pathRange_le_maxAbs x)
  have hb := integral_mono hRange (hInt.const_mul (2:ℝ)) (fun x=>pathRange_le_maxAbs (n:=n) x)
  simp only [integral_const_mul] at hb
  apply hb.trans
  dsimp [s] at hMax
  push_cast at hMax ⊢
  linarith

end OneExponent.GaussianSec3

namespace OneExponent.GaussianSec3
open GaussianSpectral Complex MeasureTheory Set Finset Filter
open scoped Matrix ComplexConjugate Topology
set_option maxHeartbeats 1000000

def inverseEnergy (e : ℝ) : ℝ :=
  (∫ t, chord t^(-2*e) ∂GaussianSpectral.μ)/(2*Real.pi)

theorem inverseEnergy_nonneg (e : ℝ) : 0 ≤ inverseEnergy e :=
  div_nonneg (integral_nonneg (fun _t=>Real.rpow_nonneg (norm_nonneg _) _)) Real.two_pi_pos.le

theorem fourier_le_weighted {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (a : Fin n→ℝ) (i : Fin n) :
    (a i)^2≤(a ⬝ᵥ (toeplitz e n *ᵥ a))*inverseEnergy e := by
  let U (t : ℝ) := ‖lin a wave t‖*chord t^e
  let V (t : ℝ) := chord t^(-e)
  let P := ∫ t, U t^2 ∂GaussianSpectral.μ
  let Q := ∫ t, V t^2 ∂GaussianSpectral.μ
  have hch : Continuous chord := (continuous_const.sub cz).norm
  have hlin : Continuous (lin a wave) :=
    continuous_finset_sum _ (fun i _=>continuous_const.mul (wave_cont i))
  have hU : Continuous U := hlin.norm.mul ((Real.continuous_rpow_const he).comp hch)
  have hV : Measurable V := hch.measurable.pow_const _
  have hU2 (t : ℝ) : U t^2=‖lin a wave t‖^2*w e t := by
    unfold U w
    rw [mul_pow]
    have hh : (chord t^e)^2=chord t^(2*e) := by
      rw [←Real.rpow_two (chord t^e),←Real.rpow_mul (show 0≤chord t from norm_nonneg _)]
      congr 1; ring
    rw [hh]
    rfl
  have hV2 (t : ℝ) : V t^2=chord t^(-2*e) := by
    unfold V
    rw [←Real.rpow_two (chord t^(-e)),←Real.rpow_mul (show 0≤chord t from norm_nonneg _)]
    congr 1; ring
  have hIU : Integrable (fun t=>U t^2) GaussianSpectral.μ := (hU.pow 2).integrableOn_Icc
  have hIV : Integrable (fun t=>V t^2) GaussianSpectral.μ := by
    simp_rw [hV2, show -2*e= -(2*e) by ring]
    exact inverse_chord_integrable (by linarith) (by linarith)
  have hUE : MemLp U 2 GaussianSpectral.μ :=
    (memLp_two_iff_integrable_sq hU.measurable.aestronglyMeasurable).mpr hIU
  have hVE : MemLp V 2 GaussianSpectral.μ :=
    (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).mpr hIV
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=GaussianSpectral.μ)
    (Real.holderConjugate_iff.mpr (by norm_num : (1:ℝ)<2 ∧ (2:ℝ)⁻¹+(2:ℝ)⁻¹=1))
    (Eventually.of_forall (fun t=>mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))
    (Eventually.of_forall (fun t=>Real.rpow_nonneg (norm_nonneg _) _))
    (by simpa using hUE) (by simpa using hVE)
  have hh' : (∫ t,U t*V t ∂GaussianSpectral.μ)≤Real.sqrt P*Real.sqrt Q := by
    simpa only [P,Q,Real.sqrt_eq_rpow,Real.rpow_two] using hh
  have hA : ‖(∫ t,conj (wave i t)*lin a wave t ∂GaussianSpectral.μ)‖ = (2*Real.pi)*|a i| := by
    rw [fourier_extract,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.two_pi_pos,Real.norm_eq_abs]
  have hIn : (∫ t, ‖conj (wave i t)*lin a wave t‖ ∂GaussianSpectral.μ)=∫ t,U t*V t ∂GaussianSpectral.μ := by
    apply integral_congr_ae
    have hAE : GaussianSpectral.μ=volume.restrict (Ioo 0 (2*Real.pi)) :=
      (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
    rw [hAE]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (fun t ht=>?_))
    have hd := chord_pos ht
    simp only [U,V,norm_mul,norm_conj,wave,norm_pow,nz,one_pow,one_mul]
    rw [mul_assoc,←Real.rpow_add hd,add_neg_cancel,Real.rpow_zero,mul_one]
  have hC : (2*Real.pi)*|a i|≤Real.sqrt P*Real.sqrt Q := by
    rw [←hA]
    exact (norm_integral_le_integral_norm _).trans (hIn.trans_le hh')
  have hp : 0≤P := integral_nonneg (fun _=>sq_nonneg _)
  have hq : 0≤Q := integral_nonneg (fun _=>sq_nonneg _)
  have hSq := pow_le_pow_left₀ (mul_nonneg Real.two_pi_pos.le (abs_nonneg _)) hC 2
  rw [show (Real.sqrt P*Real.sqrt Q)^2=P*Q by rw [mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq],
    mul_pow,sq_abs] at hSq
  have hT : a ⬝ᵥ (toeplitz e n *ᵥ a) = P/(2*Real.pi) := by rw [toeplitz_form he]; simp [GaussianSpectral.variance,P,hU2]
  have hK : inverseEnergy e=Q/(2*Real.pi) := by simp [inverseEnergy,Q,hV2]
  rw [hT,hK,div_mul_div_comm]
  apply (le_div_iff₀ (mul_pos Real.two_pi_pos Real.two_pi_pos)).mpr
  nlinarith only [hSq]

theorem toeplitz_pd (n : ℕ) {e : ℝ} (he : 0≤e) (he' : e<1/2) : (toeplitz e n).PosDef := by
  refine ⟨(toeplitz_psd n he).isHermitian,?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i≠0 at hi
  change 0 < a ⬝ᵥ (toeplitz e n *ᵥ a)
  have h := fourier_le_weighted he he' a i
  have hq : 0≤a ⬝ᵥ (toeplitz e n *ᵥ a) := (toeplitz_psd n he).2 a
  rcases hq.eq_or_lt with hh | hh
  · rw [←hh,zero_mul] at h
    nlinarith [sq_pos_of_ne_zero hi]
  · exact hh

theorem inverse_toeplitz_diag {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) (i : Fin n) :
    (toeplitz e n)⁻¹ i i ≤ inverseEnergy e := by
  let T := toeplitz e n
  let a := T⁻¹ *ᵥ Pi.single i 1
  have hD : IsUnit T.det := isUnit_iff_ne_zero.mpr (toeplitz_pd n he he').det_pos.ne'
  have hTa : T*ᵥ a=Pi.single i 1 := by
    unfold a
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hD,Matrix.one_mulVec]
  have hy : a ⬝ᵥ (T*ᵥ a)=a i := by rw [hTa,dotProduct_single,mul_one]
  have ha : 0≤a i := by rw [←hy]; exact (toeplitz_psd n he).2 a
  have hh := fourier_le_weighted he he' a i
  change (a i)^2≤(a ⬝ᵥ (T*ᵥ a))*inverseEnergy e at hh
  rw [hy] at hh
  have h : a i ≤ inverseEnergy e := by
    rcases ha.eq_or_lt with h | h
    · rw [← h]; exact inverseEnergy_nonneg _
    · apply le_of_mul_le_mul_right _ h
      simpa [pow_two, mul_comm] using hh
  simpa [a,Matrix.mulVec_single_one,T] using h

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology
set_option maxHeartbeats 650000

def bell (x : ℝ) : ℝ := exp (-(1/2:ℝ)*x^2)
def invSqrtTwoPi : ℝ := 1/sqrt (2*π)

theorem bell_nonneg (x : ℝ) : 0≤bell x := exp_nonneg _

theorem bell_integrable : Integrable bell := integrable_exp_neg_mul_sq (by norm_num)

theorem bell_first_abs : Integrable (fun x:ℝ=>x*bell x) :=
  integrable_mul_exp_neg_mul_sq (by norm_num)

theorem bell_deriv (x : ℝ) : HasDerivAt bell (-x*bell x) x := by
  unfold bell
  convert (((hasDerivAt_id x).pow 2).const_mul (-(1/2:ℝ))).exp using 1
  simp only [id_eq]; ring

theorem bell_decay : Tendsto bell (cocompact ℝ) (𝓝 0) := by
  have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a:=1/2) (by norm_num) 0
  apply h.congr'
  exact Eventually.of_forall (fun x=>by simp [bell,pow_two])

theorem bounded_bell_integrable {f : ℝ→ℝ} {K : ℝ} (h : Measurable f)
    (hK : ∀ x, |f x|≤K) : Integrable (fun x=>bell x*f x) := by
  apply Integrable.mono (bell_integrable.mul_const K)
    ((continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)) : Continuous (fun x : ℝ=>-(1/2:ℝ)*x^2))).measurable.mul h).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    change ‖bell x*f x‖≤‖bell x*K‖
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bell_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((hK x).trans (le_abs_self K)) (bell_nonneg _))

theorem bounded_first_bell_integrable {f : ℝ→ℝ} {K : ℝ} (h : Measurable f)
    (hK : ∀ x, |f x|≤K) : Integrable (fun x=>x*bell x*f x) := by
  apply Integrable.mono (bell_first_abs.mul_const K)
    ((continuous_id.mul (continuous_exp.comp (continuous_const.mul
      (continuous_id.pow 2) : Continuous (fun x : ℝ=>-(1/2:ℝ)*x^2)))).measurable.mul h).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    simp only [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left ((hK x).trans (le_abs_self K)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))

theorem bounded_bell_decay {f : ℝ→ℝ} {K : ℝ} (hK : ∀ x, |f x|≤K) :
    Tendsto (fun x=>bell x*f x) (cocompact ℝ) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := bell_decay.mul_const K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h)
    (fun _=>norm_nonneg _) (fun x=>?_ )
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bell_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hK x) (bell_nonneg _)

theorem bell_integration_by_parts {f f' : ℝ→ℝ} {K K' : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hm' : Measurable f')
    (hf : ∀ x, |f x|≤K) (hf' : ∀ x, |f' x|≤K') :
    (∫ x, x*bell x*f x)=(∫ x,bell x*f' x) := by
  have hm : Measurable f := (continuous_iff_continuousAt.mpr
    (fun x=>(hd x).continuousAt)).measurable
  have hi := bounded_first_bell_integrable hm hf
  have hj := bounded_bell_integrable hm' hf'
  have hd' (x : ℝ) : HasDerivAt (fun y=>bell y*f y) (bell x*f' x-x*bell x*f x) x := by
    convert (bell_deriv x).mul (hd x) using 1
    ring
  have hb := bounded_bell_decay hf
  have h := integral_of_hasDerivAt_of_tendsto hd' (hj.sub hi)
    (hb.mono_left atBot_le_cocompact) (hb.mono_left atTop_le_cocompact)
  rw [integral_sub hj hi,sub_self] at h
  linarith

theorem standard_density (x : ℝ) : gaussianPDFReal 0 1 x = invSqrtTwoPi*bell x := by
  unfold gaussianPDFReal invSqrtTwoPi bell
  norm_num only [NNReal.coe_one,mul_one,sub_zero]
  rw [one_div,show -x^2/(2:ℝ)= -(1/2:ℝ)*x^2 by ring]

theorem standard_integration_by_parts {f f' : ℝ→ℝ} {K K' : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hm' : Measurable f')
    (hf : ∀ x, |f x|≤K) (hf' : ∀ x, |f' x|≤K') :
    (∫ x, x*f x ∂gaussianReal 0 1)=(∫ x,f' x ∂gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul (f:=fun x=>x*f x) (by norm_num),
      integral_gaussianReal_eq_integral_smul (f:=f') (by norm_num)]
  simp only [smul_eq_mul, standard_density]
  have hh : (fun x=>invSqrtTwoPi*bell x*(x*f x))=(fun x=>invSqrtTwoPi*(x*bell x*f x)) := by funext x; ring
  rw [hh]
  have iR : (fun x=>invSqrtTwoPi*bell x*f' x)=(fun x=>invSqrtTwoPi*(bell x*f' x)) := by funext x; ring
  rw [iR]
  simp only [integral_const_mul]
  exact congrArg (fun z : ℝ=>invSqrtTwoPi*z) (bell_integration_by_parts hd hm' hf hf')

end OneExponent.GaussianSec3

namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Set Real Finset Filter
open scoped NNReal ENNReal Matrix Topology
set_option maxHeartbeats 1000000

def prodBellPDF {n : ℕ} (x : Fin n→ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (x i)

theorem prodBellPDF_measurable (n : ℕ) : Measurable (prodBellPDF (n:=n)) :=
  Finset.measurable_prod _ (fun i _=> (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))

theorem prodBellPDF_nonneg {n : ℕ} (x : Fin n→ℝ) : 0≤prodBellPDF x :=
  prod_nonneg (fun _i _=>gaussianPDFReal_nonneg _ _ _)

theorem std_withDensity (n : ℕ) :
    std n=volume.withDensity (fun x=>ENNReal.ofReal (prodBellPDF x)) := by
  unfold std
  apply Measure.pi_eq
  intro s hs
  have hMost : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hIg : Integrable (prodBellPDF (n:=n)) (volume : Measure (Fin n→ℝ)) :=
    Integrable.fintype_prod (fun _=>integrable_gaussianPDFReal 0 1)
  rw [withDensity_apply _ hMost,← ofReal_integral_eq_lintegral_ofReal hIg.restrict
    (Eventually.of_forall prodBellPDF_nonneg),← integral_indicator hMost]
  have hEq : (Set.univ.pi s).indicator (prodBellPDF (n:=n)) =
      (fun x => ∏ i,(s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    funext x
    classical
    by_cases hx : x∈Set.univ.pi s
    · rw [indicator_of_mem hx]
      unfold prodBellPDF
      exact prod_congr rfl (fun i _=> (indicator_of_mem ((Set.mem_univ_pi.mp hx) i) _).symm)
    · rw [indicator_of_not_mem hx]
      push_neg at hx
      have h : ¬∀ i,x i∈s i := by simpa only [Set.mem_univ_pi] using hx
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (indicator_of_not_mem hi _)).symm
  rw [hEq,integral_fintype_prod_eq_prod (Fin n),
    ENNReal.ofReal_prod_of_nonneg (fun _ _=>integral_nonneg (indicator_nonneg (fun _ _=>gaussianPDFReal_nonneg _ _ _)))]
  apply prod_congr rfl
  intro i _
  rw [integral_indicator (hs i),gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0)≠0) (s i)]

def latentEnergy {n : ℕ} (v : Fin n→ℝ) : ℝ := ∑ i,v i^2
def likelihood {n : ℕ} (v x : Fin n→ℝ) : ℝ :=
  exp (v ⬝ᵥ x - latentEnergy v/2)

theorem likelihood_measurable {n : ℕ} (v : Fin n→ℝ) : Measurable (likelihood v) :=
  Real.continuous_exp.measurable.comp ((dot_measurable v).sub_const _)

theorem gaussian_ratio_one (v x : ℝ) :
    gaussianPDFReal 0 1 (x-v)=gaussianPDFReal 0 1 x*exp (v*x-v^2/2) := by
  rw [standard_density,standard_density]
  unfold bell
  rw [mul_assoc,←exp_add]
  congr 2; ring

theorem product_gaussian_ratio {n : ℕ} (v x : Fin n→ℝ) :
    prodBellPDF (x-v)=prodBellPDF x*likelihood v x := by
  unfold prodBellPDF likelihood latentEnergy dotProduct
  simp_rw [Pi.sub_apply,gaussian_ratio_one,Finset.prod_mul_distrib,← Real.exp_sum,
    Finset.sum_sub_distrib,Finset.sum_div]

theorem std_translate_density {n : ℕ} (v : Fin n→ℝ) :
    (std n).map (fun x=>x+v)=(std n).withDensity (fun x=>ENNReal.ofReal (likelihood v x)) := by
  have hP := measurePreserving_add_right (volume : Measure (Fin n→ℝ)) v
  have hM : Measurable (fun x=>ENNReal.ofReal (prodBellPDF (n:=n) x)) :=
    (prodBellPDF_measurable n).ennreal_ofReal
  have hL : Measurable (fun x=>ENNReal.ofReal (likelihood v x)) := (likelihood_measurable v).ennreal_ofReal
  rw [std_withDensity,←withDensity_mul _ hM hL]
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS,withDensity_apply _ (hS.preimage (by fun_prop)),
    withDensity_apply _ hS,←lintegral_indicator (hS.preimage (by fun_prop)),←lintegral_indicator hS]
  let F (x : Fin n→ℝ) : ℝ≥0∞ :=
    S.indicator (fun y=>ENNReal.ofReal (prodBellPDF (y-v))) x
  have hF : Measurable F := ((prodBellPDF_measurable n).comp (by fun_prop)).ennreal_ofReal.indicator hS
  calc
    _ = ∫⁻ x, F (x+v) := by
      apply lintegral_congr
      intro x
      by_cases hx : x+v∈S
      · have hx' : x ∈ (fun x=>x+v) ⁻¹' S := hx
        simp [F,hx,hx']
      · have hx' : x∉(fun x=>x+v) ⁻¹' S := hx
        simp [F,hx,hx']
    _ = ∫⁻ x, F x := hP.lintegral_comp hF
    _ = _ := by
      apply lintegral_congr
      intro x
      by_cases hx : x∈S
      · simp only [F,indicator_of_mem hx,Pi.mul_apply]
        rw [product_gaussian_ratio,ENNReal.ofReal_mul (prodBellPDF_nonneg _)]
      · simp [F,hx]

theorem std_mgf {n : ℕ} (v : Fin n→ℝ) (t : ℝ) :
    mgf (fun x=>v ⬝ᵥ x) (std n) t = exp (latentEnergy v*t^2/2) := by
  simpa [latentEnergy,energySq] using mgf_gaussianReal (dot_standard_law v) t

theorem likelihood_rpow_integrable {n : ℕ} (v : Fin n→ℝ) (r : ℝ) :
    Integrable (fun x=>(likelihood v x)^r) (std n) := by
  have h : Integrable (fun x=>exp (r*(v ⬝ᵥ x))) (std n) := by
    by_contra hn
    have he : mgf (fun x=>v ⬝ᵥ x) (std n) r=0 := integral_undef hn
    exact (exp_ne_zero _) ((std_mgf v r).symm.trans he)
  have he : (fun x=>(likelihood v x)^r) =
      (fun x=>exp (-(latentEnergy v*r/2))*exp (r*(v ⬝ᵥ x))) := by
    funext x; rw [likelihood,←exp_mul,←exp_add]; congr 1; ring
  rw [he]
  exact h.const_mul _

theorem likelihood_rpow_integral {n : ℕ} (v : Fin n→ℝ) (r : ℝ) :
    (∫ x,(likelihood v x)^r ∂std n)=exp ((r^2-r)*latentEnergy v/2) := by
  have he : (fun x=>(likelihood v x)^r) =
      (fun x=>exp (-(latentEnergy v*r/2))*exp (r*(v ⬝ᵥ x))) := by
    funext x; rw [likelihood,←exp_mul,←exp_add]; congr 1; ring
  rw [he,integral_const_mul]
  change _*mgf (fun x=>v ⬝ᵥ x) (std n) r = _
  rw [std_mgf,←exp_add]
  congr 1; ring

end OneExponent.GaussianSec3

namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Set Real Filter Finset
open scoped Matrix NNReal ENNReal Topology
set_option maxHeartbeats 650000

theorem std_shift_expectation {n : ℕ} (v : Fin n→ℝ) {S : Set (Fin n→ℝ)} (hS : MeasurableSet S) :
    ((std n).map (fun x=>x+v)).real S = ∫ x in S, likelihood v x ∂std n := by
  have hI : Integrable (likelihood v) (std n) := by
    simpa only [rpow_one] using likelihood_rpow_integrable v 1
  have hI' : Integrable (likelihood v) ((std n).restrict S) := hI.restrict
  unfold Measure.real
  rw [std_translate_density,withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hI' (Eventually.of_forall (fun x=>(exp_pos _).le))]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun _=>(exp_pos _).le))

theorem std_translate_event_holder {n : ℕ} (v : Fin n→ℝ) {S : Set (Fin n→ℝ)}
    (hS : MeasurableSet S) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ((std n).map (fun x=>x+v)).real S ≤
      exp (((1/δ)-1)*latentEnergy v/2)*((std n).real S)^(1-δ) := by
  let r : ℝ := 1/δ
  let q : ℝ := 1/(1-δ)
  have hr : 1<r := (lt_div_iff₀ hδ).mpr (by linarith)
  have hq : 0<q := by dsimp [q]; exact one_div_pos.mpr (sub_pos.mpr hδ')
  have hRq : r.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hr,?_⟩
    dsimp [r,q]
    simp [one_div]
  let I : (Fin n→ℝ)→ℝ := S.indicator (fun _=>1)
  have hF : MemLp (likelihood v) (ENNReal.ofReal r) (std n) := by
    apply (integrable_norm_rpow_iff (likelihood_measurable v).aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr (by linarith : 0<r)) ENNReal.ofReal_ne_top).mp
    simp only [ENNReal.toReal_ofReal (by linarith : 0≤r),Real.norm_eq_abs]
    convert likelihood_rpow_integrable v r using 1
    funext x
    rw [abs_of_nonneg (show 0≤likelihood v x from (exp_pos _).le)]
  have hG : MemLp I (ENNReal.ofReal q) (std n) := (memLp_const (1:ℝ)).indicator hS
  have hI (x : Fin n→ℝ) : 0≤I x := by
    exact indicator_nonneg (fun _ _=>zero_le_one) _
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hRq
    (Eventually.of_forall (fun x=>(exp_pos _).le)) (Eventually.of_forall hI) hF hG
  have hE : (fun x=>likelihood v x*I x)=S.indicator (likelihood v) := by
    funext x
    by_cases h : x∈S <;> simp [I,h]
  have hP : (fun x=>I x^q) = I := by
    funext x
    by_cases h : x∈S <;> simp [I,h,zero_rpow hq.ne']
  change (∫ x, likelihood v x*I x ∂std n) ≤ (∫ x, likelihood v x^r ∂std n)^(1/r)*(∫ x,I x^q ∂std n)^(1/q) at hH
  rw [hE,integral_indicator hS,hP,likelihood_rpow_integral] at hH
  have hJ : (∫ x,I x ∂std n) = (std n).real S := by
    unfold I
    rw [integral_indicator hS,integral_const,smul_eq_mul,mul_one]
    simp [Measure.real,Measure.restrict_apply MeasurableSet.univ]
  have h1 : 1/r=δ := by dsimp [r]; simp [one_div]
  have h2 : 1/q=1-δ := by dsimp [q]; simp [one_div]
  have h3 : ((r^2-r)*latentEnergy v/2)*(1/r)= (r-1)*latentEnergy v/2 := by
    field_simp [show r≠0 by linarith]; ring
  rw [hJ,← exp_mul,h3,h2] at hH
  rw [std_shift_expectation v hS]
  exact hH

end OneExponent.GaussianSec3

namespace OneExponent.GaussianSec3
open MeasureTheory Set Real Filter Finset
open scoped Matrix NNReal ENNReal
set_option maxHeartbeats 450000

theorem coordinate_shift_latent {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (i : Fin n) (b : ℝ) :
    ∃ v : Fin n→ℝ, rootMatrix n he *ᵥ v=Pi.single i b ∧ latentEnergy v≤b^2*inverseEnergy e := by
  let T := toeplitz e n
  let M := rootMatrix n he
  let a := T⁻¹ *ᵥ Pi.single i b
  let v := M *ᵥ a
  have hD : IsUnit T.det := isUnit_iff_ne_zero.mpr (toeplitz_pd n he he').det_pos.ne'
  have hTa : T*ᵥ a=Pi.single i b := by
    unfold a
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hD,Matrix.one_mulVec]
  have hMv : M*ᵥ v=Pi.single i b := by
    unfold v
    rw [Matrix.mulVec_mulVec,show M*M=T from rootMatrix_sq n he,hTa]
  refine ⟨v,hMv,?_⟩
  have hEt : latentEnergy v = a ⬝ᵥ (T*ᵥ a) := by
    have hh : latentEnergy v=v ⬝ᵥ v := by simp [latentEnergy,dotProduct,pow_two]
    rw [hh]
    change (M*ᵥ a) ⬝ᵥ (M*ᵥ a) = _
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,
      show Mᵀ=M from rootMatrix_symm n he,Matrix.mulVec_mulVec,
      show M*M=T from rootMatrix_sq n he]
    exact dotProduct_comm _ _
  rw [hEt,hTa,dotProduct_single]
  have ha : a i = T⁻¹ i i*b := by
    simp [a,Matrix.mulVec, dotProduct_single,mul_comm]
  rw [ha,show T⁻¹ i i*b*b=b^2*T⁻¹ i i by ring]
  exact mul_le_mul_of_nonneg_left (inverse_toeplitz_diag he he' i) (sq_nonneg b)

theorem toeplitz_coordinate_shift_holder {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (i : Fin n) (b : ℝ) (hb : |b|≤1) {S : Set (Fin n→ℝ)} (hS : MeasurableSet S)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ((law n he).map (fun x=>x+Pi.single i b)).real S ≤
      exp (((1/δ)-1)*inverseEnergy e/2)*((law n he).real S)^(1-δ) := by
  obtain ⟨v,hMv,hv⟩ := coordinate_shift_latent he he' i b
  let M := rootMatrix n he
  have hM : Measurable (fun x : Fin n→ℝ=>M*ᵥ x) := matrix_action_measurable M
  have hA : Measurable (fun x : Fin n→ℝ=>x+Pi.single i b) := measurable_id.add measurable_const
  have hV : Measurable (fun x : Fin n→ℝ=>x+v) := measurable_id.add measurable_const
  have heq : (fun x : Fin n→ℝ=>M*ᵥ (x+v))=(fun x=>M*ᵥ x+Pi.single i b) := by
    funext x; rw [Matrix.mulVec_add,hMv]
  have hmap : ((law n he).map (fun x=>x+Pi.single i b)) =
      ((std n).map (fun x=>x+v)).map (fun x=>M*ᵥ x) := by
    change ((std n).map _).map _ = _
    rw [Measure.map_map hA hM,Measure.map_map hM hV]
    exact congrArg (fun f=>(std n).map f) heq.symm
  rw [hmap]
  unfold Measure.real
  rw [Measure.map_apply hM hS]
  change ((std n).map (fun x=>x+v)).real ((fun x=>M*ᵥ x) ⁻¹' S) ≤ _
  refine (std_translate_event_holder v (hM hS) hδ hδ').trans ?_
  have hz : b^2≤1 := by nlinarith [sq_abs b,abs_nonneg b]
  have hE : latentEnergy v ≤ inverseEnergy e :=
    hv.trans (by simpa using mul_le_mul_of_nonneg_right hz (inverseEnergy_nonneg e))
  have hR : (0:ℝ)≤1/δ-1 := sub_nonneg.mpr ((le_div_iff₀ hδ).mpr (by linarith))
  have hm : (std n).real ((fun x=>M*ᵥ x) ⁻¹' S)=(law n he).real S := by
    unfold Measure.real law
    rw [Measure.map_apply hM hS]
  rw [hm]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE hR) (by norm_num))) (rpow_nonneg ENNReal.toReal_nonneg _)

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
set_option maxHeartbeats 500000

/-- This implication does not assume a monotone pointwise height density. -/
theorem height_integrated_from_unit_shift
    (f : ℝ→ℝ) {D δ t y : ℝ} (hD : 0<D) (_hδ : 0<δ) (hδ' : δ<1)
    (hy : t≤y) (hf : ∀ v, 0≤f v) (hi : IntegrableOn f (Ici t))
    (hShift : ∀ v ∈ Icc y (y+1), f y≤D*(f v)^(1-δ)) :
    f y ≤ D * (∫ v in Ici t, f v)^(1-δ) := by
  let q : ℝ := 1-δ
  have hq : 0<q := sub_pos.mpr hδ'
  let a := (f y/D)^(1/q)
  have ha : 0≤a := rpow_nonneg (div_nonneg (hf _) hD.le) _
  have hPt (v : ℝ) (hv : v∈Icc y (y+1)) : a≤f v := by
    unfold a
    have hz := rpow_le_rpow (div_nonneg (hf _) hD.le)
      ((div_le_iff₀ hD).mpr (by simpa [q,mul_comm] using hShift v hv))
      (one_div_nonneg.mpr hq.le)
    rw [←rpow_mul (hf _),mul_one_div_cancel hq.ne',rpow_one] at hz
    exact hz
  have hS : Icc y (y+1) ⊆ Ici t := fun v hv=>le_trans hy hv.1
  have hA : (∫ v in Icc y (y+1), (a : ℝ))=a := by
    rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]
    simp
  have hA' : a≤∫ v in Icc y (y+1), f v := by
    rw [←hA]
    apply setIntegral_mono_on (integrable_const a) (hi.mono_set hS) measurableSet_Icc hPt
  have hB : (∫ v in Icc y (y+1), f v)≤∫ v in Ici t, f v :=
    setIntegral_mono_set hi (Eventually.of_forall hf) hS.eventuallyLE
  have hp := rpow_le_rpow ha (hA'.trans hB) hq.le
  unfold a at hp
  rw [←rpow_mul (div_nonneg (hf _) hD.le),one_div_mul_cancel hq.ne',rpow_one] at hp
  exact (div_le_iff₀ hD).mp hp |>.trans_eq (mul_comm _ _)

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Set Filter Finset
open scoped Matrix ENNReal Topology
set_option maxHeartbeats 600000

def centeredHeight {n : ℕ} (x : Fin n→ℝ) (i j : Fin (n+1)) (y : ℝ) : ℝ :=
  y + partialSum n j.val x - partialSum n i.val x

def leftEvent {n : ℕ} (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (y : ℝ) :
    Set (Fin n→ℝ) :=
  {x | ∃ j : Fin (n+1), j < i ∧ centeredHeight x i j y≤0 ∧
    ∀ k : Fin (n+1), j < k → k < i →
      0<centeredHeight x i k y ∧ (centeredHeight x i k y : WithTop ℝ)<T k}

def rightEvent {n : ℕ} (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (y : ℝ) :
    Set (Fin n→ℝ) :=
  {x | ∃ j : Fin (n+1), i < j ∧ centeredHeight x i j y≤0 ∧
    ∀ k : Fin (n+1), i < k → k < j →
      0<centeredHeight x i k y ∧ (centeredHeight x i k y : WithTop ℝ)<T k}

theorem centeredHeight_measurable {n : ℕ} (i j : Fin (n+1)) (y : ℝ) :
    Measurable (fun x=>centeredHeight x i j y) :=
  (measurable_const.add (dot_measurable _)).sub (dot_measurable _)

theorem measurable_under_threshold {α : Type*} [MeasurableSpace α] {f : α→ℝ}
    (hf : Measurable f) (t : WithTop ℝ) :
    MeasurableSet {x | (f x : WithTop ℝ)<t} := by
  cases t with
  | top => simp
  | coe a => simpa using measurableSet_lt hf (measurable_const (a:=a))

theorem leftEvent_measurable {n : ℕ} (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (y : ℝ) :
    MeasurableSet (leftEvent T i y) := by
  have hE : leftEvent T i y = ⋃ j : Fin (n+1),
      {x | j < i} ∩ {x | centeredHeight x i j y≤0} ∩
      ⋂ k : Fin (n+1), if j < k ∧ k < i then
        {x | 0<centeredHeight x i k y} ∩ {x | (centeredHeight x i k y : WithTop ℝ)<T k} else univ := by
    ext x
    simp only [leftEvent,mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨j,hji,h0,h⟩
      refine ⟨j,⟨hji,h0⟩,fun k=>?_ ⟩
      by_cases hk : j < k ∧ k < i
      · simpa [hk] using h k hk.1 hk.2
      · simp [hk]
    · rintro ⟨j,⟨hji,h0⟩,h⟩
      refine ⟨j,hji,h0,fun k hjk hki=>?_⟩
      simpa [hjk,hki] using h k
  rw [hE]
  refine MeasurableSet.iUnion (fun j=>(?_:MeasurableSet ({x : Fin n→ℝ | j < i})).inter
    (measurableSet_le (centeredHeight_measurable i j y) measurable_const) |>.inter
    (MeasurableSet.iInter (fun k=>?_)))
  · by_cases h : j < i <;> simp [h]
  · split_ifs
    · exact (measurableSet_lt measurable_const (centeredHeight_measurable i k y)).inter
        (measurable_under_threshold (centeredHeight_measurable i k y) (T k))
    · exact MeasurableSet.univ

theorem rightEvent_measurable {n : ℕ} (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (y : ℝ) :
    MeasurableSet (rightEvent T i y) := by
  have hE : rightEvent T i y = ⋃ j : Fin (n+1),
      {x | i < j} ∩ {x | centeredHeight x i j y≤0} ∩
      ⋂ k : Fin (n+1), if i < k ∧ k < j then
        {x | 0<centeredHeight x i k y} ∩ {x | (centeredHeight x i k y : WithTop ℝ)<T k} else univ := by
    ext x
    simp only [rightEvent,mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨j,hji,h0,h⟩
      refine ⟨j,⟨hji,h0⟩,fun k=>?_ ⟩
      by_cases hk : i < k ∧ k < j
      · simpa [hk] using h k hk.1 hk.2
      · simp [hk]
    · rintro ⟨j,⟨hji,h0⟩,h⟩
      refine ⟨j,hji,h0,fun k hjk hki=>?_⟩
      simpa [hjk,hki] using h k
  rw [hE]
  refine MeasurableSet.iUnion (fun j=>(?_:MeasurableSet ({x : Fin n→ℝ | i < j})).inter
    (measurableSet_le (centeredHeight_measurable i j y) measurable_const) |>.inter
    (MeasurableSet.iInter (fun k=>?_)))
  · by_cases h : i < j <;> simp [h]
  · split_ifs
    · exact (measurableSet_lt measurable_const (centeredHeight_measurable i k y)).inter
        (measurable_under_threshold (centeredHeight_measurable i k y) (T k))
    · exact MeasurableSet.univ

theorem partialSum_coord {n : ℕ} (x : Fin n→ℝ) (i : Fin n) (j : ℕ) (b : ℝ) :
    partialSum n j (x+Pi.single i b)=partialSum n j x+(if i.val < j then b else 0) := by
  rw [partialSum, dotProduct_add,dotProduct_single]
  by_cases h : i.val < j <;> simp [partialSum,prefixCoeff,h]

theorem leftHeight_translation {n : ℕ} (i j : Fin (n+1)) (hi : 0 < i.val) (hj : j < i)
    (x : Fin n→ℝ) (y b : ℝ) :
    centeredHeight (x+Pi.single (⟨i.val-1,by omega⟩ : Fin n) b) i j (y+b) =
      centeredHeight x i j y := by
  unfold centeredHeight
  rw [partialSum_coord,partialSum_coord]
  have hj' : j.val < i.val := hj
  simp only [show ¬i.val-1 < j.val by omega, show i.val-1 < i.val by omega,if_false,if_true]
  ring

theorem rightHeight_translation {n : ℕ} (i j : Fin (n+1)) (hi : i.val < n) (hj : i < j)
    (x : Fin n→ℝ) (y b : ℝ) :
    centeredHeight (x+Pi.single (⟨i.val,hi⟩ : Fin n) (-b)) i j (y+b) =
      centeredHeight x i j y := by
  unfold centeredHeight
  rw [partialSum_coord,partialSum_coord]
  have hj' : i.val < j.val := hj
  simp only [hj',lt_irrefl,if_true,if_false]
  ring

theorem leftEvent_translation {n : ℕ} (T : Gaussian.Threshold (n+1)) (i : Fin (n+1))
    (hi : 0 < i.val) (y b : ℝ) :
    (fun x : Fin n→ℝ=>x+Pi.single (⟨i.val-1,by omega⟩ : Fin n) b) ⁻¹' leftEvent T i (y+b) =
      leftEvent T i y := by
  ext x
  simp only [Set.mem_preimage,leftEvent,mem_setOf_eq]
  constructor <;> rintro ⟨j,hj,h0,h⟩
  · rw [leftHeight_translation i j hi hj] at h0
    exact ⟨j,hj,h0,fun k hjk hki=>by simpa only [leftHeight_translation i k hi hki] using h k hjk hki⟩
  · exact ⟨j,hj,by simpa only [leftHeight_translation i j hi hj] using h0,
      fun k hjk hki=>by simpa only [leftHeight_translation i k hi hki] using h k hjk hki⟩

theorem rightEvent_translation {n : ℕ} (T : Gaussian.Threshold (n+1)) (i : Fin (n+1))
    (hi : i.val < n) (y b : ℝ) :
    (fun x : Fin n→ℝ=>x+Pi.single (⟨i.val,hi⟩ : Fin n) (-b)) ⁻¹' rightEvent T i (y+b) =
      rightEvent T i y := by
  ext x
  simp only [Set.mem_preimage,rightEvent,mem_setOf_eq]
  constructor <;> rintro ⟨j,hj,h0,h⟩
  · rw [rightHeight_translation i j hi hj] at h0
    exact ⟨j,hj,h0,fun k hik hkj=>by simpa only [rightHeight_translation i k hi hik] using h k hik hkj⟩
  · exact ⟨j,hj,by simpa only [rightHeight_translation i j hi hj] using h0,
      fun k hik hkj=>by simpa only [rightHeight_translation i k hi hik] using h k hik hkj⟩

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Set Real Filter
open scoped ENNReal Matrix
set_option maxHeartbeats 500000

theorem leftEvent_unit_shift {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (hi : 0 < i.val)
    (y b : ℝ) (hb : |b|≤1) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    (law n he).real (leftEvent T i y) ≤
      exp (((1/δ)-1)*inverseEnergy e/2)*((law n he).real (leftEvent T i (y+b)))^(1-δ) := by
  let j : Fin n := ⟨i.val-1,by omega⟩
  have hS := leftEvent_measurable T i (y+b)
  have h := toeplitz_coordinate_shift_holder he he' j b hb hS hδ hδ'
  have hm : Measurable (fun x : Fin n→ℝ=>x+Pi.single j b) := measurable_id.add measurable_const
  unfold Measure.real at h ⊢
  rw [Measure.map_apply hm hS,leftEvent_translation T i hi y b] at h
  exact h

theorem rightEvent_unit_shift {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (hi : i.val < n)
    (y b : ℝ) (hb : |b|≤1) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    (law n he).real (rightEvent T i y) ≤
      exp (((1/δ)-1)*inverseEnergy e/2)*((law n he).real (rightEvent T i (y+b)))^(1-δ) := by
  let j : Fin n := ⟨i.val,hi⟩
  have hS := rightEvent_measurable T i (y+b)
  have h := toeplitz_coordinate_shift_holder he he' j (-b) (by simpa only [abs_neg] using hb) hS hδ hδ'
  have hm : Measurable (fun x : Fin n→ℝ=>x+Pi.single j (-b)) := measurable_id.add measurable_const
  unfold Measure.real at h ⊢
  rw [Measure.map_apply hm hS,rightEvent_translation T i hi y b] at h
  exact h

theorem leftEvent_integrated_height {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (hi : 0 < i.val)
    {t y : ℝ} (hy : t≤y) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (hI : IntegrableOn (fun v=>(law n he).real (leftEvent T i v)) (Ici t)) :
    (law n he).real (leftEvent T i y) ≤
      exp (((1/δ)-1)*inverseEnergy e/2)*
        (∫ v in Ici t, (law n he).real (leftEvent T i v))^(1-δ) := by
  apply height_integrated_from_unit_shift _ (exp_pos _) hδ hδ' hy (fun _=>ENNReal.toReal_nonneg) hI
  intro v hv
  have hh := leftEvent_unit_shift he he' T i hi y (v-y)
    (by rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]; linarith [hv.2]) hδ hδ'
  simpa only [add_sub_cancel] using hh

theorem rightEvent_integrated_height {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (T : Gaussian.Threshold (n+1)) (i : Fin (n+1)) (hi : i.val < n)
    {t y : ℝ} (hy : t≤y) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (hI : IntegrableOn (fun v=>(law n he).real (rightEvent T i v)) (Ici t)) :
    (law n he).real (rightEvent T i y) ≤
      exp (((1/δ)-1)*inverseEnergy e/2)*
        (∫ v in Ici t, (law n he).real (rightEvent T i v))^(1-δ) := by
  apply height_integrated_from_unit_shift _ (exp_pos _) hδ hδ' hy (fun _=>ENNReal.toReal_nonneg) hI
  intro v hv
  have hh := rightEvent_unit_shift he he' T i hi y (v-y)
    (by rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]; linarith [hv.2]) hδ hδ'
  simpa only [add_sub_cancel] using hh

end OneExponent.GaussianSec3
