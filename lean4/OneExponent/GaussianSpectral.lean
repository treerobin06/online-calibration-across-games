import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! Fourier form of the two-half-field inequality. Frequency zero is the last
left column. Reversing left indices and starting the right polynomial one
frequency later describes arbitrary separated finite coefficient vectors. -/
noncomputable section
namespace OneExponent
namespace GaussianSpectral
open Complex Set MeasureTheory Metric Filter
open scoped ComplexConjugate Real Topology

def z (t : ℝ) := circleMap 0 1 t
theorem nz (t : ℝ) : ‖z t‖=1 := by simp [z,norm_circleMap_zero]
theorem cz : Continuous z := continuous_circleMap _ _
def w (e : ℝ) (t : ℝ) := ‖1-z t‖^(2*e)
def phase (e : ℝ) (v : ℂ) := (1-v) ^ ((2*e : ℝ) : ℂ)
def μ : Measure ℝ := volume.restrict (Icc 0 (2*Real.pi))
def poly {m : ℕ} (a : Fin m → ℂ) (v : ℂ) := ∑ i, a i * v^i.val

theorem continuous_poly {m : ℕ} (a : Fin m → ℂ) : Continuous (poly a) := by unfold poly; fun_prop
theorem differentiable_poly {m : ℕ} (a : Fin m → ℂ) : Differentiable ℂ (poly a) := by unfold poly; fun_prop

theorem phase_cont {e : ℝ} (he : 0 < e) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ContinuousAt (phase e) v := by
  have h1 : 0 ≤ (1-v).re := by simp; linarith [re_le_norm v]
  exact (continuousAt_cpow_const_of_re_pos (Or.inl h1)
    (show 0 < (((2*e:ℝ):ℂ)).re by simpa using (by linarith : 0 < 2*e))).comp
    (continuousAt_const.sub continuousAt_id)

theorem cancellation {e : ℝ} (he : 0 < e) (P : ℂ → ℂ) (hP : Differentiable ℂ P) :
    ∫ t, z t * P (z t) * phase e (z t) ∂μ = 0 := by
  let f (v : ℂ) := P v * phase e v
  have h := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    (f:=f) (c:=0) (s:=∅) (show (0:ℝ) ≤ 1 by norm_num) countable_empty
    (by
      intro v hv
      have hv' : ‖v‖ ≤ 1 := by simpa using hv
      exact ((hP v).continuousAt.mul (phase_cont he hv')).continuousWithinAt)
    (by
      intro v hv
      have hv' : ‖v‖ < 1 := by simpa using hv.1
      have hs : 1-v ∈ slitPlane := Or.inl (by simp; linarith [re_le_norm v])
      exact (hP v).mul ((differentiableAt_const (1:ℂ) |>.sub differentiableAt_id).cpow_const hs))
  rw [circleIntegral_def_Icc] at h
  have h1 : I * (∫ t, z t*P (z t)*phase e (z t) ∂μ) = 0 := by
    rw [←integral_const_mul]
    convert h using 1
    apply integral_congr_ae
    filter_upwards with t
    simp only [deriv_circleMap,smul_eq_mul,f,z]; ring
  exact (mul_eq_zero.mp h1).resolve_left I_ne_zero

theorem phase_disk {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/2) (t : ℝ) :
    ‖(w e t : ℂ) - (Real.cos (Real.pi*e) : ℂ)*phase e (z t)‖ ≤
    Real.sin (Real.pi*e)*w e t := by
  let x := 1-z t
  let α := x.arg*(2*e)
  let β := Real.pi*e
  have hre : 0 ≤ x.re := by dsimp [x]; simp; linarith [re_le_norm (z t),nz t]
  have hα : |α| ≤ β := by
    dsimp [α,β]; rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2*e)]
    nlinarith [mul_le_mul_of_nonneg_right (abs_arg_le_pi_div_two_iff.mpr hre) he]
  have hb0 : 0 ≤ β := mul_nonneg Real.pi_pos.le he
  have hb1 : β ≤ Real.pi/2 := by dsimp [β]; nlinarith [mul_le_mul_of_nonneg_left he' Real.pi_pos.le]
  have hc : Real.cos β ≤ Real.cos α := by
    rw [←Real.cos_abs α]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _,hα.trans (by linarith [Real.pi_pos])⟩
      ⟨hb0,by linarith [Real.pi_pos]⟩ hα
  have cb := Real.cos_nonneg_of_mem_Icc (x:=β) ⟨by linarith [Real.pi_pos],hb1⟩
  have sb := Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [Real.pi_pos])
  have ws : 0 ≤ w e t := Real.rpow_nonneg (norm_nonneg _) _
  let E : ℂ := (Real.cos α : ℂ) + Real.sin α * I
  have H : ‖(1:ℂ) - (Real.cos β : ℂ)*E‖ ≤ Real.sin β := by
    apply (sq_le_sq₀ (norm_nonneg _) sb).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [E,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
      mul_one,add_zero,zero_add,sub_zero,zero_sub]
    nlinarith [Real.sin_sq_add_cos_sq α,Real.sin_sq_add_cos_sq β,
      mul_nonneg cb (sub_nonneg.mpr hc),
      congrArg (fun r : ℝ => (Real.cos β)^2*r) (Real.sin_sq_add_cos_sq α)]
  have hrep : phase e (z t) = (w e t : ℂ)*E := cpow_ofReal x (2*e)
  rw [hrep, show (w e t : ℂ)-(Real.cos (Real.pi*e):ℂ)*((w e t:ℂ)*E) =
    (w e t:ℂ)*(1-(Real.cos β:ℂ)*E) by dsimp [β]; ring, norm_mul,Complex.norm_real,Real.norm_of_nonneg ws]
  exact (mul_le_mul_of_nonneg_left H ws).trans_eq (mul_comm _ _)

theorem cont_memLp (f : ℝ → ℝ) (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc (α:=ℝ) (a:=0) (b:=2*Real.pi) |>.exists_bound_of_continuousOn
    (f:=f) hf.continuousOn
  unfold μ
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Icc).mono hC)

def energy {m : ℕ} (e : ℝ) (a : Fin m → ℂ) : ℝ :=
  ∫ t, ‖poly a (z t)‖^2 * w e t ∂μ
def cross {m n : ℕ} (e : ℝ) (a : Fin m → ℂ) (b : Fin n → ℂ) : ℂ :=
  ∫ t, z t * (poly a (z t) * poly b (z t)) * (w e t : ℂ) ∂μ

/-- Unnormalized Fourier covariance (8); dividing every integral by 2π
cancels on the two sides. Coefficients can even be complex. -/
theorem canonical_correlation {m n : ℕ} {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2)
    (a : Fin m → ℂ) (b : Fin n → ℂ) :
    ‖cross e a b‖ ≤ Real.sin (Real.pi*e)*Real.sqrt (energy e a)*Real.sqrt (energy e b) := by
  let P := fun v => poly a v * poly b v
  let K := fun t => z t * P (z t)
  let U := fun t => ‖poly a (z t)‖ * Real.sqrt (w e t)
  let V := fun t => ‖poly b (z t)‖ * Real.sqrt (w e t)
  let β := Real.pi*e
  have hP : Differentiable ℂ P := (differentiable_poly a).mul (differentiable_poly b)
  have hK : Continuous K := cz.mul (hP.continuous.comp cz)
  have hW : Continuous (w e) := (Real.continuous_rpow_const (by linarith : 0 ≤ 2*e)).comp
    (continuous_const.sub cz).norm
  have hW0 (t : ℝ) : 0 ≤ w e t := Real.rpow_nonneg (norm_nonneg _) _
  have hU : Continuous U := ((continuous_poly a).comp cz).norm.mul (Real.continuous_sqrt.comp hW)
  have hV : Continuous V := ((continuous_poly b).comp cz).norm.mul (Real.continuous_sqrt.comp hW)
  have U0 (t : ℝ) : 0 ≤ U t := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have V0 (t : ℝ) : 0 ≤ V t := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hφ : Continuous (fun t => phase e (z t)) := continuous_iff_continuousAt.mpr
    fun t => (phase_cont he (nz t).le).comp cz.continuousAt
  have sb : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le he.le) (mul_le_of_le_one_right Real.pi_pos.le (he'.trans (by norm_num)))
  have can := cancellation he P hP
  change ∫ t, K t*phase e (z t) ∂μ = 0 at can
  let residual := fun t => K t * ((w e t : ℂ) - (Real.cos β:ℂ) * phase e (z t))
  have contR : Continuous residual := hK.mul ((Complex.continuous_ofReal.comp hW).sub
    (continuous_const.mul hφ))
  have hrewrite : cross e a b = ∫ t, residual t ∂μ := by
    have eqf : residual = fun t => K t*(w e t : ℂ)-(Real.cos β:ℂ)*(K t*phase e (z t)) := by
      funext t; dsimp [residual]; ring
    rw [eqf,integral_sub,integral_const_mul,can,mul_zero,sub_zero]; rfl
    · exact (hK.mul (Complex.continuous_ofReal.comp hW)).integrableOn_Icc
    · exact (continuous_const.mul (hK.mul hφ)).integrableOn_Icc
  have hpoint (t : ℝ) : ‖residual t‖ ≤ Real.sin β*(U t*V t) := by
    rw [show residual t = K t*((w e t:ℂ)-(Real.cos β:ℂ)*phase e (z t)) by rfl,norm_mul]
    apply (mul_le_mul_of_nonneg_left (phase_disk he.le he' t) (norm_nonneg _)).trans_eq
    dsimp [K,P,U,V,β]
    rw [norm_mul,nz,one_mul,norm_mul]
    nlinarith [Real.sq_sqrt (hW0 t),
      congrArg (fun x : ℝ => ‖poly a (z t)‖*‖poly b (z t)‖*Real.sin (Real.pi*e)*x) (Real.sq_sqrt (hW0 t))]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall U0) (Filter.Eventually.of_forall V0)
    (by simpa using cont_memLp U hU) (by simpa using cont_memLp V hV)
  have aSq : (fun t => (U t)^(2:ℝ)) = fun t => ‖poly a (z t)‖^2*w e t := by
    funext t; simp [U,Real.rpow_two,mul_pow,Real.sq_sqrt (hW0 t)]
  have bSq : (fun t => (V t)^(2:ℝ)) = fun t => ‖poly b (z t)‖^2*w e t := by
    funext t; simp [V,Real.rpow_two,mul_pow,Real.sq_sqrt (hW0 t)]
  rw [aSq,bSq,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hholder
  rw [hrewrite]
  calc
    _ ≤ ∫ t, ‖residual t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, Real.sin β*(U t*V t) ∂μ := integral_mono contR.norm.integrableOn_Icc
      (continuous_const.mul (hU.mul hV)).integrableOn_Icc hpoint
    _ = Real.sin β*(∫ t, U t*V t ∂μ) := integral_const_mul _ _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hholder sb
      simpa [energy,mul_assoc] using h
/-- Real-coefficient Fourier bilinear forms with the normalization dθ/(2π).
The left polynomial uses frequencies 0,-1,...; the right uses 1,2,....
Conjugating the left polynomial thus gives 'poly a'. Empty columns can be
represented by zero coefficients. -/
def leftFourier {m : ℕ} (a : Fin m → ℝ) (t : ℝ) :=
  conj (poly (fun i => (a i:ℂ)) (z t))
def rightFourier {m : ℕ} (a : Fin m → ℝ) (t : ℝ) :=
  z t * poly (fun i => (a i:ℂ)) (z t)
def covariance (e : ℝ) (f g : ℝ → ℂ) :=
  (∫ t, (conj (f t)*g t*(w e t:ℂ)).re ∂μ)/(2*Real.pi)
def variance (e : ℝ) (f : ℝ → ℂ) :=
  (∫ t, ‖f t‖^2*w e t ∂μ)/(2*Real.pi)

theorem separated_fourier_covariance {m n : ℕ} {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2)
    (a : Fin m → ℝ) (b : Fin n → ℝ) :
    |covariance e (leftFourier a) (rightFourier b)| ≤
    Real.sin (Real.pi*e)*Real.sqrt (variance e (leftFourier a))*Real.sqrt (variance e (rightFourier b)) := by
  let A := fun i => (a i:ℂ)
  let B := fun i => (b i:ℂ)
  have ha : variance e (leftFourier a) = energy e A / (2*Real.pi) := by
    simp [variance,leftFourier,energy,A]
  have hb : variance e (rightFourier b) = energy e B / (2*Real.pi) := by
    simp [variance,rightFourier,energy,B,norm_mul,nz]
  have hW : Continuous (w e) := (Real.continuous_rpow_const (by linarith : 0 ≤ 2*e)).comp
    (continuous_const.sub cz).norm
  have hx : covariance e (leftFourier a) (rightFourier b) = (cross e A B).re / (2*Real.pi) := by
    unfold covariance cross
    congr 1
    calc
      _ = ∫ t, (z t*(poly A (z t)*poly B (z t))*(w e t:ℂ)).re ∂μ := by
        apply integral_congr_ae; filter_upwards with t
        simp only [leftFourier,rightFourier,starRingEnd_self_apply]
        apply congrArg Complex.re; dsimp only [A,B]; ring
      _ = _ := integral_re (𝕜:=ℂ) (((cz.mul (((continuous_poly A).comp cz).mul
        ((continuous_poly B).comp cz))).mul (Complex.continuous_ofReal.comp hW)).integrableOn_Icc)
  let k := 2*Real.pi
  have hk : 0 < k := Real.two_pi_pos
  have hv := (abs_re_le_norm (cross e A B)).trans (canonical_correlation he he' A B)
  rw [ha,hb,hx,abs_div,abs_of_pos Real.two_pi_pos,Real.sqrt_div' _ Real.two_pi_pos.le,
    Real.sqrt_div' _ Real.two_pi_pos.le]
  apply (div_le_div_of_nonneg_right hv hk.le).trans_eq
  change _/k = _ * (_/Real.sqrt k) * (_/Real.sqrt k)
  field_simp [(Real.sqrt_pos.mpr hk).ne',hk.ne']

/-- The finite Gram block in real coordinates. -/
def gram {m n : ℕ} (e : ℝ) (f : Fin m → ℝ → ℂ) (g : Fin n → ℝ → ℂ) :
    Matrix (Fin m) (Fin n) ℝ := fun i j => covariance e (f i) (g j)
def lin {m : ℕ} (a : Fin m → ℝ) (f : Fin m → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ i, (a i:ℂ)*f i t
def lBasis {m : ℕ} (i : Fin m) (t : ℝ) := conj (z t^i.val)
def rBasis {m : ℕ} (i : Fin m) (t : ℝ) := z t*(z t^i.val)
open scoped Matrix
theorem gram_form {m n : ℕ} {e : ℝ} (he : 0 ≤ e) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (f : Fin m → ℝ → ℂ) (g : Fin n → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    covariance e (lin a f) (lin b g) = a ⬝ᵥ ((gram e f g) *ᵥ b) := by
  let K := fun i j (t:ℝ) => (conj (f i t)*g j t*(w e t:ℂ)).re
  have hW : Continuous (w e) := (Real.continuous_rpow_const (by linarith : 0 ≤ 2*e)).comp
    (continuous_const.sub cz).norm
  have hK (i j) : Continuous (K i j) := Complex.continuous_re.comp
    ((((Complex.continuous_conj.comp (hf i)).mul (hg j))).mul (Complex.continuous_ofReal.comp hW))
  have hterm (i j) : Integrable (fun t => a i*(b j*K i j t)) μ :=
    (continuous_const.mul (continuous_const.mul (hK i j))).integrableOn_Icc
  have ident (t:ℝ) : (conj (lin a f t)*lin b g t*(w e t:ℂ)).re =
      ∑ i, ∑ j, a i*(b j*K i j t) := by
    unfold lin; simp only [map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [K]; ring
  simp only [covariance,ident,Matrix.mulVec,dotProduct,gram]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hterm i j)),
    Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finset_sum _ (fun j _ => hterm i j),Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [integral_const_mul,integral_const_mul]
  unfold K; ring

theorem matrix_correlation {m n : ℕ} {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2)
    (a : Fin m → ℝ) (b : Fin n → ℝ) :
    |a ⬝ᵥ ((gram e lBasis rBasis) *ᵥ b)| ≤ Real.sin (Real.pi*e)*
    Real.sqrt (a ⬝ᵥ ((gram e lBasis lBasis) *ᵥ a))*
    Real.sqrt (b ⬝ᵥ ((gram e rBasis rBasis) *ᵥ b)) := by
  have hl {k : ℕ} (i : Fin k) : Continuous (lBasis i) := Complex.continuous_conj.comp (cz.pow _)
  have hr {k : ℕ} (i : Fin k) : Continuous (rBasis i) := cz.mul (cz.pow _)
  have eql : lin a lBasis = leftFourier a := by
    funext t; simp [lin,leftFourier,lBasis,poly]
  have eqr : lin b rBasis = rightFourier b := by
    funext t; simp only [lin,rightFourier,rBasis,poly,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have var (F : ℝ → ℂ) : covariance e F F = variance e F := by
    simp only [covariance,variance,←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_mul,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [←gram_form he.le a b _ _ hl hr,←gram_form he.le a a _ _ hl hl,
    ←gram_form he.le b b _ _ hr hr,eql,eqr,var,var]
  exact separated_fourier_covariance he he' a b
end GaussianSpectral
end OneExponent
