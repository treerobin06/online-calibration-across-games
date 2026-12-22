import OneExponent.GaussianPathLaw
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Support

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 1000000

def gaussOne := gaussianReal 0 1

instance gaussOne_probability : IsProbabilityMeasure gaussOne := by unfold gaussOne; infer_instance

theorem gauss_abs_integrable : Integrable (fun z : ℝ=>|z|) gaussOne := by
  unfold gaussOne
  rw [gaussianReal_of_var_ne_zero _ (by norm_num)]
  apply (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (Eventually.of_forall (fun _=>gaussianPDF_lt_top))).mpr
  simp only [toReal_gaussianPDF,smul_eq_mul,standard_density]
  have h := bell_first_abs.norm.const_mul invSqrtTwoPi
  convert h using 1
  funext x
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bell_nonneg _)]
  ring

structure BoundedC2 where
  val : ℝ→ℝ
  d1 : ℝ→ℝ
  d2 : ℝ→ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  hA : 0≤A
  hB : 0≤B
  hC : 0≤C
  v_bound : ∀ x, |val x|≤A
  d1_bound : ∀ x, |d1 x|≤B
  d2_bound : ∀ x, |d2 x|≤C
  v_deriv : ∀ x, HasDerivAt val (d1 x) x
  d1_deriv : ∀ x, HasDerivAt d1 (d2 x) x
  d2_measurable : Measurable d2

theorem boundedC2_val_cont (f : BoundedC2) : Continuous f.val :=
  continuous_iff_continuousAt.mpr (fun x=>(f.v_deriv x).continuousAt)

theorem boundedC2_d1_cont (f : BoundedC2) : Continuous f.d1 :=
  continuous_iff_continuousAt.mpr (fun x=>(f.d1_deriv x).continuousAt)

def affineHeat (f : ℝ→ℝ) (x b : ℝ) : ℝ := ∫ z, f (x+b*z) ∂gaussOne

theorem bounded_affine_integrable (f : ℝ→ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ u, |f u|≤B) (x b : ℝ) :
    Integrable (fun z=>f (x+b*z)) gaussOne := by
  apply Integrable.mono (integrable_const B)
    (hf.comp (by fun_prop)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z=>by
    simp only [Real.norm_eq_abs]; exact (hB _).trans (le_abs_self _))

theorem affine_curve_deriv (f f' : ℝ→ℝ) (hder : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Measurable f') {B C : ℝ} (hB : ∀ u, |f u|≤B) (hC : ∀ u, |f' u|≤C)
    (hC₀ : 0≤C) {a a' b b' : ℝ→ℝ} {t ε : ℝ} {A D : ℝ} (hε : 0<ε)
    (ha : ∀ u∈Metric.ball t ε, HasDerivAt a (a' u) u)
    (hb : ∀ u∈Metric.ball t ε, HasDerivAt b (b' u) u)
    (hA : ∀ u∈Metric.ball t ε, |a' u|≤A) (hD : ∀ u∈Metric.ball t ε, |b' u|≤D) :
    HasDerivAt (fun u=>affineHeat f (a u) (b u))
      (∫ z,f' (a t+b t*z)*(a' t+b' t*z) ∂gaussOne) t := by
  let F (u z : ℝ) := f (a u+b u*z)
  let F' (u z : ℝ) := f' (a u+b u*z)*(a' u+b' u*z)
  let M (z : ℝ) := C*(A+D*|z|)
  have hf : Measurable f := (continuous_iff_continuousAt.mpr (fun x=>(hder x).continuousAt)).measurable
  have hM : Integrable M gaussOne := ((integrable_const A).add (gauss_abs_integrable.const_mul D)).const_mul C
  have hBound : ∀ᵐ z ∂gaussOne, ∀ u∈Metric.ball t ε, ‖F' u z‖≤M z := by
    refine Eventually.of_forall (fun z u hu=>?_ )
    change |f' (a u+b u*z)*(a' u+b' u*z)|≤C*(A+D*|z|)
    rw [abs_mul]
    have hlin : |a' u + b' u*z|≤A+D*|z| := by
      exact (abs_add_le _ _).trans (add_le_add (hA u hu)
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hD u hu) (abs_nonneg _)))
    exact mul_le_mul (hC _) hlin (abs_nonneg _) hC₀
  have hDiff : ∀ᵐ z ∂gaussOne, ∀ u∈Metric.ball t ε,
      HasDerivAt (fun v=>F v z) (F' u z) u := by
    exact Eventually.of_forall (fun z u hu=> (hder _).comp u ((ha u hu).add ((hb u hu).mul_const z)))
  have hMeas (u : ℝ) : AEStronglyMeasurable (F u) gaussOne :=
    (hf.comp (by fun_prop)).aestronglyMeasurable
  have hMeas' : AEStronglyMeasurable (F' t) gaussOne :=
    ((hf'.comp (by fun_prop : Measurable (fun z : ℝ=>a t+b t*z))).mul (by fun_prop)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    (Eventually.of_forall hMeas) (bounded_affine_integrable f hf hB _ _) hMeas' hBound hM hDiff).2

def heat1D (f : ℝ→ℝ) (s x : ℝ) := affineHeat f x (sqrt s)

theorem heat1D_x (f : BoundedC2) (s x : ℝ) :
    HasDerivAt (heat1D f.val s) (heat1D f.d1 s x) x := by
  have h := affine_curve_deriv f.val f.d1 f.v_deriv (boundedC2_d1_cont f).measurable
    f.v_bound f.d1_bound f.hB
    (a:=id) (a':=fun _=>1) (b:=fun _=>sqrt s) (b':=fun _=>0)
    (t:=x) (ε:=1) (A:=1) (D:=0) (by norm_num)
    (fun u _=>hasDerivAt_id u) (fun u _=>hasDerivAt_const u _)
    (fun u _=>by norm_num) (fun u _=>by norm_num)
  simpa [heat1D,affineHeat] using h

theorem heat1D_time (f : BoundedC2) {s : ℝ} (hs : 0<s) (x : ℝ) :
    HasDerivAt (fun t=>heat1D f.val t x) (heat1D f.d2 s x/2) s := by
  have hpos (u : ℝ) (hu : u∈Metric.ball s (s/2)) : s/2<u := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    linarith [hu.1]
  have hg : HasDerivAt (fun t=>heat1D f.val t x)
      (∫ z,f.d1 (x+sqrt s*z)*(z/(2*sqrt s)) ∂gaussOne) s := by
    have hh := affine_curve_deriv f.val f.d1 f.v_deriv (boundedC2_d1_cont f).measurable
      f.v_bound f.d1_bound f.hB
      (a:=fun _=>x) (a':=fun _=>0) (b:=sqrt) (b':=fun u=>1/(2*sqrt u))
      (t:=s) (ε:=s/2) (A:=0) (D:=1/(2*sqrt (s/2))) (by positivity)
      (fun u _=>hasDerivAt_const u _) (fun u hu=>Real.hasDerivAt_sqrt (by linarith [hpos u hu]))
      (fun u _=>by norm_num) (fun u hu=>by
        rw [abs_of_nonneg (by positivity)]
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hpos u hu).le) (by norm_num))
    convert hh using 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun z=>by dsimp only; ring)
  have hS := standard_integration_by_parts
    (f:=fun z=>f.d1 (x+sqrt s*z)) (f':=fun z=>f.d2 (x+sqrt s*z)*sqrt s)
    (K:=f.B) (K':=f.C*sqrt s)
    (fun z=>(f.d1_deriv _).comp z (by simpa only [id_eq,mul_one] using ((hasDerivAt_id z |>.const_mul (sqrt s)).const_add x)))
    ((f.d2_measurable.comp (by fun_prop)).mul_const _)
    (fun z=>f.d1_bound _)
    (fun z=>by rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]; exact mul_le_mul_of_nonneg_right (f.d2_bound _) (sqrt_nonneg _))
  have he : (∫ z,f.d1 (x+sqrt s*z)*(z/(2*sqrt s)) ∂gaussOne) = heat1D f.d2 s x/2 := by
    unfold heat1D affineHeat gaussOne
    calc
      _ = (∫ z,z*f.d1 (x+sqrt s*z) ∂gaussianReal 0 1)/(2*sqrt s) := by
        rw [←integral_div]
        apply integral_congr_ae
        exact Eventually.of_forall (fun z=>by ring)
      _ = _ := by rw [hS,integral_mul_const]; field_simp [sqrt_ne_zero'.mpr hs]; ring
  exact he ▸ hg

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 500000

structure PositiveC2 extends BoundedC2 where
  lower : ℝ
  lower_pos : 0<lower
  v_lower : ∀ x, lower≤val x

theorem heat_lower (f : PositiveC2) (s x : ℝ) :
    f.lower≤heat1D f.val s x := by
  have hI := bounded_affine_integrable f.val (boundedC2_val_cont f.toBoundedC2).measurable f.v_bound x (sqrt s)
  have h := integral_mono (integrable_const f.lower) hI (fun z=>f.v_lower (x+sqrt s*z))
  simpa [heat1D,affineHeat] using h

theorem heat1D_d1_x (f : BoundedC2) (s x : ℝ) :
    HasDerivAt (heat1D f.d1 s) (heat1D f.d2 s x) x := by
  have h := affine_curve_deriv f.d1 f.d2 f.d1_deriv f.d2_measurable
    f.d1_bound f.d2_bound f.hC
    (a:=id) (a':=fun _=>1) (b:=fun _=>sqrt s) (b':=fun _=>0)
    (t:=x) (ε:=1) (A:=1) (D:=0) (by norm_num)
    (fun u _=>hasDerivAt_id u) (fun u _=>hasDerivAt_const u _)
    (fun u _=>by norm_num) (fun u _=>by norm_num)
  simpa [heat1D,affineHeat] using h

theorem heat_characteristic_curve (f : BoundedC2) (ξ : ℝ) {t : ℝ}
    (ht : 0<t) (ht' : t<1) :
    HasDerivAt (fun u=>heat1D f.val (1-u) (sqrt u*ξ))
      (heat1D f.d1 (1-t) (sqrt t*ξ)*(ξ/(2*sqrt t)) -
        heat1D f.d2 (1-t) (sqrt t*ξ)/2) t := by
  let δ : ℝ := min (t/2) ((1-t)/2)
  have hd : 0<δ := lt_min (by positivity) (by linarith)
  have hL (u : ℝ) (hu : u∈Metric.ball t δ) : t/2<u := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    have hh : δ≤t/2 := min_le_left _ _
    linarith [hu.1]
  have hR (u : ℝ) (hu : u∈Metric.ball t δ) : (1-t)/2<1-u := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    have hh : δ≤(1-t)/2 := min_le_right _ _
    linarith [hu.2]
  have hLeft (u : ℝ) (hu : u∈Metric.ball t δ) :
      HasDerivAt (fun v=>sqrt v*ξ) (ξ/(2*sqrt u)) u := by
    convert (Real.hasDerivAt_sqrt (by linarith [hL u hu] : u≠0)).mul_const ξ using 1
    ring
  have hRight (u : ℝ) (hu : u∈Metric.ball t δ) :
      HasDerivAt (fun v=>sqrt (1-v)) (-(1/(2*sqrt (1-u)))) u := by
    simpa only [id_eq,zero_sub,mul_neg,mul_one] using
      (Real.hasDerivAt_sqrt (by linarith [hR u hu] : 1-u≠0)).comp u
        ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u))
  have hAg := affine_curve_deriv f.val f.d1 f.v_deriv (boundedC2_d1_cont f).measurable
    f.v_bound f.d1_bound f.hB
    (a:=fun v=>sqrt v*ξ) (a':=fun u=>ξ/(2*sqrt u))
    (b:=fun v=>sqrt (1-v)) (b':=fun u=> -(1/(2*sqrt (1-u))))
    (t:=t) (ε:=δ) (A:=|ξ|/(2*sqrt (t/2))) (D:=1/(2*sqrt ((1-t)/2))) hd hLeft hRight
    (fun u hu=>by
      rw [abs_div,abs_of_nonneg (by positivity : 0≤2*sqrt u)]
      apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hL u hu).le) (by norm_num))
    (fun u hu=>by
      rw [abs_neg,abs_of_nonneg (by positivity)]
      apply one_div_le_one_div_of_le (mul_pos (by norm_num) (sqrt_pos.mpr (by linarith : 0<(1-t)/2)))
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hR u hu).le) (by norm_num))
  let a := sqrt t*ξ
  let b := sqrt (1-t)
  have hb : 0<b := sqrt_pos.mpr (by linarith)
  have hI₁ := bounded_affine_integrable f.d1 (boundedC2_d1_cont f).measurable f.d1_bound a b
  have hI₂ : Integrable (fun z=>z*f.d1 (a+b*z)) gaussOne := by
    apply Integrable.mono (gauss_abs_integrable.const_mul f.B)
      ((measurable_id.mul ((boundedC2_d1_cont f).measurable.comp (by fun_prop))).aestronglyMeasurable)
    exact Eventually.of_forall (fun z=>by
      simp only [Real.norm_eq_abs,abs_mul,id_eq,Function.comp_apply,abs_abs,abs_of_nonneg f.hB, mul_comm f.B]
      exact mul_le_mul_of_nonneg_left (f.d1_bound _) (abs_nonneg _))
  have hS := standard_integration_by_parts
    (f:=fun z=>f.d1 (a+b*z)) (f':=fun z=>f.d2 (a+b*z)*b)
    (K:=f.B) (K':=f.C*b)
    (fun z=>(f.d1_deriv _).comp z (by simpa only [id_eq,mul_one] using
      ((hasDerivAt_id z |>.const_mul b).const_add a)))
    ((f.d2_measurable.comp (by fun_prop)).mul_const _)
    (fun z=>f.d1_bound _)
    (fun z=>by rw [abs_mul,abs_of_nonneg hb.le]; exact mul_le_mul_of_nonneg_right (f.d2_bound _) hb.le)
  have hEq :
      (∫ z,f.d1 (a+b*z)*(ξ/(2*sqrt t)+ -(1/(2*b))*z) ∂gaussOne) =
      heat1D f.d1 (1-t) a*(ξ/(2*sqrt t))-heat1D f.d2 (1-t) a/2 := by
    calc
      _ = ∫ z, (f.d1 (a+b*z)*(ξ/(2*sqrt t)) - (z*f.d1 (a+b*z))/(2*b)) ∂gaussOne := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun _=>by ring)
      _ = _ := by
        rw [integral_sub (hI₁.mul_const _) (hI₂.div_const _),integral_mul_const,
          integral_div,gaussOne,hS,integral_mul_const]
        unfold heat1D affineHeat gaussOne
        change (∫ z, f.d1 (a+b*z) ∂gaussianReal 0 1)*(ξ/(2*sqrt t)) -
          (∫ z,f.d2 (a+b*z) ∂gaussianReal 0 1)*b/(2*b) =
          (∫ z, f.d1 (a+b*z) ∂gaussianReal 0 1)*(ξ/(2*sqrt t)) -
            (∫ z, f.d2 (a+b*z) ∂gaussianReal 0 1)/2
        field_simp [hb.ne', (sqrt_pos.mpr ht).ne']; ring
  exact hEq ▸ hAg

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 600000

def ph (f : PositiveC2) (α s x : ℝ) := heat1D f.val s x ^ α

def ph₁ (f : PositiveC2) (α s x : ℝ) :=
  α * heat1D f.val s x ^ (α-1) * heat1D f.d1 s x

def ph₂ (f : PositiveC2) (α s x : ℝ) :=
  α * heat1D f.val s x ^ (α-1) * heat1D f.d2 s x +
    α * (α-1) * heat1D f.val s x ^ (α-2) * (heat1D f.d1 s x)^2

theorem heat_strict (f : PositiveC2) (s x : ℝ) : 0<heat1D f.val s x :=
  f.lower_pos.trans_le (heat_lower f s x)

theorem ph_pos (f : PositiveC2) (α s x : ℝ) : 0<ph f α s x :=
  rpow_pos_of_pos (heat_strict f s x) α

theorem ph_x (f : PositiveC2) (α s x : ℝ) :
    HasDerivAt (ph f α s) (ph₁ f α s x) x := by
  have h := (heat1D_x f.toBoundedC2 s x).rpow_const (p:=α) (Or.inl (heat_strict f s x).ne')
  convert h using 1; simp [ph,ph₁,mul_assoc,mul_comm,mul_left_comm]

theorem ph₁_x (f : PositiveC2) (α s x : ℝ) :
    HasDerivAt (ph₁ f α s) (ph₂ f α s x) x := by
  have h := ((heat1D_x f.toBoundedC2 s x).rpow_const (p:=α-1) (Or.inl (heat_strict f s x).ne')).const_mul α
  convert h.mul (heat1D_d1_x f.toBoundedC2 s x) using 1
  simp only [ph₂]
  rw [show α-1-1=α-2 by ring]
  ring

theorem ph_curved (f : PositiveC2) {α : ℝ} (hα : 0<α) (ξ : ℝ) {t : ℝ}
    (ht : 0<t) (ht' : t<1) :
    HasDerivAt (fun u=>ph f α (1-u) (sqrt u*ξ))
      (ph₁ f α (1-t) (sqrt t*ξ)*(ξ/(2*sqrt t)) -
        ph₂ f α (1-t) (sqrt t*ξ)/2 -
        ((1-α)/α)*(ph₁ f α (1-t) (sqrt t*ξ))^2/(2*ph f α (1-t) (sqrt t*ξ))) t := by
  let B := heat1D f.val (1-t) (sqrt t*ξ)
  have hB : 0<B := heat_strict f _ _
  have h := (heat_characteristic_curve f.toBoundedC2 ξ ht ht').rpow_const (p:=α) (Or.inl hB.ne')
  convert h using 1
  have hp : (B^(α-1))^2=B^(α-2)*B^α := by
    rw [←rpow_two (B^(α-1)),←rpow_mul hB.le,←rpow_add hB]
    congr 1
    ring
  have hz : B^α≠0 := (rpow_pos_of_pos hB α).ne'
  let C := heat1D f.d1 (1-t) (sqrt t*ξ)
  let D := heat1D f.d2 (1-t) (sqrt t*ξ)
  let A := ξ/(2*sqrt t)
  change α*B^(α-1)*C*A - (α*B^(α-1)*D + α*(α-1)*B^(α-2)*C^2)/2 -
    ((1-α)/α)*(α*B^(α-1)*C)^2/(2*B^α) = (C*A-D/2)*α*B^(α-1)
  rw [mul_pow,mul_pow,hp]
  field_simp [hα.ne',hz]
  ring

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 600000

theorem heat_bound (f : ℝ→ℝ) {K : ℝ} (hf : ∀ x, |f x|≤K) (s x : ℝ) :
    |heat1D f s x|≤K := by
  rw [←Real.norm_eq_abs,heat1D,affineHeat]
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono_of_nonneg (μ:=gaussOne)
    (Eventually.of_forall (fun z : ℝ=>norm_nonneg (f (x+sqrt s*z)))) (integrable_const K)
    (Eventually.of_forall (fun z : ℝ=>by simpa only [Real.norm_eq_abs] using hf (x+sqrt s*z)))
  simpa using h

theorem heat_meas (f : ℝ→ℝ) (hf : Measurable f) :
    Measurable (fun sx : ℝ×ℝ=>heat1D f sx.1 sx.2) := by
  have H : Measurable (fun p : (ℝ×ℝ)×ℝ=>f (p.1.2+sqrt p.1.1*p.2)) :=
    hf.comp (by fun_prop)
  exact H.stronglyMeasurable.integral_prod_right'.measurable

theorem ph_meas (f : PositiveC2) (α : ℝ) : Measurable (fun p : ℝ×ℝ=>ph f α p.1 p.2) :=
  (heat_meas _ (boundedC2_val_cont f.toBoundedC2).measurable).pow measurable_const

theorem ph₁_meas (f : PositiveC2) (α : ℝ) : Measurable (fun p : ℝ×ℝ=>ph₁ f α p.1 p.2) := by
  exact (measurable_const.mul ((heat_meas _ (boundedC2_val_cont f.toBoundedC2).measurable).pow measurable_const)).mul
    (heat_meas _ (boundedC2_d1_cont f.toBoundedC2).measurable)

theorem ph₂_meas (f : PositiveC2) (α : ℝ) : Measurable (fun p : ℝ×ℝ=>ph₂ f α p.1 p.2) := by
  exact ((measurable_const.mul ((heat_meas _ (boundedC2_val_cont f.toBoundedC2).measurable).pow measurable_const)).mul
    (heat_meas _ f.d2_measurable)).add
    ((measurable_const.mul ((heat_meas _ (boundedC2_val_cont f.toBoundedC2).measurable).pow measurable_const)).mul
      ((heat_meas _ (boundedC2_d1_cont f.toBoundedC2).measurable).pow_const 2))

theorem ph_bounded (f : PositiveC2) {α : ℝ} (hα : 0≤α) (s x : ℝ) :
    |ph f α s x|≤f.A^α := by
  rw [abs_of_pos (ph_pos f α s x)]
  apply rpow_le_rpow (heat_strict f s x).le _ hα
  exact (le_abs_self _).trans (heat_bound f.val f.v_bound s x)

theorem ph_lower (f : PositiveC2) {α : ℝ} (hα : 0≤α) (s x : ℝ) :
    f.lower^α≤ph f α s x := rpow_le_rpow f.lower_pos.le (heat_lower f s x) hα

theorem neg_power_bound {b B r : ℝ} (hb : 0<b) (hh : b≤B) (hr : r≤0) :
    B^r≤b^r := by
  by_cases hr' : r=0
  · simp [hr']
  · exact rpow_le_rpow_of_nonpos hb hh hr

theorem ph₁_bounded (f : PositiveC2) {α : ℝ} (hα : 0≤α) (hα' : α≤1) (s x : ℝ) :
    |ph₁ f α s x|≤α*f.lower^(α-1)*f.B := by
  simp only [ph₁,abs_mul,abs_of_nonneg hα,abs_of_nonneg (rpow_nonneg (heat_strict f s x).le _)]
  have h := neg_power_bound f.lower_pos (heat_lower f s x) (sub_nonpos.mpr hα')
  exact mul_le_mul (mul_le_mul_of_nonneg_left h hα) (heat_bound f.d1 f.d1_bound s x)
    (abs_nonneg _) (mul_nonneg hα (rpow_nonneg f.lower_pos.le _))

theorem ph₂_bounded (f : PositiveC2) {α : ℝ} (hα : 0≤α) (hα' : α≤1) (s x : ℝ) :
    |ph₂ f α s x|≤α*f.lower^(α-1)*f.C+α*(1-α)*f.lower^(α-2)*f.B^2 := by
  unfold ph₂
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simp only [abs_mul,abs_of_nonneg hα,abs_of_nonneg (rpow_nonneg (heat_strict f s x).le _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (neg_power_bound f.lower_pos (heat_lower f s x) (sub_nonpos.mpr hα')) hα)
      (heat_bound f.d2 f.d2_bound s x) (abs_nonneg _) (mul_nonneg hα (rpow_nonneg f.lower_pos.le _))
  · simp only [abs_mul,abs_of_nonneg hα,abs_of_nonpos (sub_nonpos.mpr hα'),
      neg_sub,abs_of_nonneg (rpow_nonneg (heat_strict f s x).le _),abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (neg_power_bound f.lower_pos (heat_lower f s x) (by linarith))
      (mul_nonneg hα (sub_nonneg.mpr hα')))
      (pow_le_pow_left₀ (abs_nonneg _) (heat_bound f.d1 f.d1_bound s x) _)
      (sq_nonneg _) (mul_nonneg (mul_nonneg hα (sub_nonneg.mpr hα')) (rpow_nonneg f.lower_pos.le _))

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 650000

def gaussPair := gaussOne.prod gaussOne
instance gaussPair_probability : IsProbabilityMeasure gaussPair := by unfold gaussPair; infer_instance

theorem pair_bounded_integrable (f : ℝ×ℝ→ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ x, |f x|≤K) : Integrable f gaussPair :=
  Integrable.mono (integrable_const K) hf.aestronglyMeasurable
    (Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs] using (hK x).trans (le_abs_self K)))

theorem pair_mul_fst_integrable (f : ℝ×ℝ→ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ x, |f x|≤K) : Integrable (fun x=>x.1*f x) gaussPair := by
  have h0 : 0≤K := (abs_nonneg _).trans (hK (0,0))
  have hI : Integrable (fun x : ℝ×ℝ=>|x.1| * K) gaussPair :=
    Integrable.mul_prod gauss_abs_integrable (integrable_const K)
  apply Integrable.mono hI (measurable_fst.mul hf).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    simp only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _))

theorem pair_mul_snd_integrable (f : ℝ×ℝ→ℝ) (hf : Measurable f) {K : ℝ}
    (hK : ∀ x, |f x|≤K) : Integrable (fun x=>x.2*f x) gaussPair := by
  have h0 : 0≤K := (abs_nonneg _).trans (hK (0,0))
  have hI : Integrable (fun x : ℝ×ℝ=>K * |x.2|) gaussPair :=
    Integrable.mul_prod (integrable_const K) gauss_abs_integrable
  apply Integrable.mono hI (measurable_snd.mul hf).aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    simp only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg h0,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _))

theorem gaussian_pair_stein_fst (f df : ℝ×ℝ→ℝ)
    (hf : Measurable f) (hdf : Measurable df) {K K' : ℝ}
    (hK : ∀ x, |f x|≤K) (hK' : ∀ x, |df x|≤K')
    (h : ∀ x y, HasDerivAt (fun u=>f (u,y)) (df (x,y)) x) :
    (∫ q,q.1*f q ∂gaussPair) = ∫ q,df q ∂gaussPair := by
  have hi := pair_mul_fst_integrable f hf hK
  have hi' := pair_bounded_integrable df hdf hK'
  unfold gaussPair at *
  rw [integral_prod_symm _ hi,integral_prod_symm _ hi']
  apply integral_congr_ae
  refine Eventually.of_forall (fun y=>?_ )
  exact standard_integration_by_parts (f:=fun x=>f (x,y)) (f':=fun x=>df (x,y))
    (fun x=>h x y) (hdf.comp (by fun_prop)) (fun x=>hK _) (fun x=>hK' _)

theorem gaussian_pair_stein_snd (f df : ℝ×ℝ→ℝ)
    (hf : Measurable f) (hdf : Measurable df) {K K' : ℝ}
    (hK : ∀ x, |f x|≤K) (hK' : ∀ x, |df x|≤K')
    (h : ∀ x y, HasDerivAt (fun u=>f (x,u)) (df (x,y)) y) :
    (∫ q,q.2*f q ∂gaussPair) = ∫ q,df q ∂gaussPair := by
  have hi := pair_mul_snd_integrable f hf hK
  have hi' := pair_bounded_integrable df hdf hK'
  unfold gaussPair at *
  rw [integral_prod _ hi,integral_prod _ hi']
  apply integral_congr_ae
  refine Eventually.of_forall (fun x=>?_ )
  exact standard_integration_by_parts (f:=fun y=>f (x,y)) (f':=fun y=>df (x,y))
    (fun y=>h x y) (hdf.comp (by fun_prop)) (fun y=>hK _) (fun y=>hK' _)

theorem gaussian_pair_stein_lin (f dx dy : ℝ×ℝ→ℝ) (a b : ℝ)
    (hf : Measurable f) (hx : Measurable dx) (hy : Measurable dy)
    {K Kx Ky : ℝ} (hK : ∀ z, |f z|≤K) (hKx : ∀ z, |dx z|≤Kx) (hKy : ∀ z, |dy z|≤Ky)
    (h₁ : ∀ x y, HasDerivAt (fun u=>f (u,y)) (dx (x,y)) x)
    (h₂ : ∀ x y, HasDerivAt (fun u=>f (x,u)) (dy (x,y)) y) :
    (∫ q,(a*q.1+b*q.2)*f q ∂gaussPair) = ∫ q,a*dx q+b*dy q ∂gaussPair := by
  have h₁' := gaussian_pair_stein_fst f dx hf hx hK hKx h₁
  have h₂' := gaussian_pair_stein_snd f dy hf hy hK hKy h₂
  have I₁ := (pair_mul_fst_integrable f hf hK).const_mul a
  have I₂ := (pair_mul_snd_integrable f hf hK).const_mul b
  calc
    _ = ∫ q,a*(q.1*f q)+b*(q.2*f q) ∂gaussPair := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun _=>by ring)
    _ = _ := by
      rw [integral_add I₁ I₂,integral_const_mul,integral_const_mul,h₁',h₂',
        integral_add ((pair_bounded_integrable dx hx hKx).const_mul a)
          ((pair_bounded_integrable dy hy hKy).const_mul b),integral_const_mul,integral_const_mul]

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 650000

abbrev BoundedFn {α : Type*} (f : α→ℝ) := ∃ K : ℝ, ∀ x, |f x|≤K

theorem BoundedFn.const {α : Type*} (s : ℝ) : BoundedFn (fun _ : α=>s) :=
  ⟨|s|,fun _=>le_rfl⟩

theorem BoundedFn.comp {α β : Type*} {f : β→ℝ} (hf : BoundedFn f) (g : α→β) :
    BoundedFn (fun x=>f (g x)) := by
  obtain ⟨K,hK⟩ := hf; exact ⟨K,fun x=>hK _⟩

theorem BoundedFn.add {α : Type*} {f g : α→ℝ} (hf : BoundedFn f) (hg : BoundedFn g) :
    BoundedFn (fun x=>f x+g x) := by
  obtain ⟨K,hK⟩ := hf; obtain ⟨L,hL⟩ := hg
  exact ⟨K+L,fun x=>(abs_add_le _ _).trans (add_le_add (hK x) (hL x))⟩

theorem BoundedFn.mul {α : Type*} {f g : α→ℝ} (hf : BoundedFn f) (hg : BoundedFn g) :
    BoundedFn (fun x=>f x*g x) := by
  obtain ⟨K,hK⟩ := hf; obtain ⟨L,hL⟩ := hg
  exact ⟨K*L,fun x=>by rw [abs_mul]; exact mul_le_mul (hK x) (hL x) (abs_nonneg _) ((abs_nonneg _).trans (hK x))⟩

theorem BoundedFn.integrablePair {f : ℝ×ℝ→ℝ} (hf : BoundedFn f) (hm : Measurable f) :
    Integrable f gaussPair := by obtain ⟨_,hK⟩ := hf; exact pair_bounded_integrable _ hm hK

theorem pair_stein_lin_bdd (f dx dy : ℝ×ℝ→ℝ) (a b : ℝ)
    (mf : Measurable f) (mx : Measurable dx) (my : Measurable dy)
    (bf : BoundedFn f) (bx : BoundedFn dx) (by' : BoundedFn dy)
    (h₁ : ∀ x y, HasDerivAt (fun u=>f (u,y)) (dx (x,y)) x)
    (h₂ : ∀ x y, HasDerivAt (fun u=>f (x,u)) (dy (x,y)) y) :
    (∫ q,(a*q.1+b*q.2)*f q ∂gaussPair) = ∫ q,a*dx q+b*dy q ∂gaussPair := by
  obtain ⟨_,hf⟩ := bf; obtain ⟨_,hx⟩ := bx; obtain ⟨_,hy⟩ := by'
  exact gaussian_pair_stein_lin f dx dy a b mf mx my hf hx hy h₁ h₂

theorem abs_pair_linear_integrable (a b : ℝ) {f : (ℝ×ℝ)→ℝ} (hf : BoundedFn f) (hm : Measurable f) :
    Integrable (fun q=>(a*q.1+b*q.2)*f q) gaussPair := by
  obtain ⟨_,hK⟩ := hf
  convert ((pair_mul_fst_integrable _ hm hK).const_mul a).add
    ((pair_mul_snd_integrable _ hm hK).const_mul b) using 1
  funext q; simp only [Pi.add_apply]; ring

/-- Correlated pair integration by parts, directly on two independent standard Gaussians. -/
theorem correlated_pair_stein (U U' V V' : ℝ→ℝ)
    (hU : ∀ x, HasDerivAt U (U' x) x) (hV : ∀ x, HasDerivAt V (V' x) x)
    (mU' : Measurable U') (mV' : Measurable V')
    (bU : BoundedFn U) (bU' : BoundedFn U') (bV : BoundedFn V) (bV' : BoundedFn V')
    (a b c : ℝ) :
    ((∫ q,q.1*U (a*q.1)*V (a*(b*q.1+c*q.2)) ∂gaussPair) =
      ∫ q,a*(U' (a*q.1)*V (a*(b*q.1+c*q.2))+b*U (a*q.1)*V' (a*(b*q.1+c*q.2))) ∂gaussPair) ∧
    ((∫ q,(b*q.1+c*q.2)*U (a*q.1)*V (a*(b*q.1+c*q.2)) ∂gaussPair) =
      ∫ q,a*(b*U' (a*q.1)*V (a*(b*q.1+c*q.2))+(b^2+c^2)*U (a*q.1)*V' (a*(b*q.1+c*q.2))) ∂gaussPair) := by
  let X (q : ℝ×ℝ) := a*q.1
  let Y (q : ℝ×ℝ) := a*(b*q.1+c*q.2)
  have mx : Measurable X := by unfold X; fun_prop
  have my : Measurable Y := by unfold Y; fun_prop
  have mu : Measurable U := (continuous_iff_continuousAt.mpr (fun x=>(hU x).continuousAt)).measurable
  have mv : Measurable V := (continuous_iff_continuousAt.mpr (fun x=>(hV x).continuousAt)).measurable
  let F (q : ℝ×ℝ) := U (X q)*V (Y q)
  let F₁ (q : ℝ×ℝ) := a*U' (X q)*V (Y q)+a*b*U (X q)*V' (Y q)
  let F₂ (q : ℝ×ℝ) := a*c*U (X q)*V' (Y q)
  have mf : Measurable F := (mu.comp mx).mul (mv.comp my)
  have m₁ : Measurable F₁ := ((measurable_const.mul (mU'.comp mx)).mul (mv.comp my)).add
    ((measurable_const.mul (mu.comp mx)).mul (mV'.comp my))
  have m₂ : Measurable F₂ := (measurable_const.mul (mu.comp mx)).mul (mV'.comp my)
  have bf : BoundedFn F := (bU.comp X).mul (bV.comp Y)
  have b₁ : BoundedFn F₁ := (((BoundedFn.const a).mul (bU'.comp X)).mul (bV.comp Y)).add
    (((BoundedFn.const (a*b)).mul (bU.comp X)).mul (bV'.comp Y))
  have b₂ : BoundedFn F₂ := ((BoundedFn.const (a*c)).mul (bU.comp X)).mul (bV'.comp Y)
  have d₁ (x y : ℝ) : HasDerivAt (fun u=>F (u,y)) (F₁ (x,y)) x := by
    have hx : HasDerivAt (fun u=>a*u) a x := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul a
    have hy : HasDerivAt (fun u=>a*(b*u+c*y)) (a*b) x := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id x).const_mul b).add_const (c*y)).const_mul a
    convert ((hU _).comp x hx).mul ((hV _).comp x hy) using 1
    dsimp [F₁,X,Y]; ring
  have d₂ (x y : ℝ) : HasDerivAt (fun u=>F (x,u)) (F₂ (x,y)) y := by
    have hy : HasDerivAt (fun u=>a*(b*x+c*u)) (a*c) y := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id y).const_mul c).const_add (b*x)).const_mul a
    convert (hasDerivAt_const y (U (a*x))).mul ((hV _).comp y hy) using 1
    dsimp [F₂,X,Y]; ring
  constructor
  · have h := pair_stein_lin_bdd F F₁ F₂ 1 0 mf m₁ m₂ bf b₁ b₂ d₁ d₂
    convert h using 1 <;> apply integral_congr_ae <;> exact Eventually.of_forall (fun _=>by dsimp [F,F₁,F₂,X,Y]; ring)
  · have h := pair_stein_lin_bdd F F₁ F₂ b c mf m₁ m₂ bf b₁ b₂ d₁ d₂
    convert h using 1 <;> apply integral_congr_ae <;> exact Eventually.of_forall (fun _=>by dsimp [F,F₁,F₂,X,Y]; ring)

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 900000

def pairArg (a r c : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (a*z.1,a*(r*z.1+c*z.2))

theorem pairArg_meas (a r c : ℝ) : Measurable (pairArg a r c) := by unfold pairArg; fun_prop

theorem ph_curve_fubini_cancellation (f g : PositiveC2) {α t r c : ℝ}
    (hα : 0<α) (hα' : α≤1) (ht : 0<t) (hrc : r^2+c^2=1) :
    let z := pairArg (sqrt t) r c
    let U (q : ℝ×ℝ) := ph f α (1-t) (z q).1
    let U₁ (q : ℝ×ℝ) := ph₁ f α (1-t) (z q).1
    let U₂ (q : ℝ×ℝ) := ph₂ f α (1-t) (z q).1
    let V (q : ℝ×ℝ) := ph g α (1-t) (z q).2
    let V₁ (q : ℝ×ℝ) := ph₁ g α (1-t) (z q).2
    let V₂ (q : ℝ×ℝ) := ph₂ g α (1-t) (z q).2
    (∫ q, ((q.1/(2*sqrt t))*U₁ q)*V q ∂gaussPair) =
      (∫ q,U₂ q*V q/2+r*U₁ q*V₁ q/2 ∂gaussPair) ∧
    (∫ q, U q*(((r*q.1+c*q.2)/(2*sqrt t))*V₁ q) ∂gaussPair) =
      (∫ q,U q*V₂ q/2+r*U₁ q*V₁ q/2 ∂gaussPair) := by
  dsimp only [pairArg]
  have hs : sqrt t≠0 := (sqrt_pos.mpr ht).ne'
  have pm (h : PositiveC2) : Measurable (ph h α (1-t)) :=
    (ph_meas h α).comp (by fun_prop : Measurable (fun x : ℝ=> (1-t,x)))
  have pm₁ (h : PositiveC2) : Measurable (ph₁ h α (1-t)) :=
    (ph₁_meas h α).comp (by fun_prop : Measurable (fun x : ℝ=> (1-t,x)))
  have pm₂ (h : PositiveC2) : Measurable (ph₂ h α (1-t)) :=
    (ph₂_meas h α).comp (by fun_prop : Measurable (fun x : ℝ=> (1-t,x)))
  have B (h : PositiveC2) : BoundedFn (ph h α (1-t)) := ⟨_,ph_bounded h hα.le _⟩
  have B₁ (h : PositiveC2) : BoundedFn (ph₁ h α (1-t)) := ⟨_,ph₁_bounded h hα.le hα' _⟩
  have B₂ (h : PositiveC2) : BoundedFn (ph₂ h α (1-t)) := ⟨_,ph₂_bounded h hα.le hα' _⟩
  have h₁ := (correlated_pair_stein (ph₁ f α (1-t)) (ph₂ f α (1-t))
    (ph g α (1-t)) (ph₁ g α (1-t))
    (ph₁_x f α (1-t)) (ph_x g α (1-t)) (pm₂ f) (pm₁ g)
    (B₁ f) (B₂ f) (B g) (B₁ g) (sqrt t) r c).1
  have h₂ := (correlated_pair_stein (ph f α (1-t)) (ph₁ f α (1-t))
    (ph₁ g α (1-t)) (ph₂ g α (1-t))
    (ph_x f α (1-t)) (ph₁_x g α (1-t)) (pm₁ f) (pm₂ g)
    (B f) (B₁ f) (B₁ g) (B₂ g) (sqrt t) r c).2
  have h₁' := congrArg (fun u : ℝ=>u/(2*sqrt t)) h₁
  have h₂' := congrArg (fun u : ℝ=>u/(2*sqrt t)) h₂
  simp only [←integral_div] at h₁' h₂'
  constructor
  · convert h₁' using 1 <;> apply integral_congr_ae <;>
      exact Eventually.of_forall (fun q=>by field_simp [hs] <;> ring)
  · convert h₂' using 1
    · apply integral_congr_ae
      exact Eventually.of_forall (fun q=>by dsimp only; simp only [div_eq_mul_inv]; ring)
    · apply integral_congr_ae
      exact Eventually.of_forall (fun q=>by dsimp only; rw [hrc]; field_simp [hs]; ring)

theorem pair_pointwise_nonpos {u v a b r : ℝ} (hu : 0<u) (hv : 0<v) (hr : 0≤r) :
    r*a*b-r*a^2*v/(2*u)-r*b^2*u/(2*v)≤0 := by
  apply (le_of_mul_le_mul_right _ (mul_pos (by norm_num : 0<(2:ℝ)) (mul_pos hu hv)))
  have hz := mul_nonneg hr (sq_nonneg (a*v-b*u))
  calc
    _ = -(r*(a*v-b*u)^2) := by field_simp [hu.ne',hv.ne']; ring
    _ ≤ _ := by linarith

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 600000

theorem heat_continuous {f : ℝ→ℝ} (hf : Continuous f) {K : ℝ} (hb : ∀ x, |f x|≤K) :
    Continuous (fun p : ℝ×ℝ=>heat1D f p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr (fun p=>?_ )
  unfold ContinuousAt heat1D affineHeat
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>K)
  · exact Eventually.of_forall (fun q : ℝ×ℝ=>(hf.measurable.comp (by fun_prop :
      Measurable (fun z : ℝ=>q.2+sqrt q.1*z))).aestronglyMeasurable)
  · exact Eventually.of_forall (fun q=>Eventually.of_forall (fun z=>by rw [Real.norm_eq_abs]; exact hb _))
  · exact integrable_const K
  · refine Eventually.of_forall (fun z=>?_ )
    exact (hf.comp (by fun_prop : Continuous (fun q : ℝ×ℝ=>q.2+sqrt q.1*z))).continuousAt

theorem ph_continuous (f : PositiveC2) (α : ℝ) :
    Continuous (fun p : ℝ×ℝ=>ph f α p.1 p.2) := by
  apply Continuous.rpow_const (heat_continuous (boundedC2_val_cont f.toBoundedC2) f.v_bound)
  exact fun p=>Or.inl (heat_strict f p.1 p.2).ne'

theorem ph_at_zero (f : PositiveC2) (α x : ℝ) : ph f α 0 x=f.val x^α := by
  simp [ph,heat1D,affineHeat]

def pairHeatProduct (f g : PositiveC2) (α r c t : ℝ) (q : ℝ×ℝ) : ℝ :=
  ph f α (1-t) ((pairArg (sqrt t) r c q).1) *
  ph g α (1-t) ((pairArg (sqrt t) r c q).2)

def pairHeatExpectation (f g : PositiveC2) (α r c t : ℝ) : ℝ :=
  ∫ q,pairHeatProduct f g α r c t q ∂gaussPair

theorem pairHeatProduct_meas (f g : PositiveC2) (α r c t : ℝ) :
    Measurable (pairHeatProduct f g α r c t) := by
  unfold pairHeatProduct
  exact ((ph_meas f α).comp (measurable_const.prodMk (measurable_fst.comp (pairArg_meas (sqrt t) r c)))).mul
    ((ph_meas g α).comp (measurable_const.prodMk (measurable_snd.comp (pairArg_meas (sqrt t) r c))))

theorem pairHeatProduct_bound (f g : PositiveC2) {α : ℝ} (hα : 0≤α) (r c t : ℝ) (q : ℝ×ℝ) :
    |pairHeatProduct f g α r c t q|≤f.A^α*g.A^α := by
  rw [pairHeatProduct,abs_mul]
  exact mul_le_mul (ph_bounded f hα _ _) (ph_bounded g hα _ _) (abs_nonneg _)
    (rpow_nonneg f.hA _)

theorem pairHeatProduct_cont_t (f g : PositiveC2) (α r c : ℝ) (q : ℝ×ℝ) :
    Continuous (fun t=>pairHeatProduct f g α r c t q) := by
  unfold pairHeatProduct pairArg
  exact ((ph_continuous f α).comp (by fun_prop : Continuous (fun t : ℝ=>(1-t,sqrt t*q.1)))).mul
    ((ph_continuous g α).comp (by fun_prop : Continuous (fun t : ℝ=>(1-t,sqrt t*(r*q.1+c*q.2)))))

theorem pairHeatExpectation_cont (f g : PositiveC2) {α : ℝ} (hα : 0≤α) (r c : ℝ) :
    Continuous (pairHeatExpectation f g α r c) := by
  refine continuous_iff_continuousAt.mpr (fun p=>?_ )
  unfold ContinuousAt pairHeatExpectation
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>f.A^α*g.A^α)
  · exact Eventually.of_forall (fun q=>(pairHeatProduct_meas f g α r c q).aestronglyMeasurable)
  · exact Eventually.of_forall (fun q=>Eventually.of_forall (fun z=>by
      rw [Real.norm_eq_abs]; exact pairHeatProduct_bound f g hα r c q z))
  · exact integrable_const _
  · exact Eventually.of_forall (fun z=>(pairHeatProduct_cont_t f g α r c z).continuousAt)

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 1100000

def phDerivative (f : PositiveC2) (α ξ t : ℝ) : ℝ :=
  ph₁ f α (1-t) (sqrt t*ξ)*(ξ/(2*sqrt t)) -
    ph₂ f α (1-t) (sqrt t*ξ)/2 -
    ((1-α)/α)*(ph₁ f α (1-t) (sqrt t*ξ))^2/(2*ph f α (1-t) (sqrt t*ξ))

def phD1Bound (f : PositiveC2) (α : ℝ) : ℝ := α*f.lower^(α-1)*f.B

def phD2Bound (f : PositiveC2) (α : ℝ) : ℝ :=
  α*f.lower^(α-1)*f.C+α*(1-α)*f.lower^(α-2)*f.B^2

def phCorrBound (f : PositiveC2) (α : ℝ) : ℝ :=
  ((1-α)/α)*(phD1Bound f α)^2/(2*f.lower^α)

theorem phD1Bound_nonneg (f : PositiveC2) {α : ℝ} (hα : 0≤α) : 0≤phD1Bound f α :=
  mul_nonneg (mul_nonneg hα (rpow_nonneg f.lower_pos.le _)) f.hB

theorem phDerivative_bound (f : PositiveC2) {α t t₀ : ℝ}
    (hα : 0<α) (hα' : α≤1) (ht₀ : 0<t₀) (htt : t₀≤t) (ξ : ℝ) :
    |phDerivative f α ξ t| ≤
      phD1Bound f α/(2*sqrt t₀)*|ξ|+phD2Bound f α/2+phCorrBound f α := by
  let x := sqrt t*ξ
  let s := 1-t
  have h₁ : 0≤phD1Bound f α := phD1Bound_nonneg f hα.le
  have hs : 0<sqrt t := sqrt_pos.mpr (ht₀.trans_le htt)
  have hR : 0≤(1-α)/α := div_nonneg (sub_nonneg.mpr hα') hα.le
  have hp : 0<ph f α s x := ph_pos f α s x
  have hx : |ξ|/(2*sqrt t)≤|ξ|/(2*sqrt t₀) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt htt) (by norm_num))
  have ha : |ph₁ f α s x*(ξ/(2*sqrt t))| ≤ phD1Bound f α/(2*sqrt t₀)*|ξ| := by
    rw [abs_mul,abs_div,abs_of_pos (mul_pos (by norm_num) hs)]
    calc
      _ ≤ phD1Bound f α*(|ξ|/(2*sqrt t₀)) :=
        mul_le_mul (ph₁_bounded f hα.le hα' s x) hx (by positivity) h₁
      _ = _ := by ring
  have hb : |ph₂ f α s x/2|≤phD2Bound f α/2 := by
    rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
    exact div_le_div_of_nonneg_right (ph₂_bounded f hα.le hα' s x) (by norm_num)
  have hc : |((1-α)/α)*(ph₁ f α s x)^2/(2*ph f α s x)|≤phCorrBound f α := by
    have hP : 0<2*ph f α s x := mul_pos (by norm_num) hp
    have hD : 0<2*f.lower^α := mul_pos (by norm_num) (rpow_pos_of_pos f.lower_pos α)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hR (sq_nonneg _)) hP.le)]
    unfold phCorrBound
    have hSq : (ph₁ f α s x)^2 ≤ (phD1Bound f α)^2 := by
      rw [←sq_abs (ph₁ f α s x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ph₁_bounded f hα.le hα' s x) 2
    calc
      _ ≤ ((1-α)/α)*(phD1Bound f α)^2/(2*ph f α s x) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hR) hP.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hR (sq_nonneg _)) hD
        (mul_le_mul_of_nonneg_left (ph_lower f hα.le s x) (by norm_num))
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) hc)

def pairHeatDerivative (f g : PositiveC2) (α r c t : ℝ) (q : ℝ×ℝ) : ℝ :=
  phDerivative f α q.1 t * ph g α (1-t) (sqrt t*(r*q.1+c*q.2)) +
    ph f α (1-t) (sqrt t*q.1) * phDerivative g α (r*q.1+c*q.2) t

theorem phDerivative_meas (f : PositiveC2) (α t : ℝ) :
    Measurable (fun ξ=>phDerivative f α ξ t) := by
  unfold phDerivative
  have M : Measurable (fun ξ : ℝ=>(1-t,sqrt t*ξ)) := by fun_prop
  exact ((((ph₁_meas f α).comp M).mul (measurable_id.div_const _)).sub
    (((ph₂_meas f α).comp M).div_const _)).sub
    ((measurable_const.mul (((ph₁_meas f α).comp M).pow_const 2)).div
      (measurable_const.mul ((ph_meas f α).comp M)))

theorem pairHeatDerivative_meas (f g : PositiveC2) (α r c t : ℝ) :
    Measurable (pairHeatDerivative f g α r c t) := by
  unfold pairHeatDerivative
  have mx : Measurable (fun q : ℝ×ℝ=>(1-t,sqrt t*q.1)) := by fun_prop
  have my : Measurable (fun q : ℝ×ℝ=>(1-t,sqrt t*(r*q.1+c*q.2))) := by fun_prop
  have mL : Measurable (fun q : ℝ×ℝ=>r*q.1+c*q.2) := by fun_prop
  exact (((phDerivative_meas f α t).comp measurable_fst).mul ((ph_meas g α).comp my)).add
    (((ph_meas f α).comp mx).mul ((phDerivative_meas g α t).comp mL))

theorem pairHeatProduct_hasDeriv (f g : PositiveC2) {α : ℝ} (hα : 0<α)
    (r c : ℝ) (q : ℝ×ℝ) {t : ℝ} (ht : 0<t) (ht' : t<1) :
    HasDerivAt (fun u=>pairHeatProduct f g α r c u q) (pairHeatDerivative f g α r c t q) t :=
  (ph_curved f hα q.1 ht ht').mul (ph_curved g hα (r*q.1+c*q.2) ht ht')

theorem pairHeatExpectation_hasDeriv (f g : PositiveC2) {α : ℝ} (hα : 0<α) (hα' : α≤1)
    (r c : ℝ) {t : ℝ} (ht : 0<t) (ht' : t<1) :
    HasDerivAt (pairHeatExpectation f g α r c)
      (∫ q,pairHeatDerivative f g α r c t q ∂gaussPair) t := by
  let ε := min (t/2) ((1-t)/2)
  have hε : 0<ε := lt_min (by positivity) (by linarith)
  have hball (u : ℝ) (hu : u∈Metric.ball t ε) : t/2<u ∧ u<1 := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    have h₁ : ε≤t/2 := min_le_left _ _
    have h₂ : ε≤(1-t)/2 := min_le_right _ _
    constructor <;> linarith [hu.1,hu.2]
  let Kf := phD1Bound f α/(2*sqrt (t/2))
  let Kg := phD1Bound g α/(2*sqrt (t/2))
  let Cf := phD2Bound f α/2+phCorrBound f α
  let Cg := phD2Bound g α/2+phCorrBound g α
  let M (q : ℝ×ℝ) := (Kf*|q.1|+Cf)*g.A^α + f.A^α*(Kg*(|r| *|q.1|+|c| *|q.2|)+Cg)
  have iX : Integrable (fun q : ℝ×ℝ=>|q.1|) gaussPair := by
    simpa only [mul_one] using (Integrable.mul_prod gauss_abs_integrable (integrable_const (1:ℝ)))
  have iY : Integrable (fun q : ℝ×ℝ=>|q.2|) gaussPair := by
    simpa only [one_mul] using (Integrable.mul_prod (integrable_const (1:ℝ)) gauss_abs_integrable)
  have hM : Integrable M gaussPair :=
    (((iX.const_mul Kf).add (integrable_const Cf)).mul_const (g.A^α)).add
      ((((iX.const_mul |r|).add (iY.const_mul |c|)).const_mul Kg).add (integrable_const Cg) |>.const_mul (f.A^α))
  have hBound (u : ℝ) (hu : u∈Metric.ball t ε) (q : ℝ×ℝ) :
      ‖pairHeatDerivative f g α r c u q‖≤M q := by
    have hq := (hball u hu).1.le
    have h₁ := phDerivative_bound f hα hα' (by positivity : 0<t/2) hq q.1
    have h₂ := phDerivative_bound g hα hα' (by positivity : 0<t/2) hq (r*q.1+c*q.2)
    have hL : |r*q.1+c*q.2|≤ |r| *|q.1|+|c| *|q.2| := by
      simpa only [abs_mul] using abs_add_le (r*q.1) (c*q.2)
    have hKg : 0≤Kg := div_nonneg (phD1Bound_nonneg _ hα.le) (by positivity)
    have hf₁ : |phDerivative f α q.1 u|≤Kf*|q.1|+Cf := by simpa only [Kf,Cf,add_assoc] using h₁
    have hg₁ : |phDerivative g α (r*q.1+c*q.2) u|≤Kg*(|r| *|q.1|+|c| *|q.2|)+Cg := by
      dsimp only [Kg,Cg]
      linarith only [h₂,mul_le_mul_of_nonneg_left hL hKg]
    rw [Real.norm_eq_abs,pairHeatDerivative]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hf₁ (ph_bounded g hα.le _ _) (abs_nonneg _) (le_trans (abs_nonneg _) hf₁)
    · rw [abs_mul]
      exact mul_le_mul (ph_bounded f hα.le _ _) hg₁ (abs_nonneg _) (rpow_nonneg f.hA _)
  have hInt := pair_bounded_integrable _ (pairHeatProduct_meas f g α r c t) (pairHeatProduct_bound f g hα.le r c t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    (Eventually.of_forall (fun u=>(pairHeatProduct_meas f g α r c u).aestronglyMeasurable)) hInt
    (pairHeatDerivative_meas f g α r c t).aestronglyMeasurable
    (Eventually.of_forall (fun q u hu=>hBound u hu q)) hM
    (Eventually.of_forall (fun q u hu=>pairHeatProduct_hasDeriv f g hα r c q
      (by linarith [(hball u hu).1]) (hball u hu).2))).2

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 1400000

theorem BoundedFn.const_mul {α : Type*} {f : α→ℝ} (hf : BoundedFn f) (a : ℝ) :
    BoundedFn (fun x=>a*f x) := (BoundedFn.const a).mul hf

theorem BoundedFn.div {α : Type*} {f g : α→ℝ} (hf : BoundedFn f) {l : ℝ}
    (hl : 0<l) (hg : ∀ q, l≤g q) : BoundedFn (fun q=>f q/g q) := by
  obtain ⟨K,hK⟩ := hf
  refine ⟨K/l,fun q=>?_⟩
  rw [abs_div,abs_of_pos (hl.trans_le (hg q))]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hl (hg q)).trans
    (div_le_div_of_nonneg_right (hK q) hl.le)

theorem ph_actual_pair_drift_nonpos (f g : PositiveC2) {r c t : ℝ}
    (hr : 0≤r) (hrc : r^2+c^2=1) (ht : 0<t) :
    (∫ q,pairHeatDerivative f g (1/(1+r)) r c t q ∂gaussPair) ≤ 0 := by
  let α : ℝ := 1/(1+r)
  have hα : 0<α := one_div_pos.mpr (by linarith)
  have hα' : α≤1 := (div_le_iff₀ (by linarith : 0<1+r)).mpr (by linarith)
  have hcoef : (1-α)/α=r := by
    unfold α
    field_simp [show 1+r≠0 by linarith]
  let X (q : ℝ×ℝ) := sqrt t*q.1
  let Y (q : ℝ×ℝ) := sqrt t*(r*q.1+c*q.2)
  have mx : Measurable (fun q=>(1-t,X q)) := by unfold X; fun_prop
  have my : Measurable (fun q=>(1-t,Y q)) := by unfold Y; fun_prop
  let U (q : ℝ×ℝ) := ph f α (1-t) (X q)
  let U₁ (q : ℝ×ℝ) := ph₁ f α (1-t) (X q)
  let U₂ (q : ℝ×ℝ) := ph₂ f α (1-t) (X q)
  let V (q : ℝ×ℝ) := ph g α (1-t) (Y q)
  let V₁ (q : ℝ×ℝ) := ph₁ g α (1-t) (Y q)
  let V₂ (q : ℝ×ℝ) := ph₂ g α (1-t) (Y q)
  have mU : Measurable U := (ph_meas f α).comp mx
  have mU₁ : Measurable U₁ := (ph₁_meas f α).comp mx
  have mU₂ : Measurable U₂ := (ph₂_meas f α).comp mx
  have mV : Measurable V := (ph_meas g α).comp my
  have mV₁ : Measurable V₁ := (ph₁_meas g α).comp my
  have mV₂ : Measurable V₂ := (ph₂_meas g α).comp my
  have hU : BoundedFn U := ⟨_,fun _=>ph_bounded f hα.le _ _⟩
  have hU₁ : BoundedFn U₁ := ⟨_,fun _=>ph₁_bounded f hα.le hα' _ _⟩
  have hU₂ : BoundedFn U₂ := ⟨_,fun _=>ph₂_bounded f hα.le hα' _ _⟩
  have hV : BoundedFn V := ⟨_,fun _=>ph_bounded g hα.le _ _⟩
  have hV₁ : BoundedFn V₁ := ⟨_,fun _=>ph₁_bounded g hα.le hα' _ _⟩
  have hV₂ : BoundedFn V₂ := ⟨_,fun _=>ph₂_bounded g hα.le hα' _ _⟩
  let L (q : ℝ×ℝ) := ((q.1/(2*sqrt t))*U₁ q)*V q
  let R (q : ℝ×ℝ) := U q*(((r*q.1+c*q.2)/(2*sqrt t))*V₁ q)
  let S (q : ℝ×ℝ) := U₂ q*V q/2
  let T (q : ℝ×ℝ) := U q*V₂ q/2
  let C (q : ℝ×ℝ) := r*U₁ q*V₁ q/2
  let A (q : ℝ×ℝ) := r*(U₁ q)^2*V q/(2*U q)
  let B (q : ℝ×ℝ) := r*(V₁ q)^2*U q/(2*V q)
  have iL : Integrable L gaussPair := by
    convert (abs_pair_linear_integrable (1/(2*sqrt t)) 0 (hU₁.mul hV) (mU₁.mul mV)) using 1
    funext q; dsimp [L]; ring
  have iR : Integrable R gaussPair := by
    convert (abs_pair_linear_integrable (r/(2*sqrt t)) (c/(2*sqrt t)) (hU.mul hV₁) (mU.mul mV₁)) using 1
    funext q; dsimp [R]; ring
  have iS : Integrable S gaussPair := ((hU₂.mul hV).integrablePair (mU₂.mul mV)).div_const 2
  have iT : Integrable T gaussPair := ((hU.mul hV₂).integrablePair (mU.mul mV₂)).div_const 2
  have iC : Integrable C gaussPair := (((hU₁.const_mul r).mul hV₁).integrablePair
    ((measurable_const.mul mU₁).mul mV₁)).div_const 2
  have iA : Integrable A gaussPair := by
    have hd : ∀ q, 2*f.lower^α≤2*U q := fun q=>mul_le_mul_of_nonneg_left (ph_lower f hα.le _ _) (by norm_num)
    have hA := ((((hU₁.mul hU₁).const_mul r).mul hV).div
      (mul_pos (by norm_num : 0<(2:ℝ)) (rpow_pos_of_pos f.lower_pos α)) hd)
    apply BoundedFn.integrablePair ?_
      ((((measurable_const.mul (mU₁.pow_const 2)).mul mV)).div (measurable_const.mul mU))
    simpa only [A,pow_two] using hA
  have iB : Integrable B gaussPair := by
    have hd : ∀ q, 2*g.lower^α≤2*V q := fun q=>mul_le_mul_of_nonneg_left (ph_lower g hα.le _ _) (by norm_num)
    have hB := ((((hV₁.mul hV₁).const_mul r).mul hU).div
      (mul_pos (by norm_num : 0<(2:ℝ)) (rpow_pos_of_pos g.lower_pos α)) hd)
    apply BoundedFn.integrablePair ?_
      ((((measurable_const.mul (mV₁.pow_const 2)).mul mU)).div (measurable_const.mul mV))
    simpa only [B,pow_two] using hB
  obtain ⟨hL,hR⟩ := ph_curve_fubini_cancellation f g hα hα' ht hrc
  change (∫ q,L q ∂gaussPair)=(∫ q,S q+C q ∂gaussPair) at hL
  change (∫ q,R q ∂gaussPair)=(∫ q,T q+C q ∂gaussPair) at hR
  have hEq :
      (∫ q,pairHeatDerivative f g α r c t q ∂gaussPair)=
      ∫ q,(L q+R q)-(S q+T q)-(A q+B q) ∂gaussPair := by
    apply integral_congr_ae
    refine Eventually.of_forall (fun q=>?_ )
    unfold pairHeatDerivative phDerivative
    change (U₁ q*(q.1/(2*sqrt t))-U₂ q/2-((1-α)/α)*(U₁ q)^2/(2*U q))*V q +
      U q*(V₁ q*((r*q.1+c*q.2)/(2*sqrt t))-V₂ q/2-((1-α)/α)*(V₁ q)^2/(2*V q)) = _
    rw [hcoef]
    simp only [L,R,S,T,A,B]
    ring
  have hEq' : (∫ q,pairHeatDerivative f g α r c t q ∂gaussPair)=
      ∫ q,(C q+C q)-(A q+B q) ∂gaussPair := by
    have s1 := integral_sub ((iL.add iR).sub (iS.add iT)) (iA.add iB)
    have s2 := integral_sub (iL.add iR) (iS.add iT)
    have s3 := integral_sub (iC.add iC) (iA.add iB)
    simp only [Pi.sub_apply,Pi.add_apply] at s1 s2 s3
    rw [hEq,s1,s2,integral_add iL iR,hL,hR,integral_add iS iT,
      integral_add iS iC,integral_add iT iC,s3,integral_add iC iC]
    ring
  change (∫ q,pairHeatDerivative f g α r c t q ∂gaussPair)≤0
  rw [hEq']
  apply integral_nonpos
  intro q
  have h := pair_pointwise_nonpos (ph_pos f α (1-t) (X q)) (ph_pos g α (1-t) (Y q))
    (a:=U₁ q) (b:=V₁ q) hr
  change r*U₁ q*V₁ q-r*(U₁ q)^2*V q/(2*U q)-r*(V₁ q)^2*U q/(2*V q)≤0 at h
  change C q+C q-(A q+B q)≤0
  have hC : C q+C q=r*U₁ q*V₁ q := by unfold C; ring
  rw [hC]
  dsimp only [A,B]
  linarith only [h]

theorem gaussian_correlated_positive_smooth (f g : PositiveC2) {r c : ℝ}
    (hr : 0≤r) (hrc : r^2+c^2=1) :
    (∫ q, (f.val q.1)^(1/(1+r)) * (g.val (r*q.1+c*q.2))^(1/(1+r)) ∂gaussPair)≤
      (∫ x,f.val x ∂gaussOne)^(1/(1+r)) * (∫ x,g.val x ∂gaussOne)^(1/(1+r)) := by
  let α : ℝ := 1/(1+r)
  have hα : 0<α := one_div_pos.mpr (by linarith)
  have hα' : α≤1 := (div_le_iff₀ (by linarith : 0<1+r)).mpr (by linarith)
  have hm : AntitoneOn (pairHeatExpectation f g α r c) (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (pairHeatExpectation_cont f g hα.le r c).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (pairHeatExpectation_hasDeriv f g hα hα' r c ht.1 ht.2).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact ph_actual_pair_drift_nonpos f g hr hrc ht.1
  have h := hm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) (by norm_num)
  simpa [pairHeatExpectation,pairHeatProduct,pairArg,ph_at_zero,ph,heat1D,affineHeat,α] using h

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal Convolution ContDiff
set_option maxHeartbeats 1000000

def shrinkRadius (j : ℕ) : ℝ := 1/((j:ℝ)+1)

theorem shrinkRadius_pos (j : ℕ) : 0<shrinkRadius j := by unfold shrinkRadius; positivity

theorem shrinkRadius_zero : Tendsto shrinkRadius atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  convert h using 1
  funext j
  change 1/((j:ℝ)+1)=((j:ℝ)+1)⁻¹
  rw [one_div]

def mollifier (j : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨shrinkRadius j/2,shrinkRadius j,half_pos (shrinkRadius_pos j),half_lt_self (shrinkRadius_pos j)⟩

def tailCutoff (j : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨j+1,j+2,by positivity,by linarith⟩

def smoothAverage (f : ℝ→ℝ) (j : ℕ) : ℝ→ℝ :=
  (mollifier j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f

def smoothTruncated (f : ℝ→ℝ) (j : ℕ) : ℝ→ℝ :=
  fun x=>tailCutoff j x*smoothAverage f j x

theorem bounded_nonneg_locallyIntegrable {f : ℝ→ℝ} {K : ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0≤f x) (hK : ∀ x, f x≤K) : LocallyIntegrable f volume :=
  (memLp_top_of_bound (μ:=volume) hf.aestronglyMeasurable K
    (Eventually.of_forall (fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg (h0 x)] using hK x))).locallyIntegrable le_top

theorem smoothAverage_contDiff {f : ℝ→ℝ} (hf : LocallyIntegrable f volume) (j : ℕ) :
    ContDiff ℝ ∞ (smoothAverage f j) :=
  (mollifier j).hasCompactSupport_normed.contDiff_convolution_left _ (mollifier j).contDiff_normed hf

theorem smoothTruncated_contDiff {f : ℝ→ℝ} (hf : LocallyIntegrable f volume) (j : ℕ) :
    ContDiff ℝ ∞ (smoothTruncated f j) := (tailCutoff j).contDiff.mul (smoothAverage_contDiff hf j)

theorem smoothTruncated_hasCompactSupport (f : ℝ→ℝ) (j : ℕ) :
    HasCompactSupport (smoothTruncated f j) := by
  exact (tailCutoff j).hasCompactSupport.mul_right

theorem smoothAverage_bounds {f : ℝ→ℝ} {K : ℝ} (h0 : ∀ x, 0≤f x) (hK : ∀ x, f x≤K)
    (j : ℕ) (x : ℝ) : 0≤smoothAverage f j x ∧ smoothAverage f j x≤K := by
  let φ := (mollifier j).normed volume
  have hφ : ∀ z, 0≤φ z := (mollifier j).nonneg_normed
  have hi : Integrable φ volume := (mollifier j).integrable_normed
  have hu : (∫ y,φ y)=1 := (mollifier j).integral_normed
  change (0≤∫ y,φ y*f (x-y)) ∧ (∫ y,φ y*f (x-y))≤K
  refine ⟨integral_nonneg (fun y=>mul_nonneg (hφ _) (h0 _)),?_⟩
  have h := integral_mono_of_nonneg (μ:=volume)
    (Eventually.of_forall (fun y=>mul_nonneg (hφ y) (h0 (x-y)))) (hi.mul_const K)
    (Eventually.of_forall (fun y=>mul_le_mul_of_nonneg_left (hK (x-y)) (hφ y)))
  simpa only [integral_mul_const,hu,one_mul] using h

theorem smoothTruncated_bounds {f : ℝ→ℝ} {K : ℝ} (h0 : ∀ x, 0≤f x) (hK : ∀ x, f x≤K)
    (j : ℕ) (x : ℝ) : 0≤smoothTruncated f j x ∧ smoothTruncated f j x≤K := by
  obtain ⟨h₀,h₁⟩ := smoothAverage_bounds h0 hK j x
  exact ⟨mul_nonneg ((tailCutoff j).nonneg) h₀,
    (mul_le_of_le_one_left h₀ (tailCutoff j).le_one).trans h₁⟩

theorem eventually_tailCutoff_one (x : ℝ) : ∀ᶠ j : ℕ in atTop, tailCutoff j x=1 := by
  have h : Tendsto (fun j : ℕ=>(j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop |x|] with j hj
  apply (tailCutoff j).one_of_mem_closedBall
  simpa [Metric.mem_closedBall,Real.dist_eq,tailCutoff] using hj

theorem smoothTruncated_tends {f : ℝ→ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂gaussOne, Tendsto (fun j=>smoothTruncated f j x) atTop (𝓝 (f x)) := by
  have h : ∀ᵐ x ∂(volume : Measure ℝ), Tendsto (fun j=>smoothAverage f j x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ:=mollifier) (K:=2) shrinkRadius_zero
      (Eventually.of_forall (fun j=>by change shrinkRadius j≤2*(shrinkRadius j/2); ring_nf; rfl))
      hf
  have hAC : gaussOne ≪ volume := gaussianReal_absolutelyContinuous 0 (by norm_num)
  filter_upwards [hAC.ae_le h] with x hx
  have hE := eventually_tailCutoff_one x
  apply hx.congr'
  filter_upwards [hE] with j hj
  simp [smoothTruncated,hj]

theorem compact_cont_global_bound {f : ℝ→ℝ} (hC : Continuous f) (hS : HasCompactSupport f) :
    ∃ K : ℝ, 0≤K ∧ ∀ x, |f x|≤K := by
  obtain ⟨K,hK⟩ := hS.isCompact.exists_bound_of_continuousOn hC.continuousOn
  refine ⟨max K 0,le_max_right _ _,fun x=>?_⟩
  by_cases hx : x∈tsupport f
  · exact (by simpa only [Real.norm_eq_abs] using hK x hx : |f x|≤K).trans (le_max_left _ _)
  · have hh : f x=0 := by
      by_contra hne
      exact hx (subset_tsupport _ hne)
    simp [hh]

def smoothPositive {f : ℝ→ℝ} {K : ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0≤f x) (hK : ∀ x, f x≤K) (j : ℕ) : PositiveC2 := by
  let v := smoothTruncated f j
  have hK₀ : 0≤K := (h0 0).trans (hK 0)
  have hc := smoothTruncated_contDiff (bounded_nonneg_locallyIntegrable hf h0 hK) j
  have dSmooth {h : ℝ→ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (deriv h) := by
    simpa only [fderiv_deriv] using (contDiff_infty_iff_fderiv.mp hh).2.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ=>(1:ℝ)))
  have hc₁ : ContDiff ℝ ∞ (deriv v) := dSmooth hc
  have hc₂ : ContDiff ℝ ∞ (deriv (deriv v)) := dSmooth hc₁
  have hd1 (x : ℝ) : HasDerivAt v (deriv v x) x := (hc.differentiable (by simp) x).hasDerivAt
  have hd2 (x : ℝ) : HasDerivAt (deriv v) (deriv (deriv v) x) x :=
    (hc₁.differentiable (by simp) x).hasDerivAt
  have eB := compact_cont_global_bound hc₁.continuous (smoothTruncated_hasCompactSupport f j).deriv
  have eC := compact_cont_global_bound hc₂.continuous (smoothTruncated_hasCompactSupport f j).deriv.deriv
  let B := Classical.choose eB
  let C := Classical.choose eC
  have hB := (Classical.choose_spec eB).1
  have hC := (Classical.choose_spec eC).1
  have hb := (Classical.choose_spec eB).2
  have hc' := (Classical.choose_spec eC).2
  exact {
    val := fun x=>v x+shrinkRadius j
    d1 := deriv v
    d2 := deriv (deriv v)
    A := K+shrinkRadius j
    B := B
    C := C
    hA := add_nonneg hK₀ (shrinkRadius_pos j).le
    hB := hB
    hC := hC
    v_bound := fun x=>by
      change |smoothTruncated f j x+shrinkRadius j|≤K+shrinkRadius j
      rw [abs_of_nonneg (add_nonneg (smoothTruncated_bounds h0 hK j x).1 (shrinkRadius_pos j).le)]
      exact add_le_add_right (smoothTruncated_bounds h0 hK j x).2 _
    d1_bound := hb
    d2_bound := hc'
    v_deriv := fun x=>(hd1 x).add_const _
    d1_deriv := hd2
    d2_measurable := hc₂.continuous.measurable
    lower := shrinkRadius j
    lower_pos := shrinkRadius_pos j
    v_lower := fun x=>le_add_of_nonneg_left (smoothTruncated_bounds h0 hK j x).1
  }

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology ENNReal
set_option maxHeartbeats 900000

theorem pair_linear_marginal (r c : ℝ) (hrc : r^2+c^2=1) :
    gaussPair.map (fun q : ℝ×ℝ=>r*q.1+c*q.2)=gaussOne := by
  have hM : Measurable (fun q : ℝ×ℝ=>r*q.1+c*q.2) := by fun_prop
  letI : IsProbabilityMeasure (gaussPair.map (fun q : ℝ×ℝ=>r*q.1+c*q.2)) :=
    isProbabilityMeasure_map hM.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  have hf : Continuous (fun x : ℝ=>Complex.exp (↑t*↑x*Complex.I)) := by fun_prop
  rw [charFun_apply_real,integral_map hM.aemeasurable hf.measurable.aestronglyMeasurable]
  change (∫ q : ℝ×ℝ, Complex.exp (↑t*↑(r*q.1+c*q.2)*Complex.I) ∂gaussPair)=_
  have hEq (q : ℝ×ℝ) :
      Complex.exp (↑t*↑(r*q.1+c*q.2)*Complex.I) =
        Complex.exp (↑(t*r)*↑q.1*Complex.I)*Complex.exp (↑(t*c)*↑q.2*Complex.I) := by
    rw [←Complex.exp_add]
    congr 1
    push_cast; ring
  simp_rw [hEq]
  unfold gaussPair
  rw [integral_prod_mul (fun x : ℝ=>Complex.exp (↑(t*r)*↑x*Complex.I))
    (fun x : ℝ=>Complex.exp (↑(t*c)*↑x*Complex.I))]
  rw [←charFun_apply_real,←charFun_apply_real,gaussOne,
    charFun_gaussianReal,charFun_gaussianReal,charFun_gaussianReal]
  simp only [Complex.ofReal_zero,zero_mul,zero_add,NNReal.coe_one,Complex.ofReal_one,one_mul,
    ←Complex.exp_add]
  congr 1
  calc
    _ = -(↑t:ℂ)^2*((↑r:ℂ)^2+(↑c:ℂ)^2)/2 := by push_cast; ring
    _ = _ := by rw [show (↑r:ℂ)^2+(↑c:ℂ)^2=1 by exact_mod_cast hrc]; ring

theorem scalar_fst_preserving : MeasurePreserving (@Prod.fst ℝ ℝ) gaussPair gaussOne :=
  ⟨measurable_fst,by simp [gaussPair]⟩

theorem scalar_right_preserving (r c : ℝ) (hrc : r^2+c^2=1) :
    MeasurePreserving (fun q : ℝ×ℝ=>r*q.1+c*q.2) gaussPair gaussOne :=
  ⟨by fun_prop,pair_linear_marginal r c hrc⟩

theorem smoothPositive_val_le {f : ℝ→ℝ} {K : ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0≤f x) (hK : ∀ x, f x≤K) (j : ℕ) (x : ℝ) :
    0≤(smoothPositive hf h0 hK j).val x ∧ (smoothPositive hf h0 hK j).val x≤K+1 := by
  change 0≤smoothTruncated f j x+shrinkRadius j ∧ smoothTruncated f j x+shrinkRadius j≤K+1
  have hs : shrinkRadius j≤1 := by
    unfold shrinkRadius
    rw [div_le_iff₀ (by positivity)]
    simp
  exact ⟨add_nonneg (smoothTruncated_bounds h0 hK j x).1 (shrinkRadius_pos j).le,
    add_le_add (smoothTruncated_bounds h0 hK j x).2 hs⟩

theorem smoothPositive_tends {f : ℝ→ℝ} {K : ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0≤f x) (hK : ∀ x, f x≤K) :
    ∀ᵐ x ∂gaussOne, Tendsto (fun j=>(smoothPositive hf h0 hK j).val x) atTop (𝓝 (f x)) := by
  filter_upwards [smoothTruncated_tends (bounded_nonneg_locallyIntegrable hf h0 hK)] with x hx
  change Tendsto (fun j=>smoothTruncated f j x+shrinkRadius j) atTop (𝓝 (f x))
  simpa using hx.add shrinkRadius_zero

theorem gaussian_correlated_scalar_bounded (f g : ℝ→ℝ) (hf : Measurable f) (hg : Measurable g)
    {K L : ℝ} (hf₀ : ∀ x, 0≤f x) (hg₀ : ∀ x, 0≤g x)
    (hfK : ∀ x, f x≤K) (hgL : ∀ x, g x≤L)
    {r c : ℝ} (hr : 0≤r) (hrc : r^2+c^2=1) :
    (∫ q, (f q.1)^(1/(1+r))*(g (r*q.1+c*q.2))^(1/(1+r)) ∂gaussPair)≤
      (∫ x,f x ∂gaussOne)^(1/(1+r))*(∫ x,g x ∂gaussOne)^(1/(1+r)) := by
  let α : ℝ := 1/(1+r)
  have hα : 0<α := one_div_pos.mpr (by linarith)
  have hK : 0≤K := (hf₀ 0).trans (hfK 0)
  have hL : 0≤L := (hg₀ 0).trans (hgL 0)
  let F := smoothPositive hf hf₀ hfK
  let G := smoothPositive hg hg₀ hgL
  have hF := smoothPositive_tends hf hf₀ hfK
  have hG := smoothPositive_tends hg hg₀ hgL
  have hmF (j : ℕ) : Measurable (F j).val := (boundedC2_val_cont (F j).toBoundedC2).measurable
  have hmG (j : ℕ) : Measurable (G j).val := (boundedC2_val_cont (G j).toBoundedC2).measurable
  have hF' : Tendsto (fun j=>∫ x,(F j).val x ∂gaussOne) atTop (𝓝 (∫ x,f x ∂gaussOne)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _=>K+1)
      (Eventually.of_forall (fun j=>(hmF j).aestronglyMeasurable)) ?_ (integrable_const _) hF
    exact Eventually.of_forall (fun j=>Eventually.of_forall (fun x=>by
      simpa only [F,Real.norm_eq_abs,abs_of_nonneg (smoothPositive_val_le hf hf₀ hfK j x).1]
        using (smoothPositive_val_le hf hf₀ hfK j x).2))
  have hG' : Tendsto (fun j=>∫ x,(G j).val x ∂gaussOne) atTop (𝓝 (∫ x,g x ∂gaussOne)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _=>L+1)
      (Eventually.of_forall (fun j=>(hmG j).aestronglyMeasurable)) ?_ (integrable_const _) hG
    exact Eventually.of_forall (fun j=>Eventually.of_forall (fun x=>by
      simpa only [G,Real.norm_eq_abs,abs_of_nonneg (smoothPositive_val_le hg hg₀ hgL j x).1]
        using (smoothPositive_val_le hg hg₀ hgL j x).2))
  let Y (q : ℝ×ℝ) := r*q.1+c*q.2
  have hY : MeasurePreserving Y gaussPair gaussOne := scalar_right_preserving r c hrc
  have hA : ∀ᵐ q : ℝ×ℝ ∂gaussPair, Tendsto (fun j=>(F j).val q.1) atTop (𝓝 (f q.1)) :=
    scalar_fst_preserving.quasiMeasurePreserving.tendsto_ae.eventually hF
  have hB : ∀ᵐ q : ℝ×ℝ ∂gaussPair, Tendsto (fun j=>(G j).val (Y q)) atTop (𝓝 (g (Y q))) :=
    hY.quasiMeasurePreserving.tendsto_ae.eventually hG
  have hPower {u : ℝ} : ContinuousAt (fun x : ℝ=>x^α) u :=
    continuousAt_id.rpow_const (Or.inr hα.le)
  have hJoint : Tendsto (fun j=>∫ q,((F j).val q.1)^α*((G j).val (Y q))^α ∂gaussPair)
      atTop (𝓝 (∫ q,(f q.1)^α*(g (Y q))^α ∂gaussPair)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _=>(K+1)^α*(L+1)^α) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall (fun j=>((((hmF j).comp measurable_fst).pow measurable_const).mul
        (((hmG j).comp hY.measurable).pow measurable_const)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun j=>Eventually.of_forall (fun q=>by
        have h₁ := smoothPositive_val_le hf hf₀ hfK j q.1
        have h₂ := smoothPositive_val_le hg hg₀ hgL j (Y q)
        change ‖((F j).val q.1)^α*((G j).val (Y q))^α‖≤_
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg h₁.1 _) (rpow_nonneg h₂.1 _))]
        exact mul_le_mul (rpow_le_rpow h₁.1 h₁.2 hα.le) (rpow_le_rpow h₂.1 h₂.2 hα.le)
          (rpow_nonneg h₂.1 _) (rpow_nonneg (by linarith) _)))
    · filter_upwards [hA,hB] with q hq₁ hq₂
      exact (hPower.tendsto.comp hq₁).mul (hPower.tendsto.comp hq₂)
  have hRight := (hPower.tendsto.comp hF').mul (hPower.tendsto.comp hG')
  exact le_of_tendsto_of_tendsto hJoint hRight (Eventually.of_forall (fun j=>
    gaussian_correlated_positive_smooth (F j) (G j) hr hrc))

end OneExponent.GaussianSec3
