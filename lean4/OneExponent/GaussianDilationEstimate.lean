import OneExponent.GaussianDilationLaw

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory ProbabilityTheory Real Matrix Filter Set
open scoped Matrix Topology ENNReal
set_option maxHeartbeats 1100000

def eventFn {Ω : Type*} (S : Set Ω) : Ω→ℝ := S.indicator (fun _=>1)

theorem eventFn_meas {Ω : Type*} [MeasurableSpace Ω] {S : Set Ω} (hS : MeasurableSet S) :
    Measurable (eventFn S) := measurable_const.indicator hS

theorem eventFn_bounds {Ω : Type*} (S : Set Ω) (x : Ω) :
    0≤eventFn S x ∧ eventFn S x≤1 := by by_cases h : x∈S <;> simp [eventFn,h]

theorem eventFn_rpow {Ω : Type*} (S : Set Ω) (x : Ω) {p : ℝ} (hp : 0<p) :
    (eventFn S x)^p=eventFn S x := by by_cases h : x∈S <;> simp [eventFn,h,zero_rpow hp.ne']

theorem integral_eventFn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Set Ω} (hS : MeasurableSet S) : (∫ x,eventFn S x ∂μ)=μ.real S := by
  rw [eventFn,integral_indicator hS,integral_const,measureReal_restrict_apply MeasurableSet.univ,
    Set.univ_inter,smul_eq_mul,mul_one]

theorem eventFn_prod_preimage {U V Ω : Type*} (L : Ω→U) (R : Ω→V) (S : Set U) (T : Set V) (x : Ω) :
    eventFn ((fun q=>(L q,R q)) ⁻¹' (S×ˢT)) x=eventFn S (L x)*eventFn T (R x) := by
  by_cases hS : L x∈S <;> by_cases hT : R x∈T <;> simp [eventFn,hS,hT]

theorem integral_postprocessing_joint_bound
    {X Y Ω W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : Measure X} {ν : Measure Y} {κ : Measure Ω} {ω : Measure W}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] [IsProbabilityMeasure ω]
    {p : ℝ} (hp : 0<p) (hp' : p≤1) {L : Ω→X} {R : Ω→Y}
    (hL : MeasurePreserving L κ μ) (hR : MeasurePreserving R κ ν)
    (hP : PairPower p μ ν κ L R)
    (f : X→ℝ) (hfm : Measurable f) (hfb : ∀ x, 0≤f x ∧ f x≤1) (hfp : ∀ x,f x^p=f x)
    (g : Y×W→ℝ) (hgm : Measurable g) (hgb : ∀ x, 0≤g x ∧ g x≤1) :
    (∫ q,f (L q.1)*g (R q.1,q.2) ∂κ.prod ω)≤
      (∫ q,f (L q.1) ∂κ.prod ω)^p*(∫ q,g (R q.1,q.2) ∂κ.prod ω)^p := by
  let G (y : Y) := ∫ w,g (y,w) ∂ω
  have hG : Measurable G := hgm.stronglyMeasurable.integral_prod_right'.measurable
  have bG (y : Y) : 0≤G y ∧ G y≤1 := by
    refine ⟨integral_nonneg (fun w=>(hgb (y,w)).1),?_⟩
    have h := integral_mono_of_nonneg (μ:=ω) (Eventually.of_forall (fun w=>(hgb (y,w)).1))
      (integrable_const (1:ℝ)) (Eventually.of_forall (fun w=>(hgb (y,w)).2))
    simpa [G] using h
  have hf' : ProbBound f := ⟨1,hfb⟩
  have hg' : ProbBound g := ⟨1,hgb⟩
  have hG' : ProbBound G := ⟨1,bG⟩
  have hP' := hP f G hfm hG hf' hG'
  simp_rw [hfp] at hP'
  have hsmall (y : Y) : G y≤(G y)^p := by
    rcases (bG y).1.eq_or_lt with hy|hy
    · rw [←hy,zero_rpow hp.ne']
    · exact (rpow_one (G y)).symm.le.trans (rpow_le_rpow_of_exponent_ge hy (bG y).2 hp')
  let gh (q : Ω×W) := g (R q.1,q.2)
  let fh (q : Ω×W) := f (L q.1)
  have mg : Measurable gh := hgm.comp ((hR.measurable.comp measurable_fst).prodMk measurable_snd)
  have mf : Measurable fh := hfm.comp (hL.measurable.comp measurable_fst)
  have bg : ProbBound gh := hg'.comp _
  have bf : ProbBound fh := hf'.comp _
  have ih : Integrable (fun q=>fh q*gh q) (κ.prod ω) := (bf.mul bg).integrable (mf.mul mg)
  have hs : (∫ q,fh q*gh q ∂κ.prod ω)=∫ z,f (L z)*G (R z) ∂κ := by
    rw [integral_prod _ ih]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z=>by simp only [fh,gh,G,integral_const_mul])
  have hF : (∫ q,fh q ∂κ.prod ω)=∫ x,f x ∂μ := by
    rw [integral_prod _ (bf.integrable mf)]
    simp only [fh,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    exact (integral_map hL.measurable.aemeasurable hfm.aestronglyMeasurable).symm.trans
      (by rw [hL.map_eq])
  have hG'' : (∫ q,gh q ∂κ.prod ω)=∫ x,G x ∂ν := by
    rw [integral_prod _ (bg.integrable mg)]
    change (∫ z,G (R z) ∂κ)=_
    exact (integral_map hR.measurable.aemeasurable hG.aestronglyMeasurable).symm.trans (by rw [hR.map_eq])
  change (∫ q,fh q*gh q ∂κ.prod ω)≤(∫ q,fh q ∂κ.prod ω)^p*(∫ q,gh q ∂κ.prod ω)^p
  rw [hs,hF,hG'']
  refine LE.le.trans (integral_mono ?_ ?_ (fun z=>mul_le_mul_of_nonneg_left (hsmall (R z)) (hfb (L z)).1)) hP'
  · exact ((hf'.comp L).mul (hG'.comp R)).integrable ((hfm.comp hL.measurable).mul (hG.comp hR.measurable))
  · exact ((hf'.comp L).mul ((hG'.comp R).pow hp.le)).integrable
      ((hfm.comp hL.measurable).mul ((hG.comp hR.measurable).pow measurable_const))

theorem measure_real_map_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X→Y} (hf : Measurable f) {S : Set Y} (hS : MeasurableSet S) :
    (μ.map f).real S=μ.real (f ⁻¹' S) := by
  simp only [Measure.real,Measure.map_apply hf hS]

theorem gaussian_matrix_event_hc {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (hA : IsUnit (A*Aᵀ).det) {r : ℝ} (hr : 0<r) (hr' : r≤1)
    (hCross : ∀ a b, |(Aᵀ*ᵥ a) ⬝ᵥ (Bᵀ*ᵥ b)|≤
      r*sqrt (energyR (Aᵀ*ᵥ a))*sqrt (energyR (Bᵀ*ᵥ b)))
    {S : Set (Fin m→ℝ)} {T : Set (Fin k→ℝ)} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (std n).real (directRead A B ⁻¹' (S×ˢT))≤
      ((std n).real ((fun x=>A*ᵥ x) ⁻¹' S)*(std n).real ((fun x=>B*ᵥ x) ⁻¹' T))^(1/(1+r)) := by
  obtain ⟨D,E,hDE₁,hDE₂⟩ := cross_dilation_matrices A B hA hr hCross
  let c := sqrt (1-r^2)
  have hrc : r^2+c^2=1 := by
    dsimp only [c]
    rw [sq_sqrt (by nlinarith only [hr,hr',mul_nonneg hr.le (sub_nonneg.mpr hr')])]
    ring
  let p := 1/(1+r)
  have hp : 0<p := one_div_pos.mpr (by linarith)
  have hp' : p≤1 := (div_le_iff₀ (by linarith : 0<1+r)).mpr (by linarith)
  have hLaw := gaussian_same_law_by_dilation A B D E hrc hDE₁ hDE₂
  let f (u : Fin n→ℝ) := eventFn S (A*ᵥ u)
  let g (q : (Fin n→ℝ)×(Fin k→ℝ)) := eventFn T (D*ᵥ q.1+E*ᵥ q.2)
  have hf : Measurable f := (eventFn_meas hS).comp (meas_matrix_mulVec A)
  have hg : Measurable g := (eventFn_meas hT).comp (((meas_matrix_mulVec D).comp measurable_fst).add
    ((meas_matrix_mulVec E).comp measurable_snd))
  have h := integral_postprocessing_joint_bound (ω:=std k) hp hp'
    (pairPi_left_preserving n) (pairPi_right_preserving n hrc)
    (gaussian_pair_tensorized hr.le hrc n) f hf (fun _=>eventFn_bounds S _)
    (fun _=>eventFn_rpow S _ hp) g hg (fun _=>eventFn_bounds T _)
  rw [←mul_rpow (integral_nonneg (fun _=>(eventFn_bounds S _).1))
    (integral_nonneg (fun _=>(eventFn_bounds T _).1))] at h
  let F := dilatedRead A D E r c
  let F₀ := directRead A B
  let κ := (pairPi n).prod (std k)
  have mF : Measurable F := dilatedRead_meas A D E r c
  have mF₀ : Measurable F₀ := directRead_meas A B
  have hJoint : (∫ q,f (pairLeft n q.1)*g (pairRight n r c q.1,q.2) ∂κ)=
      (std n).real (F₀ ⁻¹' (S×ˢT)) := by
    rw [←measure_real_map_eq _ mF₀ (hS.prod hT),hLaw,←integral_eventFn _ (hS.prod hT),
      integral_map mF.aemeasurable (eventFn_meas (hS.prod hT)).aestronglyMeasurable]
    apply integral_congr_ae
    refine Eventually.of_forall (fun q=>?_ )
    exact (eventFn_prod_preimage (fun q=>A*ᵥ pairLeft n q.1)
      (fun q=>D*ᵥ pairRight n r c q.1+E*ᵥ q.2) S T q).symm
  have hLeft : (∫ q,f (pairLeft n q.1) ∂κ)=(std n).real ((fun x=>A*ᵥ x) ⁻¹' S) := by
    have hS' : MeasurableSet ((fun q : (Fin m→ℝ)×(Fin k→ℝ)=>q.1) ⁻¹' S) := measurable_fst hS
    rw [show ((fun x=>A*ᵥ x) ⁻¹' S)=F₀ ⁻¹' (Prod.fst ⁻¹' S) from rfl,
      ←measure_real_map_eq _ mF₀ hS',hLaw,←integral_eventFn _ hS',
      integral_map mF.aemeasurable (eventFn_meas hS').aestronglyMeasurable]
    rfl
  have hRight : (∫ q,g (pairRight n r c q.1,q.2) ∂κ)=(std n).real ((fun x=>B*ᵥ x) ⁻¹' T) := by
    have hT' : MeasurableSet ((fun q : (Fin m→ℝ)×(Fin k→ℝ)=>q.2) ⁻¹' T) := measurable_snd hT
    rw [show ((fun x=>B*ᵥ x) ⁻¹' T)=F₀ ⁻¹' (Prod.snd ⁻¹' T) from rfl,
      ←measure_real_map_eq _ mF₀ hT',hLaw,←integral_eventFn _ hT',
      integral_map mF.aemeasurable (eventFn_meas hT').aestronglyMeasurable]
    rfl
  rw [hJoint,hLeft,hRight] at h
  exact h

end OneExponent.GaussianSec3
