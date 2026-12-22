import OneExponent.GaussianScalarHC
import OneExponent.GaussianPathLaw

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Filter Set
open scoped ENNReal Topology
set_option maxHeartbeats 1100000

abbrev ProbBound {Ω : Type*} (f : Ω→ℝ) :=
  ∃ K : ℝ, ∀ x, 0≤f x ∧ f x≤K

theorem ProbBound.comp {Ω Ω' : Type*} {f : Ω→ℝ} (hf : ProbBound f) (g : Ω'→Ω) :
    ProbBound (fun x=>f (g x)) := by obtain ⟨K,hK⟩ := hf; exact ⟨K,fun _=>hK _⟩

theorem ProbBound.pow {Ω : Type*} {f : Ω→ℝ} (hf : ProbBound f) {p : ℝ} (hp : 0≤p) :
    ProbBound (fun x=>f x^p) := by
  obtain ⟨K,hK⟩ := hf
  exact ⟨K^p,fun x=>⟨rpow_nonneg (hK x).1 _,rpow_le_rpow (hK x).1 (hK x).2 hp⟩⟩

theorem ProbBound.mul {Ω : Type*} {f g : Ω→ℝ} (hf : ProbBound f) (hg : ProbBound g) :
    ProbBound (fun x=>f x*g x) := by
  obtain ⟨K,hK⟩ := hf; obtain ⟨L,hL⟩ := hg
  exact ⟨K*L,fun x=>⟨mul_nonneg (hK x).1 (hL x).1,
    mul_le_mul (hK x).2 (hL x).2 (hL x).1 ((hK x).1.trans (hK x).2)⟩⟩

theorem ProbBound.integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω→ℝ} (hf : ProbBound f) (hm : Measurable f) : Integrable f μ := by
  obtain ⟨K,hK⟩ := hf
  apply Integrable.mono (integrable_const K) hm.aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by
    change ‖f x‖≤‖K‖
    simp only [Real.norm_eq_abs,abs_of_nonneg (hK x).1]
    exact (hK x).2.trans (le_abs_self K))

theorem ProbBound.integral_prod_right {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω'} [IsProbabilityMeasure μ] {f : Ω×Ω'→ℝ} (hf : ProbBound f) (_hm : Measurable f) :
    ProbBound (fun x=>∫ y,f (x,y) ∂μ) := by
  obtain ⟨K,hK⟩ := hf
  refine ⟨K,fun x=>⟨integral_nonneg (fun y=>(hK (x,y)).1),?_⟩⟩
  have h := integral_mono_of_nonneg (μ:=μ)
    (Eventually.of_forall (fun y=>(hK (x,y)).1)) (integrable_const K)
    (Eventually.of_forall (fun y=>(hK (x,y)).2))
  simpa using h

def PairPower {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    (p : ℝ) (μ : Measure X) (ν : Measure Y) (κ : Measure Ω) (L : Ω→X) (R : Ω→Y) : Prop :=
  ∀ (f : X→ℝ) (g : Y→ℝ), Measurable f → Measurable g → ProbBound f → ProbBound g →
    (∫ z,(f (L z))^p*(g (R z))^p ∂κ)≤
      (∫ x,f x ∂μ)^p*(∫ y,g y ∂ν)^p

theorem pairPower_prod
    {X₁ X₂ Y₁ Y₂ Ω₁ Ω₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {ν₁ : Measure Y₁} {ν₂ : Measure Y₂}
    {κ₁ : Measure Ω₁} {κ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂]
    {L₁ : Ω₁→X₁} {L₂ : Ω₂→X₂} {R₁ : Ω₁→Y₁} {R₂ : Ω₂→Y₂}
    (mL₁ : Measurable L₁) (mL₂ : Measurable L₂) (mR₁ : Measurable R₁) (mR₂ : Measurable R₂)
    {p : ℝ} (hp : 0≤p)
    (h₁ : PairPower p μ₁ ν₁ κ₁ L₁ R₁) (h₂ : PairPower p μ₂ ν₂ κ₂ L₂ R₂) :
    PairPower p (μ₁.prod μ₂) (ν₁.prod ν₂) (κ₁.prod κ₂)
      (fun z=>(L₁ z.1,L₂ z.2)) (fun z=>(R₁ z.1,R₂ z.2)) := by
  intro f g mf mg bf bg
  let F (x : X₁) := ∫ y,f (x,y) ∂μ₂
  let G (x : Y₁) := ∫ y,g (x,y) ∂ν₂
  have mF : Measurable F := mf.stronglyMeasurable.integral_prod_right'.measurable
  have mG : Measurable G := mg.stronglyMeasurable.integral_prod_right'.measurable
  have bF : ProbBound F := bf.integral_prod_right mf
  have bG : ProbBound G := bg.integral_prod_right mg
  let h (z : Ω₁×Ω₂) := (f (L₁ z.1,L₂ z.2))^p*(g (R₁ z.1,R₂ z.2))^p
  have hm : Measurable h :=
    ((mf.comp ((mL₁.comp measurable_fst).prodMk (mL₂.comp measurable_snd))).pow measurable_const).mul
      ((mg.comp ((mR₁.comp measurable_fst).prodMk (mR₂.comp measurable_snd))).pow measurable_const)
  have hi : Integrable h (κ₁.prod κ₂) :=
    (((bf.comp _).pow hp).mul ((bg.comp _).pow hp)).integrable hm
  change (∫ z,h z ∂κ₁.prod κ₂)≤_
  rw [integral_prod _ hi]
  have hfg := h₁ F G mF mG bF bG
  have hx : (∫ x,F x ∂μ₁)=(∫ x,f x ∂μ₁.prod μ₂) := (integral_prod _ (bf.integrable mf)).symm
  have hy : (∫ x,G x ∂ν₁)=(∫ x,g x ∂ν₁.prod ν₂) := (integral_prod _ (bg.integrable mg)).symm
  rw [hx,hy] at hfg
  refine LE.le.trans ?_ hfg
  apply integral_mono hi.integral_prod_left
    ((((bF.comp L₁).pow hp).mul ((bG.comp R₁).pow hp)).integrable
      (((mF.comp mL₁).pow measurable_const).mul ((mG.comp mR₁).pow measurable_const)))
  intro z
  apply h₂ (fun u=>f (L₁ z,u)) (fun u=>g (R₁ z,u))
    (mf.comp (measurable_const.prodMk measurable_id)) (mg.comp (measurable_const.prodMk measurable_id))
    (bf.comp _) (bg.comp _)

theorem scalar_pairPower {r c : ℝ} (hr : 0≤r) (hrc : r^2+c^2=1) :
    PairPower (1/(1+r)) gaussOne gaussOne gaussPair (@Prod.fst ℝ ℝ)
      (fun q=>r*q.1+c*q.2) := by
  intro f g hf hg hF hG
  obtain ⟨K,hK⟩ := hF
  obtain ⟨L,hL⟩ := hG
  exact gaussian_correlated_scalar_bounded f g hf hg (fun x=>(hK x).1) (fun x=>(hL x).1)
    (fun x=>(hK x).2) (fun x=>(hL x).2) hr hrc

end OneExponent.GaussianSec3

noncomputable section
namespace OneExponent.GaussianSec3
open MeasureTheory Real Filter Set
open scoped ENNReal Topology
set_option maxHeartbeats 1100000

theorem pairPower_equiv {X Y Ω X' Y' Ω' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    [MeasurableSpace X'] [MeasurableSpace Y'] [MeasurableSpace Ω']
    {μ : Measure X} {ν : Measure Y} {κ : Measure Ω}
    {μ' : Measure X'} {ν' : Measure Y'} {κ' : Measure Ω'}
    (eX : X≃ᵐ X') (eY : Y≃ᵐ Y') (eΩ : Ω≃ᵐ Ω')
    (hX : MeasurePreserving eX μ μ') (hY : MeasurePreserving eY ν ν')
    (hΩ : MeasurePreserving eΩ κ κ') {p : ℝ} {L : Ω→X} {R : Ω→Y}
    (h : PairPower p μ ν κ L R)
    (L' : Ω'→X') (R' : Ω'→Y')
    (hL : ∀ z,eX (L z)=L' (eΩ z)) (hR : ∀ z,eY (R z)=R' (eΩ z)) :
    PairPower p μ' ν' κ' L' R' := by
  intro f g mf mg bf bg
  have h₁ := h (f ∘ eX) (g ∘ eY) (mf.comp eX.measurable) (mg.comp eY.measurable)
    (bf.comp eX) (bg.comp eY)
  have hI₁ := hX.integral_comp eX.measurableEmbedding f
  have hI₂ := hY.integral_comp eY.measurableEmbedding g
  have hI₃ := hΩ.integral_comp eΩ.measurableEmbedding (fun z=>(f (L' z))^p*(g (R' z))^p)
  simp only [Function.comp_apply,hL,hR] at h₁
  exact hI₃ ▸ hI₁ ▸ hI₂ ▸ h₁

def pairPi (n : ℕ) := Measure.pi (fun _ : Fin n=>gaussPair)

instance pairPi_prob (n : ℕ) : IsProbabilityMeasure (pairPi n) := ⟨by simp [pairPi,Measure.pi_univ]⟩

def pairLeft (n : ℕ) (z : Fin n→ℝ×ℝ) : Fin n→ℝ := fun i=>(z i).1

def pairRight (n : ℕ) (r c : ℝ) (z : Fin n→ℝ×ℝ) : Fin n→ℝ :=
  fun i=>r*(z i).1+c*(z i).2

theorem pairLeft_meas (n : ℕ) : Measurable (pairLeft n) :=
  measurable_pi_lambda _ (fun i=>measurable_fst.comp (measurable_pi_apply i))

theorem pairRight_meas (n : ℕ) (r c : ℝ) : Measurable (pairRight n r c) :=
  measurable_pi_lambda _ (fun i=>(measurable_const.mul (measurable_fst.comp (measurable_pi_apply i))).add
    (measurable_const.mul (measurable_snd.comp (measurable_pi_apply i))))

theorem gaussian_pair_tensorized {r c : ℝ} (hr : 0≤r) (hrc : r^2+c^2=1) (n : ℕ) :
    PairPower (1/(1+r)) (std n) (std n) (pairPi n) (pairLeft n) (pairRight n r c) := by
  induction n with
  | zero =>
      intro f g _ _ _ _
      have h₁ (x : Fin 0→ℝ) : x=0 := Subsingleton.elim _ _
      have h₂ (z : Fin 0→ℝ×ℝ) : pairLeft 0 z=0 := Subsingleton.elim _ _
      have h₃ (z : Fin 0→ℝ×ℝ) : pairRight 0 r c z=0 := Subsingleton.elim _ _
      have e₁ : f=fun _=>f 0 := funext (fun x=>congrArg f (h₁ x))
      have e₂ : g=fun _=>g 0 := funext (fun x=>congrArg g (h₁ x))
      rw [e₁,e₂]
      simp
  | succ n ih =>
      have hP := pairPower_prod measurable_fst (pairLeft_meas n) (by fun_prop)
        (pairRight_meas n r c) (one_div_nonneg.mpr (by linarith : 0≤1+r))
        (scalar_pairPower hr hrc) ih
      let e : (Fin (n+1)→ℝ) ≃ᵐ ℝ×(Fin n→ℝ) := MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) 0
      let eΩ : (Fin (n+1)→ℝ×ℝ) ≃ᵐ (ℝ×ℝ)×(Fin n→ℝ×ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _=>ℝ×ℝ) 0
      have he : MeasurePreserving e (std (n+1)) (gaussOne.prod (std n)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>gaussOne) 0
      have heΩ : MeasurePreserving eΩ (pairPi (n+1)) (gaussPair.prod (pairPi n)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>gaussPair) 0
      refine pairPower_equiv e.symm e.symm eΩ.symm he.symm he.symm heΩ.symm hP
        (pairLeft (n+1)) (pairRight (n+1) r c) ?_ ?_
      · intro z
        change (e.symm (z.1.1,pairLeft n z.2))=pairLeft (n+1) (eΩ.symm z)
        funext i
        refine Fin.cases ?_ (fun j=>?_) i
        · simp [e,eΩ,pairLeft,MeasurableEquiv.piFinSuccAbove_symm_apply]
        · simp [e,eΩ,pairLeft,MeasurableEquiv.piFinSuccAbove_symm_apply]
      · intro z
        change e.symm (r*z.1.1+c*z.1.2,pairRight n r c z.2)=pairRight (n+1) r c (eΩ.symm z)
        funext i
        refine Fin.cases ?_ (fun j=>?_) i
        · simp [e,eΩ,pairRight,MeasurableEquiv.piFinSuccAbove_symm_apply]
        · simp [e,eΩ,pairRight,MeasurableEquiv.piFinSuccAbove_symm_apply]

end OneExponent.GaussianSec3
