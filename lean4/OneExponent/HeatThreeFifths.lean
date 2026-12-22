import OneExponent.UpperTransferComplete
import OneExponent.MulticlassSeparation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
namespace OneExponent.Heat
open Finset
open scoped Classical
variable {n : ℕ}

def atomStop : Word n → ℝ
  | .stop => 1
  | .emit _ _ => 0
  | .mix p u v => (1-p.val)*atomStop u+p.val*atomStop v

def tailSurv (P : Fin n → Prop) (w : Word n) : ℝ := surv P w-atomStop w

def strictU (i : Fin n) (w : Word n) : ℝ := tailSurv (fun j=>i<j) w
def strictD (i : Fin n) (w : Word n) : ℝ := tailSurv (fun j=>j < i) w

def crossCharge : Word n → ℝ
  | .stop => 0
  | .emit i w => strictU i w*strictD i w+crossCharge w
  | .mix p u v => (1-p.val)*crossCharge u+p.val*crossCharge v

theorem atomStop_nonneg (w : Word n) : 0≤atomStop w := by
  induction w with
  | stop => norm_num [atomStop]
  | emit _ _ _ => simp [atomStop]
  | mix p u v ih iu =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.property.2) ih) (mul_nonneg p.property.1 iu)

theorem atomStop_le_surv (P : Fin n→Prop) (w : Word n) : atomStop w≤surv P w := by
  induction w with
  | stop => rfl
  | emit i w _ => exact (surv_bounds P (.emit i w)).1
  | mix p u v ih iu =>
    exact add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left iu p.property.1)

theorem strictU_nonneg (i : Fin n) (w : Word n) : 0≤strictU i w :=
  sub_nonneg.mpr (atomStop_le_surv _ _)

theorem strictD_nonneg (i : Fin n) (w : Word n) : 0≤strictD i w :=
  sub_nonneg.mpr (atomStop_le_surv _ _)

theorem heat_exclusion (i : Fin n) (w : Word n) : atomStop w+strictU i w+strictD i w≤1 := by
  induction w with
  | stop => norm_num [atomStop, strictU, strictD, tailSurv, surv]
  | emit j w _ =>
    simp only [atomStop, strictU, strictD, tailSurv, surv, sub_zero, zero_add]
    split <;> split
    · exfalso; exact (asymm ‹i < j› ‹j < i›)
    · simpa using (surv_bounds (fun j=>i<j) w).2
    · simpa using (surv_bounds (fun j=>j < i) w).2
    · norm_num
  | mix p u v ih iv =>
    simp only [atomStop, strictU, strictD, tailSurv, surv] at ih iv ⊢
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2),
      mul_le_mul_of_nonneg_left iv p.property.1]

theorem strict_prod_le_quarter (i : Fin n) (w : Word n) : strictU i w*strictD i w≤1/4 := by
  have h := heat_exclusion i w
  have ha := atomStop_nonneg w
  have hu := strictU_nonneg i w
  have hd := strictD_nonneg i w
  have hS : (strictU i w+strictD i w)^2≤1^2 :=
    pow_le_pow_left₀ (add_nonneg hu hd) (by linarith) 2
  nlinarith [sq_nonneg (strictU i w-strictD i w)]

theorem strict_product_extract (i : Fin n) (w : Word n) : product i w ≤ atomStop w+strictU i w*strictD i w := by
  have h := heat_exclusion i w
  have ha := atomStop_nonneg w
  have h' := mul_le_mul_of_nonneg_left h ha
  unfold product up down
  dsimp [strictU, strictD, tailSurv] at h' ⊢
  nlinarith only [h']

theorem Z_zero_le_stop_cross (w : Word n) : Z 0 w+atomStop w≤1+crossCharge w := by
  induction w with
  | stop => simp [Z, score, atomStop, crossCharge]
  | emit i w ih =>
    have h := strict_product_extract i w
    simp only [Z, show (1:ℝ)+0/2=1 by norm_num, Real.rpow_one, score, atomStop,
      crossCharge] at ih ⊢
    linarith
  | mix p u v ih iv =>
    simp only [Z, score, atomStop, crossCharge] at ih iv ⊢
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2),
      mul_le_mul_of_nonneg_left iv p.property.1]

end OneExponent.Heat
namespace OneExponent.Heat
open MeasureTheory Set Real Filter
open scoped Topology
def mass (f : ℝ→ℝ) : ℝ := ∫ x in Ioi (0:ℝ), f x
def tail (f : ℝ→ℝ) (a : ℝ) : ℝ := ∫ x in Ioi a, f x
def heatK (s t : ℝ) : ℝ := exp (-|s-t|)/2
def heatH (t : ℝ) : ℝ := exp (-t)/2
def flow (f : ℝ→ℝ) (t : ℝ) : ℝ := mass (fun s => heatK t s*f s)

theorem heatH_nonneg (t : ℝ) : 0≤heatH t := by unfold heatH; positivity

theorem heatK_nonneg (s t : ℝ) : 0≤heatK s t := by unfold heatK; positivity

theorem heatK_symm (s t : ℝ) : heatK s t = heatK t s := by rw [heatK, heatK, abs_sub_comm]

theorem heatK_le_half (s t : ℝ) : heatK s t ≤ 1/2 := by
  unfold heatK
  have h := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (s-t)))
  linarith

theorem heatK_bounded (s t : ℝ) : |heatK s t|≤1/2 := by
  rw [abs_of_nonneg (heatK_nonneg s t)]
  exact heatK_le_half s t

theorem heatH_integrable (a : ℝ) : IntegrableOn heatH (Ioi a) := by
  simpa [heatH,div_eq_mul_inv] using (integrableOn_exp_neg_Ioi a).mul_const (2:ℝ)⁻¹

theorem heatH_tail (a : ℝ) : tail heatH a=heatH a := by
  unfold tail heatH
  rw [integral_div, integral_exp_neg_Ioi]

theorem heatH_mass : mass heatH=1/2 := by
  change tail heatH 0 = _
  rw [heatH_tail]; simp [heatH]

theorem integral_exp_linear_interval {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ x in a..b, exp (c*x)) = (exp (c*b)-exp (c*a))/c := by
  have hder (x : ℝ) : HasDerivAt (fun y : ℝ => exp (c*y)/c) (exp (c*x)) x := by
    convert (((hasDerivAt_id x).const_mul c).exp.div_const c) using 1
    simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    ((continuous_exp.comp ((continuous_const : Continuous (fun _ : ℝ => c)).mul continuous_id)).intervalIntegrable _ _)]
  ring

theorem integral_exp_linear_segment {c : ℝ} (hc : c≠0) {b : ℝ} (hb : 0≤b) :
    (∫ x in Ioc (0:ℝ) b, exp (c*x)) = (exp (c*b)-1)/c := by
  rw [← intervalIntegral.integral_of_le hb, integral_exp_linear_interval hc]
  simp

theorem exp_mul_integrableOn_segment (c : ℝ) {b : ℝ} (_hb : 0≤b) :
    IntegrableOn (fun x : ℝ=>exp (c*x)) (Ioc 0 b) :=
  (((continuous_exp.comp ((continuous_const : Continuous (fun _ : ℝ => c)).mul continuous_id)).intervalIntegrable (μ:=volume) 0 b).1)

theorem split_Ioi_integral {f : ℝ→ℝ} (hf : IntegrableOn f (Ioi 0))
    {b : ℝ} (hb : 0≤b) :
    mass f=(∫ x in Ioc (0:ℝ) b, f x)+(∫ x in Ioi b, f x) := by
  unfold mass
  rw [← Ioc_union_Ioi_eq_Ioi hb,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
  · exact hf.mono_set (fun x hx=>hx.1)
  · exact hf.mono_set (Ioi_subset_Ioi hb)

theorem heat_propagate_linear_integrable {a t : ℝ} (ha : -1<a) (ht : 0≤t) :
    IntegrableOn (fun s=>heatK t s*exp (-a*s)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi ht]
  apply IntegrableOn.union
  · have h (s : ℝ) (hs : s∈Ioc (0:ℝ) t) :
        heatK t s*exp (-a*s) = (exp (-t)/2)*exp ((1-a)*s) := by
      rw [heatK, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      rw [show -(t-s)= -t+s by ring, exp_add, show (1-a)*s=s+(-a*s) by ring, exp_add]
      ring
    exact ((exp_mul_integrableOn_segment (1-a) ht).const_mul (exp (-t)/2)).congr (ae_restrict_iff' measurableSet_Ioc |>.mpr (Filter.Eventually.of_forall (fun s hs=>(h s hs).symm)))
  · have h (s : ℝ) (hs : s∈Ioi t) :
        heatK t s*exp (-a*s) = (exp t/2)*exp (-(1+a)*s) := by
      rw [heatK, abs_of_nonpos (sub_nonpos.mpr hs.le)]
      rw [show -(-(t-s))= t + -s by ring, exp_add,
        show -(1+a)*s= -s+(-a*s) by ring, exp_add]
      ring
    exact ((integrableOn_exp_mul_Ioi (by linarith : -(1+a)<0) t).const_mul
      (exp t/2)).congr (ae_restrict_iff' measurableSet_Ioi |>.mpr (Filter.Eventually.of_forall (fun s hs=>(h s hs).symm)))

theorem heat_propagate_linear {a t : ℝ} (ha : -1<a) (haa : a<1) (ht : 0≤t) :
    flow (fun s=>exp (-a*s)) t =
      exp (-a*t)/(1-a^2)-exp (-t)/(2*(1-a)) := by
  unfold flow
  rw [split_Ioi_integral (heat_propagate_linear_integrable ha ht) ht]
  have h₁ : (∫ s in Ioc (0:ℝ) t, heatK t s*exp (-a*s)) =
      (exp (-t)/2) * ((exp ((1-a)*t)-1)/(1-a)) := by
    rw [← integral_exp_linear_segment (by linarith : 1-a ≠ 0) ht, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [heatK, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [show -(t-s)= -t+s by ring, exp_add, show (1-a)*s=s+(-a*s) by ring, exp_add]
    ring
  have h₂ : (∫ s in Ioi t, heatK t s*exp (-a*s)) =
      (exp t/2) * ((-exp (-(1+a)*t))/(-(1+a))) := by
    rw [← integral_exp_mul_Ioi (by linarith : -(1+a)<0) t, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [heatK, abs_of_nonpos (sub_nonpos.mpr hs.le)]
    rw [show -(-(t-s))= t + -s by ring, exp_add,
      show -(1+a)*s= -s+(-a*s) by ring, exp_add]
    ring
  simp only [neg_div_neg_eq] at h₂
  rw [h₁,h₂]
  have hx : exp (-t)*exp ((1-a)*t)=exp (-a*t) := by rw [← exp_add]; congr 1; ring
  have hy : exp t*exp (-(1+a)*t)=exp (-a*t) := by rw [← exp_add]; congr 1; ring
  have han : 1-a^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr haa) (show 0<1+a by linarith)]
  calc
    _ = (exp (-t)*exp ((1-a)*t)-exp (-t))/(2*(1-a)) +
        exp t*exp (-(1+a)*t)/(2*(1+a)) := by field_simp [show 1-a≠0 by linarith,show 1+a≠0 by linarith]; ring
    _ = _ := by rw [hx,hy]; field_simp [han, show 1-a≠0 by linarith,show 1+a≠0 by linarith]; ring

theorem heat_rowsum (ht : 0≤t) : flow (fun _=>1) t=1-heatH t := by
  have h := heat_propagate_linear (a:=0) (t:=t) (by norm_num) (by norm_num) ht
  simpa [heatH] using h

end OneExponent.Heat

namespace OneExponent.Heat
open Finset
open scoped Classical NNReal

abbrev Mask (n : ℕ) := Fin n → Option ℝ≥0
abbrev Marking (n : ℕ) := Fin n → Option (Bool × ℝ≥0)

def Good (b : Bool) (x y : Fin n) : Prop := if b then x < y else y < x

def lowerMask (A : Marking n) : Mask n := fun i => (A i).map Prod.snd

def Valid (A : Marking n) : Prop :=
  ∀ x y tx ty, A x=some (true,tx) → A y=some (false,ty) → x < y

def Between (A : Marking n) (i : Fin n) : Prop :=
  ∀ x b t, A x=some (b,t) → Good b x i

def prune (A : Marking n) (i : Fin n) : Marking n :=
  fun x => (A x).filter (fun b => decide (Good b.1 x i))

def place (A : Marking n) (i : Fin n) (b : Bool) (t : ℝ≥0) : Marking n :=
  Function.update A i (some (b,t))

def onlyDeletes (A B : Mask n) : Prop := ∀ x, A x=none ∨ A x=B x

theorem good_ne {b : Bool} {x i : Fin n} (h : Good b x i) : x≠i := by
  cases b <;> simp [Good] at h ⊢ <;> omega

theorem prune_some {A : Marking n} {x i : Fin n} {b : Bool} {t : ℝ≥0} :
    prune A i x=some (b,t) ↔ A x=some (b,t) ∧ Good b x i := by
  unfold prune
  cases h : A x <;> simp [h]

theorem prune_between (A : Marking n) (i : Fin n) : Between (prune A i) i :=
  fun _ _ _ h => (prune_some.mp h).2

theorem prune_valid (A : Marking n) (i : Fin n) : Valid (prune A i) := by
  intro x y tx ty hx hy
  have h := (prune_some.mp hx).2
  have h' := (prune_some.mp hy).2
  simp [Good] at h h'
  exact h.trans h'

theorem between_none {A : Marking n} {i : Fin n} (h : Between A i) : A i=none := by
  cases h' : A i with
  | none => rfl
  | some b =>
    obtain ⟨v,t⟩ := b
    exact (good_ne (h _ _ _ h') rfl).elim

theorem place_valid {A : Marking n} {i : Fin n} (h : Between A i) (b : Bool)
    (t : ℝ≥0) (hA : Valid A) : Valid (place A i b t) := by
  intro x y tx ty hx hy
  by_cases hxi : x=i
  · subst x
    have hb : b=true := by simpa [place] using congrArg (fun a : Option (Bool×ℝ≥0) => a.map Prod.fst) hx
    have hyi : y≠i := by intro e; subst y; simp [place,hb] at hy
    have he := h y false ty (by simpa [place, Function.update_of_ne hyi] using hy)
    simpa [Good] using he
  · by_cases hyi : y=i
    · subst y
      have he := h x true tx (by simpa [place, Function.update_of_ne hxi] using hx)
      simpa [Good] using he
    · exact hA x y tx ty (by simpa [place, Function.update_of_ne hxi] using hx)
        (by simpa [place, Function.update_of_ne hyi] using hy)

theorem lowerMask_place (A : Marking n) (i : Fin n) (b : Bool) (t : ℝ≥0) :
    lowerMask (place A i b t) = Function.update (lowerMask A) i (some t) := by
  funext x
  by_cases hx : x=i
  · subst x; simp [lowerMask,place]
  · simp [lowerMask,place,Function.update_of_ne hx]

theorem prune_deletes (A : Marking n) (i : Fin n) :
    onlyDeletes (lowerMask (prune A i)) (lowerMask A) := by
  intro x
  unfold lowerMask prune
  cases h : A x with
  | none => exact Or.inl rfl
  | some v =>
    by_cases hh : Good v.1 x i <;> simp [Option.filter,hh]

structure HeatGeometry (n : ℕ) where
  pot : Mask n → ℝ
  bill : Mask n → Fin n → Bool → ℝ≥0 → ℝ
  pos : ∀ A x b t, 0≤bill A x b t
  localBill : ∀ A B x b t,
    (∀ j, (if b then j < x else x < j) → A j=B j) → bill A x b t=bill B x b t
  erase : ∀ A B, onlyDeletes A B → pot A≤pot B
  cut : ∀ A : Marking n, Valid A →
    (∑ x, match A x with
       | some (b,t) => bill (lowerMask A) x b t
       | none => 0) ≤ pot (lowerMask A)
  insert : ∀ A x, A x=none → ∀ uv : ℝ, 0<uv → uv≤1/4 →
    ∃ t : ℝ≥0, bill A x true t*bill A x false t=uv ∧
      pot (Function.update A x (some t)) ≤ pot A+uv

def live (G : HeatGeometry n) (A : Marking n) (w : Word n) : ℝ :=
  ∑ x, match A x with
    | some (b,t) => G.bill (lowerMask A) x b t * surv (Good b x) w
    | none => 0

def waiting (G : HeatGeometry n) (A : Marking n) (x : Fin n) (t : ℝ≥0) (w : Word n) : ℝ :=
  G.bill (lowerMask A) x true t*strictU x w + G.bill (lowerMask A) x false t*strictD x w

theorem live_stop (G : HeatGeometry n) (A : Marking n) (hA : Valid A) :
    live G A .stop ≤ G.pot (lowerMask A) := by
  convert G.cut A hA using 1
  unfold live
  apply sum_congr rfl
  intro x _
  cases h : A x with
  | none => simp
  | some b => rcases b with ⟨b,t⟩; simp [surv]

theorem live_mix (G : HeatGeometry n) (A : Marking n) (p : Price) (u v : Word n) :
    live G A (.mix p u v)=(1-p.val)*live G A u+p.val*live G A v := by
  simp only [live, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases h : A x with
  | none => simp
  | some b => rcases b with ⟨b,t⟩; simp [surv]; ring

theorem waiting_mix (G : HeatGeometry n) (A : Marking n) (x : Fin n) (t : ℝ≥0)
    (p : Price) (u v : Word n) :
    waiting G A x t (.mix p u v)=(1-p.val)*waiting G A x t u+p.val*waiting G A x t v := by
  simp [waiting, strictU, strictD, tailSurv, atomStop, surv]
  ring

theorem lowerMask_some (A : Marking n) (x : Fin n) {b : Bool} {t : ℝ≥0}
    (h : A x=some (b,t)) : lowerMask A x=some t := by simp [lowerMask,h]

theorem prune_unaffected_at_left {A : Marking n} {i x j : Fin n}
    {t : ℝ≥0} (hA : Valid A) (hx : A x=some (true,t)) (hxi : x < i) (hjx : j < x) :
    lowerMask A j=lowerMask (prune A i) j := by
  cases hj : A j with
  | none => simp [lowerMask,prune,hj]
  | some a =>
    obtain ⟨b,u⟩ := a
    cases b with
    | true =>
      have h' : Good true j i := by simpa [Good] using hjx.trans hxi
      simp [lowerMask,prune,hj,Option.filter,h']
    | false => exact (asymm hjx (hA x j t u hx hj)).elim

theorem prune_unaffected_at_right {A : Marking n} {i x j : Fin n}
    {t : ℝ≥0} (hA : Valid A) (hx : A x=some (false,t)) (hix : i < x) (hxj : x < j) :
    lowerMask A j=lowerMask (prune A i) j := by
  cases hj : A j with
  | none => simp [lowerMask,prune,hj]
  | some a =>
    obtain ⟨b,u⟩ := a
    cases b with
    | false =>
      have h' : Good false j i := by simpa [Good] using hix.trans hxj
      simp [lowerMask,prune,hj,Option.filter,h']
    | true => exact (asymm hxj (hA j x u t hj hx)).elim

theorem live_emit_prune (G : HeatGeometry n) (A : Marking n) (hA : Valid A)
    (i : Fin n) (w : Word n) : live G A (.emit i w)=live G (prune A i) w := by
  unfold live
  apply sum_congr rfl
  intro x _
  cases h : A x with
  | none => simp [prune,h]
  | some bt =>
    obtain ⟨b,t⟩ := bt
    by_cases hG : Good b x i
    · have hh := G.localBill (lowerMask A) (lowerMask (prune A i)) x b t (by
        intro j hj
        cases b
        · exact prune_unaffected_at_right hA h (by simpa [Good] using hG) (by simpa using hj)
        · exact prune_unaffected_at_left hA h (by simpa [Good] using hG) (by simpa using hj))
      rw [(prune_some.mpr ⟨h,hG⟩)]
      simp [surv,hG,hh]
    · simp [surv,hG,prune,Option.filter,h]

theorem place_old_bill (G : HeatGeometry n) (A : Marking n) {i : Fin n}
    (hA : Between A i) (b : Bool) (t : ℝ≥0) {x : Fin n} {b' : Bool} {t' : ℝ≥0}
    (hx : A x=some (b',t')) :
    G.bill (lowerMask (place A i b t)) x b' t'=G.bill (lowerMask A) x b' t' := by
  apply G.localBill
  intro j hj
  rw [lowerMask_place]
  have hg := hA x b' t' hx
  have hj' : j≠i := by
    cases b' <;> simp [Good] at hg hj <;> omega
  rw [Function.update_of_ne hj']

theorem place_own_bill (G : HeatGeometry n) (A : Marking n) (i : Fin n)
    (b : Bool) (t : ℝ≥0) :
    G.bill (lowerMask (place A i b t)) i b t=G.bill (lowerMask A) i b t := by
  apply G.localBill
  intro j hj
  rw [lowerMask_place, Function.update_of_ne]
  cases b <;> simp at hj <;> omega

theorem live_place (G : HeatGeometry n) (A : Marking n) {i : Fin n}
    (hA : Between A i) (b : Bool) (t : ℝ≥0) (w : Word n) :
    live G (place A i b t) w=live G A w+G.bill (lowerMask A) i b t*surv (Good b i) w := by
  unfold live
  have he : (∑ x : Fin n, if x=i then G.bill (lowerMask A) i b t*surv (Good b i) w else 0)
      = G.bill (lowerMask A) i b t*surv (Good b i) w := by simp
  rw [← he,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hxi : x=i
  · subst x
    have ht : place A i b t i=some (b,t) := by simp [place]
    rw [ht,between_none hA]
    simp [place_own_bill]
  · have hn : ¬ i=x := Ne.symm hxi
    have ht : place A i b t x=A x := Function.update_of_ne hxi _ _
    simp only [ht,hxi, hn, if_false, add_zero]
    cases h : A x with
    | none => rfl
    | some bt =>
      obtain ⟨b',t'⟩ := bt
      simp only [place_old_bill G A hA b t h]

end OneExponent.Heat

namespace OneExponent.Heat
open Finset
open scoped Classical NNReal

theorem waiting_stop (G : HeatGeometry n) (A : Marking n) (x : Fin n) (t : ℝ≥0) :
    waiting G A x t .stop=0 := by simp [waiting,strictU,strictD,tailSurv,surv,atomStop]

theorem waiting_realized (G : HeatGeometry n) (A : Marking n) {x : Fin n}
    (hx : Between A x) (i : Fin n) (t : ℝ≥0) (w : Word n) :
    live G A (.emit i w)+waiting G A x t (.emit i w) =
      live G (place A x (decide (x < i)) t) (.emit i w) := by
  rw [live_place G A hx]
  by_cases h : x < i
  · have hh : ¬ i < x := asymm h
    simp [waiting,strictU,strictD,tailSurv,atomStop,surv,Good,h,hh,show Good true x = (fun j=>x < j) by rfl,show Good false x = (fun j=>j < x) by rfl]
  · by_cases hh : i < x
    · simp [waiting,strictU,strictD,tailSurv,atomStop,surv,Good,h,hh,show Good true x = (fun j=>x < j) by rfl,show Good false x = (fun j=>j < x) by rfl]
    · simp [waiting,strictU,strictD,tailSurv,atomStop,surv,Good,h,hh,show Good true x = (fun j=>x < j) by rfl,show Good false x = (fun j=>j < x) by rfl]

def payStable (G : HeatGeometry n) (w : Word n) : Prop :=
  ∀ A : Marking n, Valid A → crossCharge w+live G A w ≤ G.pot (lowerMask A)

def payPending (G : HeatGeometry n) (w : Word n) : Prop :=
  ∀ (A : Marking n) (x : Fin n) (t : ℝ≥0), Valid A → Between A x →
    crossCharge w+live G A w+waiting G A x t w ≤
      G.pot (Function.update (lowerMask A) x (some t))

theorem pay_emit (G : HeatGeometry n) (i : Fin n) (w : Word n)
    (hS : payStable G w) (hP : payPending G w) :
    payStable G (.emit i w) := by
  intro A hA
  rw [live_emit_prune G A hA]
  have hE := G.erase _ _ (prune_deletes A i)
  let B := prune A i
  have hV : Valid B := prune_valid A i
  have hB : Between B i := prune_between A i
  let u := strictU i w
  let v := strictD i w
  have hu : 0≤u := strictU_nonneg i w
  have hv : 0≤v := strictD_nonneg i w
  have huv : u*v ≤ 1/4 := strict_prod_le_quarter i w
  change (u*v+crossCharge w)+live G B w ≤ _
  rcases (mul_nonneg hu hv).eq_or_lt with h0 | hp
  · rw [← h0,zero_add]
    exact (hS B hV).trans hE
  obtain ⟨t,hProd,hPot⟩ := G.insert (lowerMask B) i (by simp [lowerMask,between_none hB]) (u*v) hp huv
  have hI := hP B i t hV hB
  let a := G.bill (lowerMask B) i true t
  let b := G.bill (lowerMask B) i false t
  change a*b=u*v at hProd
  have ha : 0≤a := G.pos _ _ _ _
  have hb : 0≤b := G.pos _ _ _ _
  have h1 : 0≤a*u+b*v := add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  have hm : 2*(u*v) ≤ a*u+b*v := by
    by_contra hn
    have hn' : a*u+b*v < 2*(u*v) := lt_of_not_ge hn
    have q : (a*u+b*v)^2 < (2*(u*v))^2 := pow_lt_pow_left₀ hn' h1 (by decide)
    nlinarith only [q, sq_nonneg (a*u-b*v), congrArg (fun z : ℝ=>z*(u*v)) hProd]
  change crossCharge w+live G B w+(a*u+b*v) ≤ _ at hI
  linarith [hI.trans hPot]

theorem mask_update_ext (A : Mask n) (i : Fin n) (t : ℝ≥0) :
    onlyDeletes A (Function.update A i (some t)) ∨ A i≠none := by
  by_cases h : A i=none
  · left
    intro j
    by_cases hji : j=i
    · subst j; exact Or.inl h
    · exact Or.inr (by rw [Function.update_of_ne hji])
  · exact Or.inr h

theorem all_word_heat_payment (G : HeatGeometry n) (w : Word n) :
    payStable G w ∧ payPending G w := by
  induction w with
  | stop =>
    constructor
    · intro A hA
      simpa [crossCharge] using live_stop G A hA
    · intro A i t hA hi
      have h := mask_update_ext (lowerMask A) i t
      have he : lowerMask A i=none := by simp [lowerMask, between_none hi]
      have hh := G.erase _ _ (h.resolve_right (by simpa using he))
      simpa [crossCharge, waiting_stop] using (live_stop G A hA).trans hh
  | mix p u v Iu Iv =>
    constructor
    · intro A hA
      have h₁ := mul_le_mul_of_nonneg_left (Iu.1 A hA) (sub_nonneg.mpr p.property.2)
      have h₂ := mul_le_mul_of_nonneg_left (Iv.1 A hA) p.property.1
      rw [live_mix]; simp only [crossCharge]
      linarith only [h₁,h₂]
    · intro A x t hA hx
      have h₁ := mul_le_mul_of_nonneg_left (Iu.2 A x t hA hx) (sub_nonneg.mpr p.property.2)
      have h₂ := mul_le_mul_of_nonneg_left (Iv.2 A x t hA hx) p.property.1
      rw [waiting_mix,live_mix]; simp only [crossCharge]
      linarith only [h₁,h₂]
  | emit i w I =>
    have H := pay_emit G i w I.1 I.2
    refine ⟨H,?_⟩
    intro A x t hA hx
    have hT := H (place A x (decide (x < i)) t) (place_valid hx _ _ hA)
    rw [lowerMask_place] at hT
    linarith only [hT,waiting_realized G A hx i t w]

theorem Z_zero_le_heat (G : HeatGeometry n) (w : Word n) :
    Z 0 w ≤ 1+G.pot (fun _=>none) := by
  let A : Marking n := fun _ => none
  have hA : Valid A := by intro x y tx ty hx hy; simp [A] at hx
  have h := (all_word_heat_payment G w).1 A hA
  have h' := Z_zero_le_stop_cross w
  have h₀ := atomStop_nonneg w
  have hfin : crossCharge w ≤ G.pot (fun _=>none) := by simpa [A,lowerMask,live] using h
  linarith

end OneExponent.Heat

namespace OneExponent.Heat
open MeasureTheory Set Real Filter
open scoped Topology NNReal ENNReal
abbrev posVolume : Measure ℝ := volume.restrict (Ioi (0:ℝ))

structure Density where
  val : ℝ→ℝ
  measurable : Measurable val
  integrable : Integrable val posVolume
  nonneg : ∀ x, 0≤val x
  bound : ∀ x≥0, val x≤1

def heatPair (f g : ℝ→ℝ) : ℝ := mass (fun t => f t*g t)

theorem heatK_uncurry_cont : Continuous (fun st : ℝ×ℝ => heatK st.1 st.2) := by
  unfold heatK
  exact (continuous_exp.comp (continuous_fst.sub continuous_snd).abs.neg).div_const _

theorem heatK_slice_integrable {t : ℝ} (ht : 0≤t) : Integrable (heatK t) posVolume := by
  simpa only [neg_zero, zero_mul, exp_zero, mul_one] using
    heat_propagate_linear_integrable (a:=0) (by norm_num) ht

theorem multiply_heatK_integrable (f : Density) (t : ℝ) :
    Integrable (fun s => heatK t s*f.val s) posVolume := by
  apply Integrable.mono (f.integrable.const_mul (1/2:ℝ))
  · exact (((heatK_uncurry_cont.comp (continuous_const.prodMk continuous_id)).measurable).mul
      f.measurable).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun s => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (f.nonneg s)]
      rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      exact mul_le_mul_of_nonneg_right (heatK_bounded t s) (f.nonneg s))

theorem flow_measurable (f : Density) : Measurable (flow f.val) := by
  apply StronglyMeasurable.measurable
  exact (heatK_uncurry_cont.measurable.mul (f.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'

theorem flow_nonneg {f : ℝ→ℝ} (hf : ∀ s, 0≤f s) (t : ℝ) : 0≤flow f t :=
  integral_nonneg (fun s=>mul_nonneg (heatK_nonneg _ _) (hf s))

theorem flow_mono {f g : ℝ→ℝ} {t : ℝ}
    (hf : Integrable (fun s=>heatK t s*f s) posVolume)
    (hg : Integrable (fun s=>heatK t s*g s) posVolume)
    (hfg : ∀ s≥0, f s≤g s) : flow f t≤flow g t := by
  exact integral_mono_ae hf hg ((ae_restrict_iff' measurableSet_Ioi).mpr <|
    Filter.Eventually.of_forall (fun s hs=>mul_le_mul_of_nonneg_left (hfg s hs.le) (heatK_nonneg _ _)))

theorem flow_le_complement (f : Density) {t : ℝ} (ht : 0≤t) :
    flow f.val t ≤ 1-heatH t := by
  rw [← heat_rowsum ht]
  exact flow_mono (multiply_heatK_integrable f t) (by simp only [mul_one]; exact heatK_slice_integrable ht)
    f.bound

theorem flow_joint_integrable (f : Density) :
    Integrable (fun st : ℝ×ℝ => heatK st.1 st.2 * f.val st.2) (posVolume.prod posVolume) := by
  have hJ : AEStronglyMeasurable (fun st : ℝ×ℝ => heatK st.1 st.2 * f.val st.2) (posVolume.prod posVolume) :=
    (heatK_uncurry_cont.measurable.mul (f.measurable.comp measurable_snd)).aestronglyMeasurable
  apply (integrable_prod_iff' hJ).mpr
  constructor
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall (fun t ht => by
      change Integrable (fun s=>heatK s t*f.val t) posVolume
      simp_rw [fun s=>heatK_symm s t]
      exact (heatK_slice_integrable ht.le).mul_const _)
  · apply Integrable.mono f.integrable
    · simpa [Function.comp_def] using hJ.prod_swap.norm.integral_prod_right'
    · apply (ae_restrict_iff' measurableSet_Ioi).mpr
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      have he : (∫ s, ‖heatK s t * f.val t‖ ∂posVolume) = (1-heatH t)* f.val t := by
        simp_rw [Real.norm_of_nonneg (mul_nonneg (heatK_nonneg _ _) (f.nonneg t)),
          heatK_symm (t:=t)]
        rw [integral_mul_const]
        have hrow : (∫ s,heatK t s ∂posVolume)=1-heatH t := by
          simpa only [flow,mass,mul_one] using heat_rowsum ht.le
        rw [hrow]
      rw [he,Real.norm_of_nonneg (mul_nonneg (by
        rw [←heat_rowsum ht.le]; exact flow_nonneg (fun _=>zero_le_one) _) (f.nonneg t)),
        Real.norm_of_nonneg (f.nonneg t)]
      nlinarith [mul_nonneg (heatH_nonneg t) (f.nonneg t)]

theorem flow_integrable (f : Density) : Integrable (flow f.val) posVolume :=
  (flow_joint_integrable f).integral_prod_left

theorem flow_mass (f : Density) : mass (flow f.val) = mass f.val-heatPair heatH f.val := by
  have hf : Integrable (fun x => heatH x*f.val x) posVolume := by
    apply Integrable.mono (f.integrable.const_mul (1/2:ℝ))
      ((continuous_exp.comp continuous_id.neg).measurable.div_const 2 |>.mul f.measurable |>.aestronglyMeasurable)
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hh : heatH x≤1/2 := by unfold heatH; linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)]
    change ‖heatH x*f.val x‖ ≤ ‖(1/2:ℝ)*f.val x‖
    simpa only [Real.norm_of_nonneg (mul_nonneg (heatH_nonneg x) (f.nonneg x)),
      Real.norm_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤1/2) (f.nonneg x))] using
        mul_le_mul_of_nonneg_right hh (f.nonneg x)
  change (∫ x, ∫ s, heatK x s*f.val s ∂posVolume ∂posVolume) =
    (∫ x, f.val x ∂posVolume) - (∫ x, heatH x*f.val x ∂posVolume)
  rw [integral_integral_swap (f:=fun x s : ℝ=>heatK x s*f.val s) (flow_joint_integrable f),
    ← integral_sub f.integrable hf]
  apply integral_congr_ae
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun t ht => ?_))
  simp_rw [heatK_symm (t:=t)]
  rw [integral_mul_const]
  have h : (∫ s, heatK t s ∂posVolume)=1-heatH t := by
    simpa only [flow, mass, mul_one] using heat_rowsum ht.le
  rw [h]; ring

theorem flow_reverse (f g : Density) :
    heatPair (flow f.val) g.val=heatPair f.val (flow g.val) := by
  have hi : Integrable (fun st : ℝ×ℝ => (heatK st.1 st.2*f.val st.2)*g.val st.1)
      (posVolume.prod posVolume) := by
    apply Integrable.mono (flow_joint_integrable f)
      ((heatK_uncurry_cont.measurable.mul (f.measurable.comp measurable_snd)).mul
        (g.measurable.comp measurable_fst)).aestronglyMeasurable
    have h : ∀ᵐ st : ℝ×ℝ ∂posVolume.prod posVolume, st.1∈Ioi (0:ℝ) := by
      apply (MeasureTheory.Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Filter.Eventually.of_forall (fun _ => hx)
    filter_upwards [h] with st hs
    change ‖(heatK st.1 st.2*f.val st.2)*g.val st.1‖ ≤ ‖heatK st.1 st.2*f.val st.2‖
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatK_nonneg _ _),
      abs_of_nonneg (f.nonneg _), abs_of_nonneg (g.nonneg _),← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (heatK_nonneg _ _) (f.nonneg _)) (g.bound _ hs.le)
  change (∫ s, (∫ t,heatK s t*f.val t ∂posVolume)*g.val s ∂posVolume) =
    ∫ t, f.val t*(∫ s,heatK t s*g.val s ∂posVolume) ∂posVolume
  calc
    _ = (∫ s, ∫ t,(heatK s t*f.val t)*g.val s ∂posVolume ∂posVolume) := by
      simp_rw [integral_mul_const]
    _ = (∫ t, ∫ s,(heatK s t*f.val t)*g.val s ∂posVolume ∂posVolume) :=
      integral_integral_swap (f:=fun s t : ℝ=>(heatK s t*f.val t)*g.val s) hi
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun s=>by dsimp only; rw [heatK_symm t s]; ring))

def noDensity : Density where
  val := fun _=>0
  measurable := measurable_const
  integrable := integrable_zero _ _ _
  nonneg := fun _=>le_rfl
  bound := fun _ _=>zero_le_one

def incoming (f : Density) : Density where
  val := fun t=>heatH t+flow f.val t
  measurable := ((continuous_exp.comp continuous_id.neg).measurable.div_const 2).add (flow_measurable f)
  integrable := (heatH_integrable 0).add (flow_integrable f)
  nonneg := fun t=> add_nonneg (heatH_nonneg _) (flow_nonneg f.nonneg _)
  bound := fun t ht=> by linarith [flow_le_complement f ht]

def passHeight (b : Option ℝ≥0) (x : ℝ) : Prop :=
  match b with | none => True | some t => x≤(t:ℝ)

theorem passHeight_measurable (b : Option ℝ≥0) : MeasurableSet {x : ℝ | passHeight b x} := by
  cases b
  · simp [passHeight]
  · exact measurableSet_Iic

def masked (b : Option ℝ≥0) (f : Density) : Density where
  val := Set.indicator {x | passHeight b x} f.val
  measurable := f.measurable.indicator (passHeight_measurable b)
  integrable := f.integrable.indicator (passHeight_measurable b)
  nonneg := indicator_nonneg (fun _ _=>f.nonneg _)
  bound := fun x hx => by by_cases h : passHeight b x <;> simp [Set.indicator, h, f.bound x hx]

theorem masked_none (f : Density) : (masked none f).val=f.val := by
  funext x; simp [masked,passHeight]

theorem flow_zero (t : ℝ) : flow (fun _=>0) t=0 := by simp [flow,mass]

theorem density_pair_integrable (f g : Density) : Integrable (fun x=>f.val x*g.val x) posVolume := by
  apply Integrable.mono f.integrable (f.measurable.mul g.measurable).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Filter.Eventually.of_forall (fun x hx => by
    simp only [Real.norm_of_nonneg (mul_nonneg (f.nonneg x) (g.nonneg x)),Real.norm_of_nonneg (f.nonneg x)]
    exact mul_le_of_le_one_right (f.nonneg x) (g.bound x hx.le))

theorem mass_mono {f g : ℝ→ℝ} (hf : Integrable f posVolume) (hg : Integrable g posVolume)
    (h : ∀ x≥0, f x≤g x) : mass f≤mass g := by
  exact integral_mono_ae hf hg ((ae_restrict_iff' measurableSet_Ioi).mpr <|
    Filter.Eventually.of_forall (fun x hx=>h x hx.le))

theorem heatPair_comm (f g : ℝ→ℝ) : heatPair f g=heatPair g f := by simp only [heatPair,mul_comm]

theorem split_mask_mass (f : Density) (b : Option ℝ≥0) :
    mass f.val = mass (masked b f).val +
        (match b with | none => 0 | some t => tail f.val t) := by
  cases b with
  | none => change mass f.val=mass (masked none f).val+0; rw [masked_none,add_zero]
  | some a =>
    rw [split_Ioi_integral f.integrable a.coe_nonneg]
    have he : mass (masked (some a) f).val=∫ x in Ioc (0:ℝ) (a:ℝ), f.val x := by
      unfold mass masked
      change (∫ x in Ioi (0:ℝ), (Iic (a:ℝ)).indicator f.val x)=∫ x in Ioc (0:ℝ) (a:ℝ), f.val x
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      rw [show Iic (a:ℝ) ∩ Ioi 0=Ioc 0 (a:ℝ) from by ext x; simp [and_comm]]
    rw [he]
    rfl

end OneExponent.Heat

namespace OneExponent.Heat
open MeasureTheory Set Real Filter
open scoped Topology NNReal ENNReal
set_option maxHeartbeats 850000
abbrev tailVolume (a : ℝ) : Measure ℝ := volume.restrict (Ioi a)

theorem density_tail_integrable (f : Density) {a : ℝ} (ha : 0≤a) :
    Integrable f.val (tailVolume a) :=
  f.integrable.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi ha) le_rfl)

theorem tail_nonneg (f : Density) (a : ℝ) : 0≤tail f.val a := integral_nonneg f.nonneg

theorem tail_contOn (f : Density) : ContinuousOn (tail f.val) (Ici (0:ℝ)) := by
  have hG : Integrable ((Ioi (0:ℝ)).indicator f.val) (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr f.integrable
  have hCont : Continuous (fun a : ℝ => mass f.val - ∫ x in (0:ℝ)..a, (Ioi (0:ℝ)).indicator f.val x) :=
    continuous_const.sub (hG.continuous_primitive 0)
  apply ContinuousOn.congr hCont.continuousOn
  intro a ha
  dsimp only
  rw [intervalIntegral.integral_of_le ha]
  have hInt : (∫ x in Ioc (0:ℝ) a, (Ioi (0:ℝ)).indicator f.val x) =
      ∫ x in Ioc (0:ℝ) a, f.val x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    exact Set.indicator_of_mem hx.1 _
  rw [hInt, split_Ioi_integral f.integrable ha]
  unfold tail
  ring

theorem tail_tendsto_nat_zero (f : Density) :
    Tendsto (fun n : ℕ=>tail f.val n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ=>∫ x in Ioi (n:ℝ), f.val x) atTop
      (𝓝 (∫ x in ⋂ n : ℕ,Ioi (n:ℝ), f.val x)) := by
    apply tendsto_setIntegral_of_antitone (fun n=>measurableSet_Ioi)
    · intro m n hmn
      exact Ioi_subset_Ioi (by exact_mod_cast hmn)
    · exact ⟨0,by simpa using f.integrable⟩
  have he : (⋂ n : ℕ,Ioi (n:ℝ))=∅ := by
    apply eq_empty_of_forall_not_mem
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact (not_lt_of_ge hn.le) (mem_iInter.mp hx n)
  simpa [he] using hh

theorem heatK_shift_dominates {a t s : ℝ} (h : a≤t) :
    exp (a-t)*heatK a s≤heatK t s := by
  unfold heatK
  rw [←mul_div_assoc,←exp_add]
  apply div_le_div_of_nonneg_right (exp_le_exp.mpr _) (by norm_num)
  have hh := abs_add_le (t-a) (a-s)
  rw [abs_of_nonneg (sub_nonneg.mpr h),show (t-a)+(a-s)=t-s by ring] at hh
  linarith

theorem flow_shift_dominates (f : Density) {a t : ℝ} (h : a≤t) :
    exp (a-t)*flow f.val a≤flow f.val t := by
  unfold flow mass
  rw [← integral_const_mul]
  apply integral_mono ((multiply_heatK_integrable f a).const_mul _) (multiply_heatK_integrable f t)
  intro s
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (heatK_shift_dominates (s:=s) h) (f.nonneg s)

theorem incoming_shift_dominates (f : Density) {a t : ℝ} (h : a≤t) :
    exp (a-t)*(incoming f).val a ≤ (incoming f).val t := by
  have hh : exp (a-t)*heatH a=heatH t := by
    unfold heatH
    rw [←mul_div_assoc,←exp_add,show a-t+ -a= -t by ring]
  simp only [incoming,mul_add,hh]
  linarith [flow_shift_dominates f h]

theorem incoming_le_tail (f : Density) {a : ℝ} (ha : 0≤a) :
    (incoming f).val a≤tail (incoming f).val a := by
  have hint : Integrable (fun t=>exp (a-t)*(incoming f).val a) (tailVolume a) := by
    have h : (fun t=>exp (a-t)*(incoming f).val a) =
      (fun t=> (exp (-t))*(exp a*(incoming f).val a)) := by
      funext t; rw [sub_eq_add_neg,exp_add]; ring
    rw [h]
    exact (integrableOn_exp_neg_Ioi a).mul_const _
  have hi : (∫ t in Ioi a, exp (a-t)*(incoming f).val a)=(incoming f).val a := by
    calc
      _ = (∫ t in Ioi a, exp (-t)*(exp a*(incoming f).val a)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _; dsimp only; rw [sub_eq_add_neg,exp_add]; ring
      _ = _ := by rw [integral_mul_const,integral_exp_neg_Ioi,←mul_assoc,←exp_add,
        neg_add_cancel,exp_zero,one_mul]
  rw [← hi]
  exact integral_mono_ae hint (density_tail_integrable (incoming f) ha)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun t ht=>incoming_shift_dominates f ht.le)))

theorem tail_incoming_half (f : Density) : (1/2:ℝ)≤tail (incoming f).val 0 := by
  change _≤mass (incoming f).val
  change _≤mass (fun t=>heatH t+flow f.val t)
  unfold mass
  rw [integral_add (heatH_integrable 0) (flow_integrable f)]
  exact le_add_of_nonneg_right (integral_nonneg (fun _=>flow_nonneg f.nonneg _)) |>.trans_eq
    (by rw [show (∫ x in Ioi (0:ℝ), heatH x)=1/2 from heatH_mass])

theorem choose_tail_product (f g : Density) {uv : ℝ} (h0 : 0<uv) (huv : uv≤1/4) :
    ∃ t : ℝ≥0, tail (incoming f).val t*tail (incoming g).val t=uv := by
  let J (a : ℝ) := tail (incoming f).val a*tail (incoming g).val a
  have hJ : ContinuousOn J (Ici 0) := (tail_contOn _).mul (tail_contOn _)
  have h0' : uv≤J 0 := by
    exact huv.trans (by
      have hp := mul_le_mul (tail_incoming_half f) (tail_incoming_half g) (by norm_num : (0:ℝ)≤1/2)
        (tail_nonneg (incoming f) _)
      norm_num at hp ⊢; exact hp)
  have hInf : Tendsto (fun n : ℕ=>J n) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tail_tendsto_nat_zero (incoming f)).mul (tail_tendsto_nat_zero (incoming g))
  obtain ⟨n,hn⟩ := (tendsto_order.mp hInf).2 uv h0 |>.exists
  have hi := intermediate_value_Icc' (Nat.cast_nonneg n) (hJ.mono (by intro x hx; exact hx.1))
  obtain ⟨t,ht,he⟩ := hi (show uv∈Icc (J n) (J 0) from ⟨hn.le,h0'⟩)
  exact ⟨⟨t,ht.1⟩,he⟩

end OneExponent.Heat

namespace OneExponent.Heat
open MeasureTheory Set Real Filter
open scoped Topology NNReal ENNReal
abbrev Barrier := Option ℝ≥0

def spill (f : Density) : ℝ := mass (flow f.val)

def passCell (b : Barrier) (f : Density) : Density := masked b (incoming f)

def killed (b : Barrier) (f : Density) : ℝ :=
  match b with | none => 0 | some t => tail (incoming f).val t

def leftOut : List Barrier → Density → Density
  | [], f => f
  | b::B, f => leftOut B (passCell b f)

def rightOut : List Barrier → Density
  | [] => noDensity
  | b::B => passCell b (rightOut B)

def completed : List Barrier → Density → ℝ
  | [], _ => 0
  | b::B, f => heatPair heatH (passCell b f).val+completed B (passCell b f)

def billLeft : List Barrier → Density → List ℝ
  | [], _ => []
  | b::B, f => killed b f::billLeft B (passCell b f)

def billRight : List Barrier → List ℝ
  | [] => []
  | b::B => killed b (rightOut B)::billRight B

theorem spill_nonneg (f : Density) : 0≤spill f := integral_nonneg (flow_nonneg f.nonneg)

theorem spill_zero : spill noDensity=0 := by simp [spill,noDensity,flow_zero,mass]

theorem heatH_pair_integrable (f : Density) : Integrable (fun x=>heatH x*f.val x) posVolume := by
  have h : (incoming noDensity).val=heatH := by funext x; simp [incoming,noDensity,flow_zero]
  rw [←h]
  exact density_pair_integrable _ _

theorem flow_as_density (f : Density) : ∃ g : Density, g.val=flow f.val := by
  let g : Density := {
    val := flow f.val
    measurable := flow_measurable f
    integrable := flow_integrable f
    nonneg := flow_nonneg f.nonneg
    bound := fun t h => (flow_le_complement f h).trans (by linarith [heatH_nonneg t])
  }
  exact ⟨g,rfl⟩

theorem pair_flow_integrable (f g : Density) : Integrable (fun x=>flow f.val x*g.val x) posVolume := by
  obtain ⟨g', he⟩ := flow_as_density f
  rw [←he]
  exact density_pair_integrable _ _

theorem pair_incoming (f g : Density) :
    heatPair (incoming f).val g.val=heatPair heatH g.val+heatPair (flow f.val) g.val := by
  simp only [heatPair,mass,incoming,add_mul]
  exact integral_add (heatH_pair_integrable g) (pair_flow_integrable f g)

theorem mask_pair_assoc (f g : Density) (b : Barrier) :
    heatPair f.val (masked b g).val=heatPair g.val (masked b f).val := by
  unfold heatPair mass
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x=>by
    by_cases hx : passHeight b x <;> simp [masked,Set.indicator,hx,mul_comm])

theorem completed_response (B : List Barrier) (f : Density) :
    completed B f = completed B noDensity + heatPair (flow f.val) (rightOut B).val := by
  induction B generalizing f with
  | nil => simp [completed,rightOut,noDensity,heatPair,mass]
  | cons b B IH =>
    have h (g : Density) :
        completed (b::B) g =
          completed B noDensity + heatPair (incoming (rightOut B)).val (passCell b g).val := by
      rw [pair_incoming,flow_reverse,heatPair_comm (rightOut B).val]
      simp only [completed]
      rw [IH]
      ring
    rw [h f,h noDensity]
    change completed B noDensity+heatPair (incoming (rightOut B)).val (masked b (incoming f)).val =
      completed B noDensity+heatPair (incoming (rightOut B)).val (masked b (incoming noDensity)).val+
       heatPair (flow f.val) (masked b (incoming (rightOut B))).val
    rw [mask_pair_assoc (incoming (rightOut B)) (incoming f),
      mask_pair_assoc (incoming (rightOut B)) (incoming noDensity),
      pair_incoming, pair_incoming]
    have hZero : heatPair (flow noDensity.val) (masked b (incoming (rightOut B))).val=0 := by
      simp [heatPair,mass,noDensity,flow_zero]
    rw [hZero]
    ring

theorem completed_entry (b : Barrier) (B : List Barrier) (f : Density) :
    completed (b::B) f =
      completed B noDensity + heatPair (incoming (rightOut B)).val (passCell b f).val := by
  rw [pair_incoming,flow_reverse,heatPair_comm (rightOut B).val]
  simp only [completed]
  rw [completed_response B (passCell b f)]
  ring

theorem completed_right_step (b : Barrier) (B : List Barrier) :
    completed (b::B) noDensity = completed B noDensity + heatPair heatH (rightOut (b::B)).val := by
  have hh : (incoming noDensity).val=heatH := by funext x; simp [incoming,noDensity,flow_zero]
  rw [completed_entry,rightOut]
  simp only [passCell]
  rw [mask_pair_assoc,hh]


theorem completed_append (A B : List Barrier) (f : Density) :
    completed (A++B) f = completed A f + completed B (leftOut A f) := by
  induction A generalizing f with
  | nil => simp [completed,leftOut]
  | cons b A ih =>
    simp only [List.cons_append,completed,leftOut]
    rw [ih]
    ring

theorem cell_conservation (b : Barrier) (f : Density) :
    killed b f + heatPair heatH (passCell b f).val + spill (passCell b f)=1/2+spill f := by
  have hh := split_mask_mass (incoming f) b
  have hI : mass (incoming f).val=1/2+spill f := by
    unfold incoming mass spill
    rw [integral_add (heatH_integrable 0) (flow_integrable f)]
    rw [show (∫ x in Ioi (0:ℝ),heatH x)=1/2 from heatH_mass]
    rfl
  unfold spill at *
  rw [flow_mass]
  change _ = _ at hI
  change mass (incoming f).val = mass (passCell b f).val + killed b f at hh
  linarith

theorem bill_left_conservation (B : List Barrier) (f : Density) :
    (billLeft B f).sum + completed B f + spill (leftOut B f) = (B.length:ℝ)/2 + spill f := by
  induction B generalizing f with
  | nil => simp [billLeft,completed,leftOut]
  | cons b B ih =>
    simp only [billLeft,List.sum_cons,completed,leftOut,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [ih (passCell b f),cell_conservation b f]

theorem bill_right_conservation (B : List Barrier) :
    (billRight B).sum + completed B noDensity + spill (rightOut B) = (B.length:ℝ)/2 := by
  induction B with
  | nil => simp [billRight,completed,rightOut,spill_zero]
  | cons b B ih =>
    simp only [billRight,List.sum_cons,completed_right_step,rightOut,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [cell_conservation b (rightOut B)]

theorem cross_spill_bound (f g : Density) :
    heatPair (flow f.val) g.val ≤ spill f := by
  unfold heatPair spill
  apply mass_mono (pair_flow_integrable f g) (flow_integrable f)
  exact fun x hx => mul_le_of_le_one_right (flow_nonneg f.nonneg x) (g.bound x hx)

theorem cut_payment_lists (A B : List Barrier) :
    (billLeft A noDensity).sum + (billRight B).sum ≤
      ((A++B).length:ℝ)/2 - completed (A++B) noDensity := by
  rw [completed_append,completed_response B (leftOut A noDensity)]
  simp only [List.length_append,Nat.cast_add]
  have h₁ := bill_left_conservation A noDensity
  rw [spill_zero] at h₁
  linarith [bill_right_conservation B,spill_nonneg (rightOut B),
    cross_spill_bound (leftOut A noDensity) (rightOut B)]

end OneExponent.Heat

namespace OneExponent.Heat
open MeasureTheory Set Real Filter
open scoped Topology NNReal ENNReal
set_option maxHeartbeats 1000000

def noHarder (a b : Barrier) : Prop := a=none ∨ a=b

theorem passCell_mono {b₁ b₂ : Barrier} (hb : noHarder b₁ b₂) {f g : Density}
    (h : ∀ s≥0, g.val s≤f.val s) (t : ℝ) :
    (passCell b₂ g).val t ≤ (passCell b₁ f).val t := by
  have hh : (incoming g).val t≤(incoming f).val t := by
    have e := flow_mono (multiply_heatK_integrable g t) (multiply_heatK_integrable f t) h
    change heatH t+flow g.val t≤heatH t+flow f.val t
    linarith
  rcases hb with e | e
  · subst b₁
    change (masked b₂ (incoming g)).val t ≤ (masked none (incoming f)).val t
    rw [masked_none]
    by_cases hP : passHeight b₂ t
    · simpa [passCell,masked,Set.indicator,hP] using hh
    · simp [passCell,masked,Set.indicator,hP,(incoming f).nonneg t]
  · subst b₂
    by_cases hP : passHeight b₁ t <;> simp [passCell,masked,Set.indicator,hP,hh]

theorem completed_mono {A B : List Barrier} (h : List.Forall₂ noHarder A B) {f g : Density}
    (hfg : ∀ s≥0, g.val s≤f.val s) : completed B g ≤ completed A f := by
  induction h generalizing f g with
  | nil => rfl
  | @cons b c A B hbc hAB ih =>
    have hh : (∀ s≥0, (passCell c g).val s ≤ (passCell b f).val s) :=
      fun s _=>passCell_mono hbc hfg s
    have h₁ := ih hh
    have h₂ : heatPair heatH (passCell c g).val≤heatPair heatH (passCell b f).val :=
      mass_mono (heatH_pair_integrable _) (heatH_pair_integrable _) (fun s hs=>
        mul_le_mul_of_nonneg_left (hh s hs) (heatH_nonneg s))
    simpa only [completed] using add_le_add h₂ h₁

theorem pair_first_cut (f g : Density) (a : ℝ≥0) :
    heatPair f.val g.val - heatPair (masked (some a) f).val g.val =
      tail (fun t=>f.val t*g.val t) a := by
  have hI : Integrable (fun t=>f.val t*g.val t) posVolume := density_pair_integrable _ _
  unfold heatPair
  rw [split_Ioi_integral hI a.coe_nonneg]
  have hEq : mass (fun t=>(masked (some a) f).val t*g.val t) =
      (∫ t in Ioc (0:ℝ) (a:ℝ), f.val t*g.val t) := by
    have hh : (fun t=>(masked (some a) f).val t*g.val t) =
        (Iic (a:ℝ)).indicator (fun t=>f.val t*g.val t) := by
      funext t; by_cases ha : t≤(a:ℝ) <;> simp [masked,passHeight,Set.indicator,ha]
    rw [hh]
    unfold mass
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      show Iic (a:ℝ) ∩ Ioi 0=Ioc 0 (a:ℝ) from by ext x; simp [and_comm]]
  rw [hEq]; unfold tail; ring

theorem tail_nonincreasing (f : Density) {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    tail f.val b≤tail f.val a := by
  exact integral_mono_measure
    (Measure.restrict_mono (Ioi_subset_Ioi hab) le_rfl)
    (Filter.Eventually.of_forall f.nonneg)
    (density_tail_integrable f ha)

theorem deletion_tail_cost (f g : Density) (a : ℝ≥0) :
    tail (fun t => (incoming f).val t*(incoming g).val t) a ≤
      tail (incoming f).val a*tail (incoming g).val a := by
  let F := incoming f
  let G := incoming g
  let C := tail G.val a
  have hV : tailVolume a ≤ posVolume :=
    Measure.restrict_mono (Ioi_subset_Ioi a.coe_nonneg) le_rfl
  have hI : Integrable (fun t=>F.val t*G.val t) (tailVolume a) :=
    (density_pair_integrable F G).mono_measure hV
  have hI' : Integrable (fun t=>F.val t*C) (tailVolume a) :=
    (density_tail_integrable F a.coe_nonneg).mul_const C
  change (∫ t, F.val t*G.val t ∂tailVolume a) ≤ (∫ t,F.val t ∂tailVolume a)*C
  calc
    _ ≤ (∫ t, F.val t*C ∂tailVolume a) := by
      apply integral_mono_ae hI hI'
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun t ht => ?_))
      apply mul_le_mul_of_nonneg_left _ (F.nonneg t)
      exact (incoming_le_tail g (a.coe_nonneg.trans ht.le)).trans
        (tail_nonincreasing G a.coe_nonneg ht.le)
    _ = _ := integral_mul_const C F.val

theorem insertion_list_cost (A B : List Barrier) (a : ℝ≥0) :
    completed (A++none::B) noDensity - completed (A++some a::B) noDensity ≤
      tail (incoming (leftOut A noDensity)).val a*tail (incoming (rightOut B)).val a := by
  let f := incoming (leftOut A noDensity)
  let g := incoming (rightOut B)
  calc
    _ = heatPair f.val g.val - heatPair (masked (some a) f).val g.val := by
      rw [completed_append A (none::B) noDensity, completed_append A (some a::B) noDensity,
        completed_entry none B (leftOut A noDensity), completed_entry (some a) B (leftOut A noDensity)]
      change completed A noDensity + (completed B noDensity + heatPair g.val (masked none f).val) -
        (completed A noDensity + (completed B noDensity + heatPair g.val (masked (some a) f).val)) =
          heatPair f.val g.val-heatPair (masked (some a) f).val g.val
      rw [masked_none,heatPair_comm g.val f.val,heatPair_comm g.val (masked (some a) f).val]
      ring
    _ = tail (fun x=>f.val x*g.val x) a := pair_first_cut f g a
    _ ≤ _ := deletion_tail_cost (leftOut A noDensity) (rightOut B) a

theorem bill_left_free (k : ℕ) (f : Density) :
    (billLeft (List.replicate k none) f).sum = 0 := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change 0+(billLeft (List.replicate k none) (passCell none f)).sum=0
    rw [ih,add_zero]

theorem free_potential (k : ℕ) :
    (k:ℝ)/2 - completed (List.replicate k none) noDensity =
      spill (leftOut (List.replicate k none) noDensity) := by
  have h := bill_left_conservation (List.replicate k none) noDensity
  rw [bill_left_free,spill_zero,List.length_replicate] at h
  linarith

theorem leftOut_append (A B : List Barrier) (f : Density) :
    leftOut (A++B) f=leftOut B (leftOut A f) := by
  induction A generalizing f with
  | nil => rfl
  | cons b A ih => simp only [List.cons_append,leftOut,ih]

theorem propagate_exp_resolvent {a t : ℝ} (ha : 0<a) (ha1 : a<1) (ht : 0≤t) :
    heatH t + (1-a^2)*flow (fun s=>exp (-a*s)/(1+a)) t = exp (-a*t)/(1+a) := by
  have hL : flow (fun s=>exp (-a*s)/(1+a)) t=flow (fun s=>exp (-a*s)) t/(1+a) := by
    unfold flow mass
    simp_rw [← mul_div_assoc,integral_div]
  rw [hL,heat_propagate_linear (by linarith : -1<a) ha1 ht,heatH]
  have hD : 1-a^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr ha1) (show 0<1+a by linarith)]
  have hQ : (1-a^2)*(exp (-t)/(2*(1-a)))=(1+a)*exp (-t)/2 := by
    field_simp [show 1-a≠0 by linarith]
    ring
  have hR : (1-a^2)*(exp (-a*t)/(1-a^2))=exp (-a*t) := by
    field_simp
  rw [← mul_div_assoc,mul_sub,hQ,hR]
  field_simp [show 1+a≠0 by linarith]
  ring

theorem free_pointwise (k : ℕ) {a : ℝ} (ha : 0<a) (ha1 : a<1) (t : ℝ) (ht : 0≤t) :
    (leftOut (List.replicate k none) noDensity).val t ≤ exp (-a*t)/((1+a)*(1-a^2)^k) := by
  have hz : 0<1-a^2 := by nlinarith [mul_pos (sub_pos.mpr ha1) (show 0<1+a by linarith)]
  have hz1 : 1-a^2≤1 := by nlinarith
  have hh : 0<1+a := by linarith
  induction k generalizing t with
  | zero =>
    simp only [List.replicate_zero,leftOut,noDensity,pow_zero,mul_one]
    positivity
  | succ k ih =>
    rw [List.replicate_succ',leftOut_append]
    change (passCell none (leftOut (List.replicate k none) noDensity)).val t ≤ _
    unfold passCell
    rw [masked_none]
    change heatH t+flow (leftOut (List.replicate k none) noDensity).val t ≤ _
    have he : Integrable (fun s=>heatK t s*(exp (-a*s)/((1+a)*(1-a^2)^k))) posVolume := by
      simp_rw [← mul_div_assoc]
      exact (heat_propagate_linear_integrable (show -1<a by linarith) ht).div_const _
    have hm := flow_mono (multiply_heatK_integrable (leftOut (List.replicate k none) noDensity) t) he ih
    have eqK : flow (fun s=>exp (-a*s)/((1+a)*(1-a^2)^k)) t =
      flow (fun s=>exp (-a*s)/(1+a)) t/(1-a^2)^k := by
      unfold flow mass
      simp only [← mul_div_assoc, ← div_div, integral_div]
    rw [eqK] at hm
    have hj : (1-a^2)^(k+1)≤1 := pow_le_one₀ hz.le hz1
    have hp := propagate_exp_resolvent ha ha1 ht
    calc
      _ ≤ heatH t + flow (fun s=>exp (-a*s)/(1+a)) t/(1-a^2)^k := by linarith
      _ ≤ (heatH t + (1-a^2)*flow (fun s=>exp (-a*s)/(1+a)) t)/(1-a^2)^(k+1) := by
        apply (le_div_iff₀ (pow_pos hz _)).mpr
        rw [add_mul]
        have heq : (flow (fun s=>exp (-a*s)/(1+a)) t/(1-a^2)^k)*(1-a^2)^(k+1) =
          (1-a^2)*flow (fun s=>exp (-a*s)/(1+a)) t := by
          rw [pow_succ (1-a^2) k,← mul_assoc,div_mul_cancel₀ _ (pow_pos hz k).ne']
          ring
        rw [heq]
        exact add_le_add_right (mul_le_of_le_one_right (heatH_nonneg t) hj) _
      _ = _ := by rw [hp,div_div]

theorem free_spill_bound (k : ℕ) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    spill (leftOut (List.replicate k none) noDensity) ≤
      1/(a*((1+a)*(1-a^2)^k)) := by
  let f := leftOut (List.replicate k none) noDensity
  let d := (1+a)*(1-a^2)^k
  have hN : Integrable (fun t=>exp (-a*t)/d) posVolume :=
    (integrableOn_exp_mul_Ioi (by linarith : -a<0) 0).div_const _
  have hM := mass_mono f.integrable hN (fun t ht=>free_pointwise k ha ha1 t ht)
  have hA : 0≤heatPair heatH f.val := integral_nonneg (fun x=>mul_nonneg (heatH_nonneg _) (f.nonneg _))
  have h : mass (fun t=>exp (-a*t)/d)=1/(a*d) := by
    unfold mass
    rw [integral_div,integral_exp_mul_Ioi (by linarith : -a<0) 0]
    simp only [mul_zero,exp_zero,neg_div_neg_eq]
    rw [div_div]
  rw [h] at hM
  change mass (flow f.val) ≤ _
  rw [flow_mass]
  linarith

theorem free_spill_sqrt {k : ℕ} (hk : 1≤k) :
    spill (leftOut (List.replicate k none) noDensity) ≤ (8/3:ℝ)*sqrt (k:ℝ) := by
  let R := sqrt (k:ℝ)
  have hK : (1:ℝ)≤(k:ℝ) := by exact_mod_cast hk
  have hR : 1≤R := by simpa [R] using Real.sqrt_le_sqrt hK
  have hR2 : R^2=(k:ℝ) := sq_sqrt (by positivity)
  let a := 1/(2*R)
  have ha : 0<a := by dsimp [a]; positivity
  have ha1 : a<1 := by dsimp [a]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hz : 0<1-a^2 := by nlinarith [mul_pos (sub_pos.mpr ha1) (show 0<1+a by linarith)]
  have he : (k:ℝ)*a^2=1/4 := by
    simp only [a, div_pow,one_pow, mul_pow, hR2]
    field_simp [show (k:ℝ)≠0 by linarith]
    ring
  have hb := one_add_mul_sub_le_pow (show (-1:ℝ)≤1-a^2 by linarith) k
  have hb' : (3/4:ℝ)≤(1-a^2)^k := by linarith only [hb,he]
  have hh : 1/(a*((1+a)*(1-a^2)^k)) ≤ (8/3:ℝ)*R := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hm : (1+a)*(1-a^2)^k ≥ 3/4 := by
      exact hb'.trans (le_mul_of_one_le_left (pow_nonneg hz.le _) (by linarith))
    have hr : R*a=1/2 := by
      dsimp [a]
      field_simp [show R≠0 by linarith]
      ring
    calc
      (1:ℝ) ≤ (4/3:ℝ)*((1+a)*(1-a^2)^k) := by linarith
      _ = (8/3:ℝ)*R*(a*((1+a)*(1-a^2)^k)) := by nlinarith only [congrArg (fun v : ℝ=>v*((1+a)*(1-a^2)^k)) hr]
  exact (free_spill_bound k ha ha1).trans hh

end OneExponent.Heat

namespace OneExponent.Heat
open Finset MeasureTheory Set Real
open scoped NNReal
variable {n : ℕ}

def heatPotential (A : Mask n) : ℝ := (n:ℝ)/2-completed (List.ofFn A) noDensity

def atLeft (A : Mask n) (x : Fin n) : Density :=
  leftOut ((List.ofFn A).take x.val) noDensity

def atRight (A : Mask n) (x : Fin n) : Density :=
  rightOut ((List.ofFn A).drop (x.val+1))

def heatBill (A : Mask n) (x : Fin n) (b : Bool) (t : ℝ≥0) : ℝ :=
  killed (some t) (if b then atLeft A x else atRight A x)

theorem heatBill_nonneg (A : Mask n) (x : Fin n) (b : Bool) (t : ℝ≥0) :
    0≤heatBill A x b t := tail_nonneg _ _

theorem left_dependence (A B : Mask n) (x : Fin n) (h : ∀ j, j < x → A j=B j) :
    atLeft A x=atLeft B x := by
  unfold atLeft
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hJ : j<x.val := by simpa using hj
    simp only [List.getElem_take,List.getElem_ofFn]
    exact h ⟨j,hJ.trans x.isLt⟩ hJ

theorem right_dependence (A B : Mask n) (x : Fin n) (h : ∀ j, x < j → A j=B j) :
    atRight A x=atRight B x := by
  unfold atRight
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hJ : x.val+1+j<n := by simp at hj; omega
    simp only [List.getElem_drop,List.getElem_ofFn]
    apply h ⟨x.val+1+j,hJ⟩
    change x.val<x.val+1+j
    omega

theorem heatBill_local (A B : Mask n) (x : Fin n) (b : Bool) (t : ℝ≥0)
    (h : ∀ j, (if b then j < x else x < j) → A j=B j) :
    heatBill A x b t=heatBill B x b t := by
  cases b
  · simp only [Bool.false_eq_true,if_false,heatBill]
    rw [right_dependence A B x h]
  · simp only [if_true,heatBill]
    rw [left_dependence A B x h]

theorem heatPotential_mono {A B : Mask n} (h : onlyDeletes A B) :
    heatPotential A≤heatPotential B := by
  have hh : List.Forall₂ noHarder (List.ofFn A) (List.ofFn B) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp,?_⟩
    intro i h₁ h₂
    simpa only [List.get_ofFn] using h ⟨i,by simpa using h₁⟩
  unfold heatPotential
  linarith [completed_mono hh (f:=noDensity) (g:=noDensity) (fun _ _=>le_rfl)]

theorem billLeft_length (B : List Barrier) (f : Density) :
    (billLeft B f).length=B.length := by
  induction B generalizing f with
  | nil => rfl
  | cons b B ih => simp [billLeft,ih]

theorem billRight_length (B : List Barrier) : (billRight B).length=B.length := by
  induction B with
  | nil => rfl
  | cons b B ih => simp [billRight,ih]

theorem billLeft_get (B : List Barrier) (f : Density) (i : ℕ) (hi : i < B.length) :
    (billLeft B f)[i]'(by simpa only [billLeft_length]) = killed B[i] (leftOut (B.take i) f) := by
  induction B generalizing i f with
  | nil => simp at hi
  | cons b B ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [billLeft,List.getElem_cons_succ,List.take_succ_cons,leftOut] using
        ih (passCell b f) i (by simpa using hi)

theorem billRight_get (B : List Barrier) (i : ℕ) (hi : i < B.length) :
    (billRight B)[i]'(by simpa only [billRight_length]) = killed B[i] (rightOut (B.drop (i+1))) := by
  induction B generalizing i with
  | nil => simp at hi
  | cons b B ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [billRight,List.getElem_cons_succ,List.drop_succ_cons] using
        ih i (by simpa using hi)

def cutIndex (A : Marking n) : ℕ := univ.sup (fun j : Fin n =>
  if (A j).map Prod.fst=some true then j.val+1 else 0)

theorem cutIndex_le (A : Marking n) : cutIndex A≤n := by
  apply Finset.sup_le
  intro j _
  split <;> omega

theorem plus_before_cut (A : Marking n) {i : Fin n} {t : ℝ≥0} (h : A i=some (true,t)) :
    i.val<cutIndex A := by
  have H := Finset.le_sup (s:=univ) (f:=fun j : Fin n =>
    if (A j).map Prod.fst=some true then j.val+1 else 0) (Finset.mem_univ i)
  simpa [cutIndex,h] using H

theorem minus_after_cut (A : Marking n) (hA : Valid A) {i : Fin n} {t : ℝ≥0}
    (h : A i=some (false,t)) : cutIndex A ≤ i.val := by
  apply Finset.sup_le
  intro j _
  cases hJ : A j with
  | none => simp
  | some v =>
    obtain ⟨b,s⟩ := v
    cases b
    · simp
    · simpa [hJ] using (show j.val+1 ≤ i.val from hA j i s t hJ h)

def localCharge (A : Marking n) (x : Fin n) : ℝ :=
  match A x with
  | some (b,t) => heatBill (lowerMask A) x b t
  | none => 0

theorem cut_list_bridge (A : Marking n) (hA : Valid A) :
    List.ofFn (localCharge A) =
      billLeft ((List.ofFn (lowerMask A)).take (cutIndex A)) noDensity ++
      billRight ((List.ofFn (lowerMask A)).drop (cutIndex A)) := by
  let k := cutIndex A
  let L := List.ofFn (lowerMask A)
  have hk : k≤n := cutIndex_le A
  have hL : L.length=n := by simp [L]
  have hTake : (L.take k).length=k := by simp [hL,Nat.min_eq_left hk]
  have hDrop : (L.drop k).length=n-k := by simp [hL]
  change List.ofFn (localCharge A)=billLeft (L.take k) noDensity++billRight (L.drop k)
  apply List.ext_getElem
  · simp [billLeft_length,billRight_length,hTake,hDrop]; omega
  intro j hj hj'
  rw [List.getElem_ofFn]
  let x : Fin n := ⟨j,by simpa using hj⟩
  change localCharge A x = _
  by_cases hJ : j<k
  · have hTb : j < (billLeft (L.take k) noDensity).length := by rwa [billLeft_length,hTake]
    rw [List.getElem_append_left hTb,billLeft_get]
    simp only [List.getElem_take,List.take_take,Nat.min_eq_left hJ.le]
    have hh : L[j]'(by rw [hL]; exact x.isLt)=lowerMask A x := by simp [L,x]
    have hTa : (L.take k)[j]'(by rw [hTake]; exact hJ) = L[j]'(by rw [hL]; exact x.isLt) :=
      List.getElem_take
    rw [hTa,hh]
    change localCharge A x = killed (lowerMask A x) (atLeft (lowerMask A) x)
    cases hM : A x with
    | none => simp [localCharge,lowerMask,hM,killed]
    | some v =>
      obtain ⟨b,t⟩ := v
      cases b
      · exact (not_lt_of_ge (minus_after_cut A hA hM) hJ).elim
      · simp [localCharge,heatBill,lowerMask,hM]
  · have hkJ : k≤j := Nat.le_of_not_gt hJ
    have hTb : (billLeft (L.take k) noDensity).length≤j := by rwa [billLeft_length,hTake]
    rw [List.getElem_append_right hTb]
    simp only [billLeft_length,hTake]
    have hD : j-k < (L.drop k).length := by rw [hDrop]; have hi := x.isLt; dsimp [x] at hi; omega
    rw [billRight_get (L.drop k) (j-k) hD]
    simp only [List.getElem_drop,List.drop_drop]
    have hE₁ : k+(j-k)=j := Nat.add_sub_of_le hkJ
    have hE₂ : k+(j-k+1)=j+1 := by omega
    simp only [hE₁,hE₂]
    have hh : L[j]'(by rw [hL]; exact x.isLt)=lowerMask A x := by simp [L,x]
    trans killed (lowerMask A x) (rightOut (List.drop (j+1) L))
    · cases hM : A x with
      | none => simp [localCharge,lowerMask,hM,killed]
      | some v =>
        obtain ⟨b,t⟩ := v
        cases b
        · simp [localCharge,heatBill,lowerMask,hM,atRight,L,x]
        · exact (hJ (plus_before_cut A hM)).elim
    · exact congrArg (fun b=>killed b (rightOut (List.drop (j+1) L))) hh.symm

theorem heat_cut (A : Marking n) (hA : Valid A) :
    (∑ x, localCharge A x)≤heatPotential (lowerMask A) := by
  have H := cut_payment_lists ((List.ofFn (lowerMask A)).take (cutIndex A))
    ((List.ofFn (lowerMask A)).drop (cutIndex A))
  rw [List.take_append_drop,List.length_ofFn,← List.sum_append,← cut_list_bridge A hA,List.sum_ofFn] at H
  exact H

theorem ofFn_update (A : Mask n) (x : Fin n) (t : ℝ≥0) :
    List.ofFn (Function.update A x (some t))=(List.ofFn A).set x.val (some t) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    rw [List.getElem_ofFn,List.getElem_set]
    by_cases h : x.val=j
    · subst j
      simp only [if_pos rfl]
      change Function.update A x (some t) x=some t
      exact Function.update_self x _ _
    · have hx : (⟨j,by simpa using hj⟩ : Fin n) ≠ x := fun he=>h (congrArg Fin.val he).symm
      simp only [Function.update_of_ne hx,h,if_false,List.getElem_ofFn]

theorem ofFn_split_column (A : Mask n) (x : Fin n) :
    List.ofFn A=(List.ofFn A).take x.val ++ A x :: (List.ofFn A).drop (x.val+1) := by
  conv_lhs => rw [← List.take_append_drop x.val (List.ofFn A)]
  congr 1
  rw [List.drop_eq_getElem_cons (by simp [x.isLt]),List.getElem_ofFn]

theorem heat_insert (A : Mask n) (x : Fin n) (hx : A x=none) (uv : ℝ)
    (hu : 0<uv) (hv : uv≤1/4) :
    ∃ t : ℝ≥0, heatBill A x true t*heatBill A x false t=uv ∧
      heatPotential (Function.update A x (some t))≤heatPotential A+uv := by
  obtain ⟨t,ht⟩ := choose_tail_product (atLeft A x) (atRight A x) hu hv
  refine ⟨t,ht,?_⟩
  have hi := insertion_list_cost ((List.ofFn A).take x.val) ((List.ofFn A).drop (x.val+1)) t
  have hw : List.ofFn (Function.update A x (some t)) =
    (List.ofFn A).take x.val ++ some t :: (List.ofFn A).drop (x.val+1) := by
    rw [ofFn_update,List.set_eq_take_append_cons_drop,if_pos (by simp [x.isLt])]
  have hf : List.ofFn A=(List.ofFn A).take x.val ++ none :: (List.ofFn A).drop (x.val+1) := by
    simpa only [hx] using ofFn_split_column A x
  rw [← hw,← hf] at hi
  change completed (List.ofFn A) noDensity-completed (List.ofFn (Function.update A x (some t))) noDensity
    ≤ tail (incoming (atLeft A x)).val t*tail (incoming (atRight A x)).val t at hi
  rw [ht] at hi
  unfold heatPotential
  linarith

def kernelGeometry (n : ℕ) : HeatGeometry n where
  pot := heatPotential
  bill := heatBill
  pos := heatBill_nonneg
  localBill := heatBill_local
  erase := fun _ _ h=>heatPotential_mono h
  cut := fun A hA=>by simpa only [localCharge] using heat_cut A hA
  insert := heat_insert

theorem zero_heat_pressure_constant {n : ℕ} (hn : 1≤n) : D 0 n≤4*sqrt (n:ℝ) := by
  apply ciSup_le
  intro w
  have h := Z_zero_le_heat (kernelGeometry n) w
  change Z 0 w ≤ 1+heatPotential (fun _ : Fin n=>none) at h
  unfold heatPotential at h
  rw [List.ofFn_const,free_potential] at h
  have hh := free_spill_sqrt hn
  have hN : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hs : 1≤sqrt (n:ℝ) := by simpa using sqrt_le_sqrt hN
  linarith

end OneExponent.Heat

namespace OneExponent
open Filter Real
open scoped Asymptotics Topology

/-- Through the power/rate lemma for the unchanged zero-pressure function,
the uniform factor from the exponential supersolution can be removed. -/
theorem heat_pressure_zero_sqrt {n : ℕ} (hn : 2 ≤ n) :
    D 0 n ≤ sqrt (n:ℝ) := by
  have hTop : Tendsto (fun i : ℕ=>(1/2:ℝ)+log 4/log i) atTop (𝓝 (1/2)) := by
    simpa using tendsto_const_nhds.add (log_constant_zero (log 4))
  have hdr : d 0 ≤ 1/2 := by
    apply le_of_tendsto_of_tendsto (rate_limit (s:=0) (by norm_num)) hTop
    filter_upwards [eventually_ge_atTop 2] with i hi
    have hi1 : 1 ≤ i := by omega
    have hip : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have h := Heat.zero_heat_pressure_constant hi1
    rw [sqrt_eq_rpow] at h
    have hlog := log_le_log (D_pos (s:=0) (by norm_num) hi1) h
    rw [log_mul (by norm_num) (rpow_pos_of_pos hip _).ne',log_rpow hip] at hlog
    unfold rate
    rw [div_le_iff₀ (alphabet_log_pos hi),add_mul,div_mul_cancel₀ _ (alphabet_log_pos hi).ne']
    linarith
  have hRate := (rate_le_d (s:=0) (by norm_num) hn).trans hdr
  have hnP : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [rate,div_le_iff₀ (alphabet_log_pos hn)] at hRate
  rw [sqrt_eq_rpow,← log_le_log_iff (D_pos (s:=0) (by norm_num) (by omega : 1 ≤ n))
    (rpow_pos_of_pos hnP _), log_rpow hnP]
  exact hRate

theorem pass_half : Pass (1 / 2) := by
  intro n hn
  rw [← Real.sqrt_eq_rpow]
  exact (D_antitone (by norm_num : -1 ≤ (0:ℝ)) (by norm_num : (0:ℝ) ≤ 1/2) n).trans
    (heat_pressure_zero_sqrt hn)

theorem upper_bound_half : UpperBound (1 / 2) :=
  upper_transfer_from_pass (by constructor <;> norm_num) pass_half

theorem heat_exponent_half : g_of_s_real (1 / 2) = 3 / 5 := by
  norm_num [g_of_s_real]

theorem heat_pressure_half_sqrt {n : ℕ} (hn : 2 ≤ n) :
    D (1/2) n ≤ sqrt (n:ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact pass_half n hn

theorem binary_three_fifths_eventual :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ T : ℕ in atTop,
      V T ≤ C*(T:ℝ)^(3/5:ℝ)*(L T)^(7/5:ℝ) := by
  simpa only [UpperBound, heat_exponent_half, show (2:ℝ)-3/5=7/5 by norm_num]
    using upper_bound_half

theorem heat_star_le_half : sStar ≤ 1/2 :=
  (pass_iff (s:=(1/2:ℝ)) (by norm_num)).mp pass_half

theorem heat_binary_exponent_cap : g_of_s_real sStar ≤ 3/5 := by
  rw [g_of_s_real,div_le_iff₀ (by linarith [star_pos])]
  linarith [heat_star_le_half]

theorem binary_vs_ternary_separation_unconditional :
    (fun T : ℕ => V T) =o[atTop] (fun T : ℕ => Multiclass.F3 T) := by
  apply Multiclass.binary_vs_ternary_separation (upper_transfer_from_pass star_mem star_pass)
  exact heat_binary_exponent_cap.trans (by norm_num)

end OneExponent
