import OneExponent.GaussianAccounting

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian MeasureTheory Real Filter Set Finset
open scoped Topology ENNReal
set_option maxHeartbeats 900000

structure BarrierState (n : ℕ) where
  pivot : Fin n
  T : Gaussian.Threshold n

def trimBarrier {n : ℕ} (z : BarrierState n) (i : Fin n) : BarrierState n :=
  ⟨i,fun j=>if (j < i ∧ j ≤ z.pivot) ∨ (i < j ∧ z.pivot ≤ j) then z.T j else ⊤⟩

def putBarrier {n : ℕ} (z : BarrierState n) (i : Fin n) (t : ℝ) : BarrierState n :=
  ⟨i,Function.update (trimBarrier z i).T i (t : WithTop ℝ)⟩

def erasePivot {n : ℕ} (z : BarrierState n) :=
  Function.update z.T z.pivot ⊤

def onlyErase {n : ℕ} (T U : Gaussian.Threshold n) :=
  ∀ j, T j=U j ∨ T j=⊤

structure PathIngredients (n : ℕ) where
  P : Gaussian.Threshold n → ℝ
  A : Gaussian.Threshold n → Fin n → ℝ → ℝ
  B : Gaussian.Threshold n → Fin n → ℝ → ℝ
  J : Gaussian.Threshold n → Fin n → ℝ → ℝ
  c : ℝ
  C₀ : ℝ
  p : ℝ
  hc : 0<c
  hC : 0≤C₀
  hp : 1/2<p
  hp1 : p≤1
  monoP : ∀ {T U}, onlyErase T U → P T≤P U
  localA : ∀ {T U i t}, (∀ j < i, T j=U j) → A T i t=A U i t
  localB : ∀ {T U i t}, (∀ j, i < j → T j=U j) → B T i t=B U i t
  putP : ∀ {T i} {t : ℝ}, T i=⊤ → P (Function.update T i (t : WithTop ℝ))=P T+J T i t
  posA : ∀ T i t, 0≤A T i t
  posB : ∀ T i t, 0≤B T i t
  start : ∀ T i, 0 < i.val → i.val+1<n → c^2≤A T i 0*B T i 0
  cont : ∀ T i, ContinuousOn (fun t=>A T i t*B T i t) (Ici 0)
  vanish : ∀ T i, Tendsto (fun t=>A T i t*B T i t) atTop (𝓝 0)
  estimate : ∀ T i t, T i=⊤ → 0≤t → J T i t≤C₀*(A T i t*B T i t)^p
  cut : ∀ T (i : Fin n), T i=⊤ →
    (∑ j, if j < i then if _h : T j=⊤ then 0 else A T j (WithTop.untopD 0 (T j)) else 0) +
    (∑ j, if i < j then if _h : T j=⊤ then 0 else B T j (WithTop.untopD 0 (T j)) else 0) ≤ P T

variable {n : ℕ}

def leftBill (G : PathIngredients n) (z : BarrierState n) (j : Fin n) : ℝ :=
  if j ≤ z.pivot ∧ z.T j≠⊤ then G.A z.T j (WithTop.untopD 0 (z.T j)) else 0

def rightBill (G : PathIngredients n) (z : BarrierState n) (j : Fin n) : ℝ :=
  if z.pivot ≤ j ∧ z.T j≠⊤ then G.B z.T j (WithTop.untopD 0 (z.T j)) else 0

theorem trimBarrier_onlyErase (z : BarrierState n) (i : Fin n) :
    onlyErase (trimBarrier z i).T z.T := by
  intro j; simp only [trimBarrier]
  split_ifs <;> simp

theorem trimBarrier_free (z : BarrierState n) (i : Fin n) :
    (trimBarrier z i).T i=⊤ := by simp [trimBarrier]

theorem trim_left_bill (G : PathIngredients n) (z : BarrierState n) (i j : Fin n) :
    leftBill G (trimBarrier z i) j=(if j < i then leftBill G z j else 0) := by
  by_cases hji : j < i
  · by_cases hjz : j ≤ z.pivot
    · have ht : (trimBarrier z i).T j=z.T j := by simp [trimBarrier,hji,hjz]
      have hSide : ∀ k, k < j → (trimBarrier z i).T k=z.T k := by
        intro k hkj; simp [trimBarrier,hkj.trans hji,hkj.le.trans hjz]
      simp only [leftBill,show (trimBarrier z i).pivot=i from rfl,ht,hji,hji.le,hjz,true_and,if_true]
      rw [G.localA hSide]
    · have ht : (trimBarrier z i).T j=⊤ := by simp [trimBarrier,hji,hjz,not_lt_of_ge hji.le]
      simp [leftBill,hji,hjz,ht]
  · rcases (le_of_not_gt hji).eq_or_lt with he | he
    · subst j; simp [leftBill,trimBarrier]
    · simp [leftBill,hji,show (trimBarrier z i).pivot=i from rfl,not_le_of_gt he]

theorem trim_right_bill (G : PathIngredients n) (z : BarrierState n) (i j : Fin n) :
    rightBill G (trimBarrier z i) j=(if i < j then rightBill G z j else 0) := by
  by_cases hij : i < j
  · by_cases hjz : z.pivot ≤ j
    · have ht : (trimBarrier z i).T j=z.T j := by simp [trimBarrier,hij,hjz]
      have hSide : ∀ k, j<k → (trimBarrier z i).T k=z.T k := by
        intro k hjk; simp [trimBarrier,hij.trans hjk,hjz.trans hjk.le]
      simp only [rightBill,show (trimBarrier z i).pivot=i from rfl,ht,hij,hij.le,hjz,true_and,if_true]
      rw [G.localB hSide]
    · have ht : (trimBarrier z i).T j=⊤ := by simp [trimBarrier,hij,hjz,not_lt_of_ge hij.le]
      simp [rightBill,hij,hjz,ht]
  · rcases (le_of_not_gt hij).eq_or_lt with he | he
    · subst j; simp [rightBill,trimBarrier]
    · simp [rightBill,hij,show (trimBarrier z i).pivot=i from rfl,not_le_of_gt he]

theorem put_left_bill (G : PathIngredients n) (z : BarrierState n) (i j : Fin n) (t : ℝ) :
    leftBill G (putBarrier z i t) j=leftBill G (trimBarrier z i) j+
       (if j=i then G.A (trimBarrier z i).T i t else 0) := by
  by_cases he : j=i
  · subst j
    have hi : ∀ k, k < i → (putBarrier z i t).T k=(trimBarrier z i).T k := by
      intro k hk; simp [putBarrier,hk.ne]
    simp only [leftBill,putBarrier,Function.update_self,WithTop.coe_ne_top,
      WithTop.untopD_coe,and_true,le_refl,if_true,trimBarrier_free,ne_eq,not_true_eq_false,and_false,if_false,zero_add]
    exact G.localA hi
  · by_cases hji : j < i
    · have ht : (putBarrier z i t).T j=(trimBarrier z i).T j := by simp [putBarrier,he]
      have hSide : ∀ k, k < j → (putBarrier z i t).T k=(trimBarrier z i).T k := by
        intro k hk; simp [putBarrier,(hk.trans hji).ne]
      simp only [leftBill,show (putBarrier z i t).pivot=i from rfl,show (trimBarrier z i).pivot=i from rfl,
        ht,hji.le,true_and,he,if_false,add_zero]
      rw [G.localA hSide]
    · have hn : ¬j ≤ i := fun h=>hji (lt_of_le_of_ne h he)
      simp [leftBill,putBarrier,trimBarrier,hn,he]

theorem put_right_bill (G : PathIngredients n) (z : BarrierState n) (i j : Fin n) (t : ℝ) :
    rightBill G (putBarrier z i t) j=rightBill G (trimBarrier z i) j+
       (if j=i then G.B (trimBarrier z i).T i t else 0) := by
  by_cases he : j=i
  · subst j
    have hi : ∀ k, i<k → (putBarrier z i t).T k=(trimBarrier z i).T k := by
      intro k hk; simp [putBarrier,hk.ne']
    simp only [rightBill,putBarrier,Function.update_self,WithTop.coe_ne_top,
      WithTop.untopD_coe,and_true,le_refl,if_true,trimBarrier_free,ne_eq,not_true_eq_false,and_false,if_false,zero_add]
    exact G.localB hi
  · by_cases hij : i < j
    · have ht : (putBarrier z i t).T j=(trimBarrier z i).T j := by simp [putBarrier,he]
      have hSide : ∀ k, j<k → (putBarrier z i t).T k=(trimBarrier z i).T k := by
        intro k hk; simp [putBarrier,(hij.trans hk).ne']
      simp only [rightBill,show (putBarrier z i t).pivot=i from rfl,show (trimBarrier z i).pivot=i from rfl,
        ht,hij.le,true_and,he,if_false,add_zero]
      rw [G.localB hSide]
    · have hn : ¬i ≤ j := fun h=>hij (lt_of_le_of_ne h (Ne.symm he))
      simp [rightBill,putBarrier,trimBarrier,hn,he]

def waivePending (G : PathIngredients n) (z : BarrierState n) :=
  leftBill G z z.pivot+rightBill G z z.pivot

theorem terminal_barrier (G : PathIngredients n) (z : BarrierState n) :
    (∑ j,(leftBill G z j+rightBill G z j))-waivePending G z≤G.P z.T := by
  let T := erasePivot z
  have hT : T z.pivot=⊤ := by simp [T,erasePivot]
  have hCut := G.cut T z.pivot hT
  have hOnly : onlyErase T z.T := by
    intro j
    by_cases h : j=z.pivot <;> simp [T,erasePivot,h]
  have hL (j : Fin n) :
      leftBill G z j = (if j=z.pivot then leftBill G z z.pivot else 0) +
        (if j < z.pivot then if h : T j=⊤ then 0 else G.A T j (WithTop.untopD 0 (T j)) else 0) := by
    by_cases hp : j=z.pivot
    · subst j; simp
    · by_cases hb : j < z.pivot
      · have hEq : T j=z.T j := by simp [T,erasePivot,hp]
        have hs : ∀ k, k < j → T k=z.T k := by intro k hk; simp [T,erasePivot,(hk.trans hb).ne]
        simp only [hp,if_false,zero_add,hb,if_true,hEq,leftBill,hb.le,true_and]
        rw [G.localA hs]
        split_ifs <;> tauto
      · have hh : ¬j ≤ z.pivot := fun hl=>hb (lt_of_le_of_ne hl hp)
        simp [leftBill,hp,hb,hh]
  have hR (j : Fin n) :
      rightBill G z j = (if j=z.pivot then rightBill G z z.pivot else 0) +
        (if z.pivot < j then if h : T j=⊤ then 0 else G.B T j (WithTop.untopD 0 (T j)) else 0) := by
    by_cases hp : j=z.pivot
    · subst j; simp
    · by_cases hb : z.pivot < j
      · have hEq : T j=z.T j := by simp [T,erasePivot,hp]
        have hs : ∀ k, j<k → T k=z.T k := by intro k hk; simp [T,erasePivot,(hb.trans hk).ne']
        simp only [hp,if_false,zero_add,hb,if_true,hEq,rightBill,hb.le,true_and]
        rw [G.localB hs]
        split_ifs <;> tauto
      · have hh : ¬z.pivot ≤ j := fun hl=>hb (lt_of_le_of_ne hl (Ne.symm hp))
        simp [rightBill,hp,hb,hh]
  have hLsum := Finset.sum_congr (s₁:=univ) rfl (fun j _=>hL j)
  have hRsum := Finset.sum_congr (s₁:=univ) rfl (fun j _=>hR j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hLsum hRsum
  rw [Finset.sum_add_distrib,hLsum,hRsum]
  unfold waivePending
  exact (show _ ≤ G.P T by linarith only [hCut]).trans (G.monoP hOnly)

def PathIngredients.toAuxiliary (G : PathIngredients n) (hn : 0<n) :
    Gaussian.AuxiliaryPathLaw n where
  State := BarrierState n
  empty := ⟨⟨0,hn⟩,fun _=>⊤⟩
  c := G.c
  C₀ := G.C₀
  p := G.p
  hc := G.hc
  hC₀ := G.hC
  hp := G.hp
  hp1 := G.hp1
  P := fun z=>G.P z.T
  left := leftBill G
  right := rightBill G
  waive := waivePending G
  empty_left := by intro j; simp [leftBill]
  empty_right := by intro j; simp [rightBill]
  empty_waive := by simp [waivePending,leftBill,rightBill]
  terminal := terminal_barrier G
  trim := trimBarrier
  trim_P := fun z i=>G.monoP (trimBarrier_onlyErase z i)
  trim_left := trim_left_bill G
  trim_right := trim_right_bill G
  trim_waive := by intro z i; simp [waivePending,leftBill,rightBill,trimBarrier]
  A := fun z i t=>G.A (trimBarrier z i).T i t
  B := fun z i t=>G.B (trimBarrier z i).T i t
  J := fun z i t=>G.J (trimBarrier z i).T i t
  put := putBarrier
  put_left := fun z i t j=>put_left_bill G z i j t
  put_right := fun z i t j=>put_right_bill G z i j t
  put_waive := by
    intro z i t
    change leftBill G (putBarrier z i t) i+rightBill G (putBarrier z i t) i=_
    rw [put_left_bill,put_right_bill,trim_left_bill,trim_right_bill]
    simp
  put_P := fun z i t=>G.putP (trimBarrier_free z i)
  Apos := fun z i t=>G.posA _ i t
  Bpos := fun z i t=>G.posB _ i t
  start := fun z i=>G.start _ i
  cont := fun z i=>G.cont _ i
  vanish := fun z i=>G.vanish _ i
  estimate := fun z i t=>G.estimate _ i t (trimBarrier_free z i)

theorem gaussian_of_ingredients_target
    {p c₁ C₁ K : ℝ} (hp : 1/2<p) (hq : critical p≤1+sG_hi/2)
    (hc : 0<c₁) (hC : 0≤C₁) (hK : 0≤K)
    (F : ∀ n, 3≤n → PathIngredients n)
    (hF : ∀ n hn, (F n hn).p=p ∧ c₁≤(F n hn).c ∧ (F n hn).C₀≤C₁ ∧
      (F n hn).P (fun _=>⊤)≤K*(n:ℝ)^(1/2-εG)*sqrt (log (2*(n:ℝ)))) :
    Pass sG_hi :=
  family_pass_slack hp hq hc hC hK
    (fun n hn=>(F n hn).toAuxiliary (by omega)) (fun n hn=>hF n hn)

end OneExponent.GaussianSec3
