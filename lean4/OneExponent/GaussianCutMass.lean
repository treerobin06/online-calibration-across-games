import OneExponent.GaussianCountLift

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Topology ENNReal Classical
set_option maxHeartbeats 1300000

theorem firstAt_unique {m : ℕ} {Y : Fin m→ℝ} {T : Threshold m} {r : Gaussian.Interval m}
    {i j : Fin m} (hi : firstAt Y T r i) (hj : firstAt Y T r j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hj.2.2.2 i hi.2.1 h hi.2.2.1)
  · exact h
  · exact False.elim (hi.2.2.2 j hj.2.1 h hj.2.2.1)

theorem lastAt_unique {m : ℕ} {Y : Fin m→ℝ} {T : Threshold m} {r : Gaussian.Interval m}
    {i j : Fin m} (hi : lastAt Y T r i) (hj : lastAt Y T r j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hi.2.2.2 j hj.2.1 h hj.2.2.1)
  · exact h
  · exact False.elim (hj.2.2.2 i hi.2.1 h hi.2.2.1)

theorem indicator_exists_unique_sum {α : Type*} [Fintype α]
    (P : α→Prop) [DecidablePred P] (hP : ∀ a b,P a→P b→a=b) :
    (if ∃ a,P a then (1:ℝ) else 0)=∑ a, if P a then 1 else 0 := by
  classical
  by_cases h : ∃ a,P a
  · rw [if_pos h]
    obtain ⟨a,ha⟩ := h
    rw [Finset.sum_eq_single a]
    · simp [ha]
    · intro b _ hb
      have hB : ¬P b := fun h=>hb (hP b a h ha)
      simp [hB]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have ha : ¬P a := fun ha=>h ⟨a,ha⟩
    simp [ha]

theorem plusBill_expand {m : ℕ} (Y : Fin m→ℝ) (T : Threshold m) (sg : Fin m→Bool) :
    (cnt Y (plusBill Y T sg):ℝ)=∑ i, if sg i=true then (cnt Y (fun r=>firstAt Y T r i):ℝ) else 0 := by
  simp_rw [count_real_expand]
  have hE (r : Gaussian.Interval m) :
      (IsRun Y r ∧ plusBill Y T sg r) ↔ ∃ i, IsRun Y r ∧ sg i=true ∧ firstAt Y T r i := by
    constructor
    · rintro ⟨hr,hL,i,hi,hb,hs,hC⟩
      exact ⟨i,hr,hs,hL,hi,hb,hC⟩
    · rintro ⟨i,hr,hs,hL,hi,hb,hC⟩
      exact ⟨hr,hL,i,hi,hb,hs,hC⟩
  have hSum :
      (∑ r : Gaussian.Interval m, if IsRun Y r ∧ plusBill Y T sg r then (1:ℝ) else 0) =
      ∑ r : Gaussian.Interval m, ∑ i, if IsRun Y r ∧ sg i=true ∧ firstAt Y T r i then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    have hB := indicator_exists_unique_sum (fun i=>IsRun Y r ∧ sg i=true ∧ firstAt Y T r i)
      (fun i j hi hj=>firstAt_unique hi.2.2 hj.2.2)
    exact (if_congr (hE r) rfl rfl).trans hB
  rw [hSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : sg i=true
  · simp [h]
  · simp [h]

theorem minusBill_expand {m : ℕ} (Y : Fin m→ℝ) (T : Threshold m) (sg : Fin m→Bool) :
    (cnt Y (minusBill Y T sg):ℝ)=∑ i, if sg i=false then (cnt Y (fun r=>lastAt Y T r i):ℝ) else 0 := by
  simp_rw [count_real_expand]
  have hE (r : Gaussian.Interval m) :
      (IsRun Y r ∧ minusBill Y T sg r) ↔ ∃ i, IsRun Y r ∧ sg i=false ∧ lastAt Y T r i := by
    constructor
    · rintro ⟨hr,hL,i,hi,hb,hs,hC⟩
      exact ⟨i,hr,hs,hL,hi,hb,hC⟩
    · rintro ⟨i,hr,hs,hL,hi,hb,hC⟩
      exact ⟨hr,hL,i,hi,hb,hs,hC⟩
  have hSum :
      (∑ r : Gaussian.Interval m, if IsRun Y r ∧ minusBill Y T sg r then (1:ℝ) else 0) =
      ∑ r : Gaussian.Interval m, ∑ i, if IsRun Y r ∧ sg i=false ∧ lastAt Y T r i then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    have hB := indicator_exists_unique_sum (fun i=>IsRun Y r ∧ sg i=false ∧ lastAt Y T r i)
      (fun i j hi hj=>lastAt_unique hi.2.2 hj.2.2)
    exact (if_congr (hE r) rfl rfl).trans hB
  rw [hSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : sg i=false
  · simp [h]
  · simp [h]

def firstFn {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) (q : (Fin n→ℝ)×ℝ) : ℝ :=
  cnt (pathY q.1 q.2) (fun r=>firstAt (pathY q.1 q.2) T r i)

def lastFn {n : ℕ} (T : Threshold (n+1)) (i : Fin (n+1)) (q : (Fin n→ℝ)×ℝ) : ℝ :=
  cnt (pathY q.1 q.2) (fun r=>lastAt (pathY q.1 q.2) T r i)

theorem update_erase_real {m : ℕ} (T : Threshold m) (i : Fin m) (hi : T i≠⊤) :
    Function.update (Gaussian.erase T i) i ((WithTop.untopD (0:ℝ) (T i) : ℝ) : WithTop ℝ)=T := by
  funext j
  by_cases h : j=i
  · subst j
    rw [Function.update_self]
    cases ht : T i with
    | top => contradiction
    | coe t => simp [ht]
  · simp [Gaussian.erase,h]

theorem firstFn_mass {n : ℕ} {e : ℝ} (he : 0≤e) (T : Threshold (n+1)) (i : Fin (n+1)) :
    Integrable (firstFn T i) (pathMeasure he) ∧
      (∫ q,firstFn T i q ∂pathMeasure he)=if T i=⊤ then 0 else APath he T i (WithTop.untopD 0 (T i)) := by
  by_cases hi : T i=⊤
  · have hF : firstFn T i = fun _=>0 := by
      funext q
      unfold firstFn cnt
      have hP (r : Gaussian.Interval (n+1)) : ¬firstAt (pathY q.1 q.2) T r i := by
        intro h; have hh := h.2.2.1; simp [blocks,hi] at hh
      simp [hP]
    rw [hF,if_pos hi]
    simp
  · rw [if_neg hi]
    let U := Gaussian.erase T i
    let t := WithTop.untopD 0 (T i)
    have hUpdate : Function.update U i (t : WithTop ℝ)=T := update_erase_real T i hi
    have hFree : U i=⊤ := Function.update_self i ⊤ T
    have hEq : firstFn T i = eventFn (liftedTail (leftFamily U i) i t) := by
      funext q
      nth_rw 1 [←hUpdate]
      exact first_run_event U i t hFree q
    have hSide : ∀ j < i,U j=T j := fun j hj=>by simp [U,Gaussian.erase,hj.ne]
    obtain ⟨_,hI,hA⟩ := left_lift he U i t
    rw [hEq]
    exact ⟨hI,hA.trans (APath_local he hSide)⟩

theorem lastFn_mass {n : ℕ} {e : ℝ} (he : 0≤e) (T : Threshold (n+1)) (i : Fin (n+1)) :
    Integrable (lastFn T i) (pathMeasure he) ∧
      (∫ q,lastFn T i q ∂pathMeasure he)=if T i=⊤ then 0 else BPath he T i (WithTop.untopD 0 (T i)) := by
  by_cases hi : T i=⊤
  · have hF : lastFn T i = fun _=>0 := by
      funext q
      unfold lastFn cnt
      have hP (r : Gaussian.Interval (n+1)) : ¬lastAt (pathY q.1 q.2) T r i := by
        intro h; have hh := h.2.2.1; simp [blocks,hi] at hh
      simp [hP]
    rw [hF,if_pos hi]
    simp
  · rw [if_neg hi]
    let U := Gaussian.erase T i
    let t := WithTop.untopD 0 (T i)
    have hUpdate : Function.update U i (t : WithTop ℝ)=T := update_erase_real T i hi
    have hFree : U i=⊤ := Function.update_self i ⊤ T
    have hEq : lastFn T i = eventFn (liftedTail (rightFamily U i) i t) := by
      funext q
      nth_rw 1 [←hUpdate]
      exact last_run_event U i t hFree q
    have hSide : ∀ j,i < j→U j=T j := fun j hj=>by simp [U,Gaussian.erase,hj.ne']
    obtain ⟨_,hI,hA⟩ := right_lift he U i t
    rw [hEq]
    exact ⟨hI,hA.trans (BPath_local he hSide)⟩

theorem path_cut_payment {n : ℕ} (hn : 1≤n) {e : ℝ} (he : 0≤e) (he' : e<1/2)
    (T : Threshold (n+1)) (i : Fin (n+1)) (hFree : T i=⊤) :
    (∑ j, if j < i then if T j=⊤ then 0 else APath he T j (WithTop.untopD 0 (T j)) else 0) +
    (∑ j, if i < j then if T j=⊤ then 0 else BPath he T j (WithTop.untopD 0 (T j)) else 0) ≤
      pathPotential he T := by
  let sg (j : Fin (n+1)) : Bool := decide (j < i)
  let k := max 1 i.val
  have hk : 1≤k := le_max_left _ _
  have hk' : k≤n := max_le hn (Nat.lt_succ_iff.mp i.isLt)
  have hSep : separates T sg k := by
    intro j hj
    constructor
    · intro h
      have hj' : j < i := of_decide_eq_true h
      have hh : j.val < i.val := hj'
      exact hh.trans_le (le_max_right _ _)
    · intro h
      have hn' : ¬j < i := of_decide_eq_false h
      have hge : i.val ≤ j.val := le_of_not_gt hn'
      have hne : j.val≠i.val := by intro h; exact hj (Fin.ext h ▸ hFree)
      exact max_le (by omega) hge
  let L (q : (Fin n→ℝ)×ℝ) := ∑ j, if j < i then firstFn T j q else 0
  let R (q : (Fin n→ℝ)×ℝ) := ∑ j, if i < j then lastFn T j q else 0
  have hPoint (q : (Fin n→ℝ)×ℝ) :
      CFn T q+L q+R q≤startsFn k q+endsFn k q := by
    have h := pointwise_cut (pathY q.1 q.2) T sg k hSep
    have hh : (CFn T q)+(cnt (pathY q.1 q.2) (plusBill (pathY q.1 q.2) T sg):ℝ)+
        (cnt (pathY q.1 q.2) (minusBill (pathY q.1 q.2) T sg):ℝ)≤startsFn k q+endsFn k q := by
      unfold CFn startsFn endsFn
      exact_mod_cast h
    rw [plusBill_expand,minusBill_expand] at hh
    have hL : (∑ j, if sg j=true then (cnt (pathY q.1 q.2) (fun r=>firstAt (pathY q.1 q.2) T r j):ℝ) else 0)=L q := by
      unfold L
      apply Finset.sum_congr rfl
      intro j _
      simp [sg,firstFn]
    have hR : (∑ j, if sg j=false then (cnt (pathY q.1 q.2) (fun r=>lastAt (pathY q.1 q.2) T r j):ℝ) else 0)=R q := by
      unfold R
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j
        have hZ (r : Gaussian.Interval (n+1)) : ¬lastAt (pathY q.1 q.2) T r i := by
          intro h; have hh := h.2.2.1; simp [blocks,hFree] at hh
        simp [sg,cnt,hZ]
      · rcases lt_or_gt_of_ne hj with hv|hv
        · simp [sg,hv,not_lt_of_ge hv.le]
        · simp [sg,hv,not_lt_of_ge hv.le,lastFn]
    simpa only [hL,hR] using hh
  have hIL (j : Fin (n+1)) : Integrable (fun q=>if j < i then firstFn T j q else 0) (pathMeasure he) := by
    by_cases h : j < i
    · simpa only [if_pos h] using (firstFn_mass he T j).1
    · simpa only [if_neg h] using integrable_zero ((Fin n→ℝ)×ℝ) ℝ (pathMeasure he)
  have hIR (j : Fin (n+1)) : Integrable (fun q=>if i < j then lastFn T j q else 0) (pathMeasure he) := by
    by_cases h : i < j
    · simpa only [if_pos h] using (lastFn_mass he T j).1
    · simpa only [if_neg h] using integrable_zero ((Fin n→ℝ)×ℝ) ℝ (pathMeasure he)
  have iL : Integrable L (pathMeasure he) := integrable_finset_sum _ (fun j _=>hIL j)
  have iR : Integrable R (pathMeasure he) := integrable_finset_sum _ (fun j _=>hIR j)
  have iC := CFn_integrable he he' T
  have h := integral_mono ((iC.add iL).add iR) ((startsFn_integral (n:=n) he he' k).1.add (endsFn_integral he he' k).1) hPoint
  change (∫ q,(CFn T q+L q)+R q ∂pathMeasure he)≤(∫ q,startsFn k q+endsFn k q ∂pathMeasure he) at h
  have hAdd := integral_add (iC.add iL) iR
  simp only [Pi.add_apply] at hAdd
  rw [hAdd,integral_add iC iL,
    integral_add (startsFn_integral (n:=n) he he' k).1 (endsFn_integral he he' k).1,cut_cash he he' hk hk'] at h
  have hLt : (∫ q,L q ∂pathMeasure he)=∑ j, if j < i then if T j=⊤ then 0 else APath he T j (WithTop.untopD 0 (T j)) else 0 := by
    unfold L
    rw [integral_finset_sum _ (fun j _=>hIL j)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < i
    · simpa only [if_pos hj] using (firstFn_mass he T j).2
    · simp only [if_neg hj,integral_zero]
  have hRt : (∫ q,R q ∂pathMeasure he)=∑ j, if i < j then if T j=⊤ then 0 else BPath he T j (WithTop.untopD 0 (T j)) else 0 := by
    unfold R
    rw [integral_finset_sum _ (fun j _=>hIR j)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : i < j
    · simpa only [if_pos hj] using (lastFn_mass he T j).2
    · simp only [if_neg hj,integral_zero]
  rw [hLt,hRt] at h
  unfold pathPotential
  linarith only [h]

end OneExponent.GaussianSec3
