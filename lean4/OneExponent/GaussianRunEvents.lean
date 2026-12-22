import OneExponent.GaussianEventTails

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian MeasureTheory Real Filter Set Finset
open scoped Topology ENNReal
set_option maxHeartbeats 1000000

theorem run_exists_at {n : ℕ} (Y : Fin n→ℝ) (i : Fin n) (hi : 0<Y i) :
    ∃ r : Gaussian.Interval n, Gaussian.IsRun Y r ∧ Gaussian.inside r i := by
  let L := (Finset.univ : Finset (Fin n)).filter (fun j=>j ≤ i ∧ ∀ k, j≤k → k ≤ i → 0<Y k)
  let R := (Finset.univ : Finset (Fin n)).filter (fun j=>i ≤ j ∧ ∀ k, i≤k → k ≤ j → 0<Y k)
  have hL : i∈L := by
    apply Finset.mem_filter.mpr
    exact ⟨mem_univ _,le_rfl,fun k hk hk'=>by rw [le_antisymm hk' hk]; exact hi⟩
  have hR : i∈R := by
    apply Finset.mem_filter.mpr
    exact ⟨mem_univ _,le_rfl,fun k hk hk'=>by rw [le_antisymm hk' hk]; exact hi⟩
  let l := L.min' ⟨i,hL⟩
  let r := R.max' ⟨i,hR⟩
  have hl : l∈L := Finset.min'_mem _ _
  have hr : r∈R := Finset.max'_mem _ _
  obtain ⟨hli,hLP⟩ := (Finset.mem_filter.mp hl).2
  obtain ⟨hir,hRP⟩ := (Finset.mem_filter.mp hr).2
  refine ⟨⟨l,r⟩,⟨hli.trans hir,?_ ,?_ ,?_⟩,hli,hir⟩
  · intro k hk
    exact (le_total k i).elim (fun h=>hLP k hk.1 h) (fun h=>hRP k h hk.2)
  · intro j hj
    change j.val+1=l.val at hj
    apply le_of_not_gt
    intro hj0
    have hjl : j<l := by change j.val<l.val; omega
    have hLj : j∈L := by
      apply Finset.mem_filter.mpr
      refine ⟨mem_univ _,hjl.le.trans hli,fun k hk hki=>?_⟩
      by_cases he : k=j
      · simpa only [he] using hj0
      · have hlk : l≤k := by
          change l.val≤k.val
          have hnat : j.val < k.val := Fin.lt_iff_val_lt_val.mp (lt_of_le_of_ne hk (Ne.symm he))
          omega
        exact hLP k hlk hki
    exact (not_lt_of_ge (Finset.min'_le L j hLj)) hjl
  · intro j hj
    change r.val+1=j.val at hj
    apply le_of_not_gt
    intro hj0
    have hrj : r < j := by change r.val < j.val; omega
    have hRj : j∈R := by
      apply Finset.mem_filter.mpr
      refine ⟨mem_univ _,hir.trans hrj.le,fun k hik hk=>?_⟩
      by_cases he : k=j
      · simpa only [he] using hj0
      · have hkr : k≤r := by
          change k.val≤r.val
          have hnat : k.val < j.val := Fin.lt_iff_val_lt_val.mp (lt_of_le_of_ne hk he)
          omega
        exact hRP k hik hkr
    exact (not_lt_of_ge (Finset.le_max' R j hRj)) hrj

theorem false_outside_run_left {m : ℕ} {Y : Fin m→ℝ} {I : Gaussian.Interval m}
    (hI : Gaussian.IsRun Y I) {j i : Fin m} (hi : Gaussian.inside I i) (hj : j < i)
    (hj0 : Y j≤0) (hP : ∀ k, j<k → k < i → 0<Y k) : j.val+1=I.1.val := by
  have hJ : j<I.1 := by
    by_contra! h
    exact (not_lt_of_ge hj0) (hI.2.1 j ⟨h,hj.le.trans hi.2⟩)
  have hjv : j.val<I.1.val := hJ
  have hil : I.1.val ≤ i.val := hi.1
  by_contra! hne
  have hb : I.1.val-1<m := by have := I.1.isLt; omega
  let l : Fin m := ⟨I.1.val-1,hb⟩
  have hl : l.val+1=I.1.val := by dsimp [l]; omega
  have hjl : j<l := by change j.val<I.1.val-1; omega
  have hli : l < i := by change I.1.val-1 < i.val; omega
  exact (not_lt_of_ge (hI.2.2.1 l hl)) (hP l hjl hli)

theorem false_outside_run_right {m : ℕ} {Y : Fin m→ℝ} {I : Gaussian.Interval m}
    (hI : Gaussian.IsRun Y I) {j i : Fin m} (hi : Gaussian.inside I i) (hj : i < j)
    (hj0 : Y j≤0) (hP : ∀ k, i<k → k < j → 0<Y k) : I.2.val+1=j.val := by
  have hJ : I.2 < j := by
    by_contra! h
    exact (not_lt_of_ge hj0) (hI.2.1 j ⟨hi.1.trans hj.le,h⟩)
  have hjv : I.2.val < j.val := hJ
  have hil : i.val≤I.2.val := hi.2
  by_contra! hne
  have hb : I.2.val+1<m := by have := j.isLt; omega
  let l : Fin m := ⟨I.2.val+1,hb⟩
  have hlj : l < j := by change I.2.val+1 < j.val; omega
  have hil' : i<l := by change i.val<I.2.val+1; omega
  exact (not_lt_of_ge (hI.2.2.2 l rfl)) (hP l hil' hlj)

def pathY {n : ℕ} (x : Fin n→ℝ) (w : ℝ) (j : Fin (n+1)) := w+partialSum n j.val x

theorem centered_at_height {n : ℕ} (x : Fin n→ℝ) (w : ℝ) (i j : Fin (n+1)) :
    centeredHeight x i j (pathY x w i)=pathY x w j := by unfold centeredHeight pathY; ring

theorem leftEvent_iff_EL {n : ℕ} (T : Threshold (n+1)) (x : Fin n→ℝ) (w : ℝ)
    {I : Gaussian.Interval (n+1)} {i : Fin (n+1)}
    (hI : IsRun (pathY x w) I) (hi : inside I i) (hf : T i=⊤) :
    x∈leftEvent T i (pathY x w i) ↔ EL (pathY x w) T I i := by
  unfold leftEvent
  simp only [Set.mem_setOf_eq,centered_at_height]
  constructor
  · rintro ⟨j,hji,h0,h⟩
    have ha := false_outside_run_left hI hi hji h0 (fun k hj hk=>(h k hj hk).1)
    refine ⟨by unfold leftClosed; omega,fun k hk hki=>?_⟩
    rcases hki.eq_or_lt with rfl | hk'
    · simp [blocks,hf]
    · have hjk : j<k := by
        change j.val<k.val
        have hv : I.1.val≤k.val := hk.1
        omega
      change ¬T k≤(pathY x w k : WithTop ℝ)
      exact not_le_of_gt (h k hjk hk').2
  · rintro ⟨hL,hc⟩
    let j : Fin (n+1) := ⟨I.1.val-1,by have := I.1.isLt; omega⟩
    have hz : 0<I.1.val := hL
    have hjv : j.val+1=I.1.val := by dsimp [j]; omega
    have hI₁ : I.1.val ≤ i.val := hi.1
    have hj' : j < i := by change j.val < i.val; omega
    refine ⟨j,hj',hI.2.2.1 j hjv,fun k hjk hki=>?_⟩
    have hk : inside I k := by
      exact ⟨by change I.1.val≤k.val; have h := Fin.lt_iff_val_lt_val.mp hjk; omega,hki.le.trans hi.2⟩
    exact ⟨hI.2.1 k hk,lt_of_not_ge (hc k hk hki.le)⟩

theorem rightEvent_iff_ER {n : ℕ} (T : Threshold (n+1)) (x : Fin n→ℝ) (w : ℝ)
    {I : Gaussian.Interval (n+1)} {i : Fin (n+1)}
    (hI : IsRun (pathY x w) I) (hi : inside I i) (hf : T i=⊤) :
    x∈rightEvent T i (pathY x w i) ↔ ER (pathY x w) T I i := by
  unfold rightEvent
  simp only [Set.mem_setOf_eq,centered_at_height]
  constructor
  · rintro ⟨j,hji,h0,h⟩
    have ha := false_outside_run_right hI hi hji h0 (fun k hk hj=>(h k hk hj).1)
    refine ⟨by unfold rightClosed; have := j.isLt; omega,fun k hk hik=>?_⟩
    rcases hik.eq_or_lt with rfl | hik'
    · simp [blocks,hf]
    · have hkj : k < j := by
        change k.val < j.val
        have hv : k.val≤I.2.val := hk.2
        omega
      change ¬T k≤(pathY x w k : WithTop ℝ)
      exact not_le_of_gt (h k hik' hkj).2
  · rintro ⟨hR,hc⟩
    let j : Fin (n+1) := ⟨I.2.val+1,hR⟩
    have hI₂ : i.val≤I.2.val := hi.2
    have hj' : i < j := by change i.val<I.2.val+1; omega
    refine ⟨j,hj',hI.2.2.2 j rfl,fun k hik hkj=>?_⟩
    have hk : inside I k := by
      exact ⟨hi.1.trans hik.le,by change k.val≤I.2.val; have h : k.val<I.2.val+1 := hkj; omega⟩
    exact ⟨hI.2.1 k hk,lt_of_not_ge (hc k hk hik.le)⟩

end OneExponent.GaussianSec3
