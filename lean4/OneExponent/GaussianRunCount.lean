import OneExponent.GaussianRunEvents

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian MeasureTheory Real Filter Set Finset
open scoped ENNReal Topology Classical
set_option maxHeartbeats 1250000

def startAt {m : ℕ} (Y : Fin m→ℝ) (i : Fin m) :=
  0<Y i ∧ ∃ j : Fin m, j.val+1=i.val ∧ Y j≤0

def endAt {m : ℕ} (Y : Fin m→ℝ) (i : Fin m) :=
  0<Y i ∧ ∃ j : Fin m, i.val+1=j.val ∧ Y j≤0

theorem startAt_run_exists {m : ℕ} {Y : Fin m→ℝ} {i : Fin m} (h : startAt Y i) :
    ∃ r : Gaussian.Interval m, IsRun Y r ∧ r.1=i := by
  obtain ⟨r,hr,hi⟩ := run_exists_at Y i h.1
  refine ⟨r,hr,?_⟩
  obtain ⟨j,hj,h0⟩ := h.2
  apply Fin.ext
  have hji : j < i := by change j.val < i.val; omega
  have hz := false_outside_run_left hr hi hji h0 (fun k hjk hki=>False.elim (by
    have hkj : j.val < k.val := hjk
    have hik : k.val < i.val := hki
    omega))
  omega

theorem endAt_run_exists {m : ℕ} {Y : Fin m→ℝ} {i : Fin m} (h : endAt Y i) :
    ∃ r : Gaussian.Interval m, IsRun Y r ∧ r.2=i := by
  obtain ⟨r,hr,hi⟩ := run_exists_at Y i h.1
  refine ⟨r,hr,?_⟩
  obtain ⟨j,hj,h0⟩ := h.2
  apply Fin.ext
  have hji : i < j := by change i.val < j.val; omega
  have hz := false_outside_run_right hr hi hji h0 (fun k hik hkj=>False.elim (by
    have hi' : i.val < k.val := hik
    have hj' : k.val < j.val := hkj
    omega))
  omega

theorem run_left_startAt {m : ℕ} {Y : Fin m→ℝ} {r : Gaussian.Interval m} (h : IsRun Y r)
    (hl : leftClosed r) : startAt Y r.1 := by
  let j : Fin m := ⟨r.1.val-1,by have := r.1.isLt; omega⟩
  have hp : 0<r.1.val := hl
  have hj : j.val+1=r.1.val := by dsimp [j]; omega
  exact ⟨h.2.1 r.1 ⟨le_rfl,h.1⟩,⟨j,hj,h.2.2.1 j hj⟩⟩

theorem run_right_endAt {m : ℕ} {Y : Fin m→ℝ} {r : Gaussian.Interval m} (h : IsRun Y r)
    (hr : rightClosed r) : endAt Y r.2 := by
  let j : Fin m := ⟨r.2.val+1,hr⟩
  exact ⟨h.2.1 r.2 ⟨h.1,le_rfl⟩,⟨j,rfl,h.2.2.2 j rfl⟩⟩

theorem cnt_expand {m : ℕ} (Y : Fin m→ℝ) (Q : Gaussian.Interval m→Prop) :
    cnt Y Q=∑ r : Gaussian.Interval m, if IsRun Y r ∧ Q r then 1 else 0 := by
  classical
  unfold cnt runs
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp_all

theorem cnt_starts_expand {m : ℕ} (Y : Fin m→ℝ) (k : ℕ) :
    cnt Y (startsLeft k)=∑ i : Fin m, if startAt Y i ∧ i.val < k then 1 else 0 := by
  classical
  rw [cnt_expand,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H : startAt Y i ∧ i.val < k
  · rw [if_pos H]
    obtain ⟨r,hr,hi⟩ := startAt_run_exists H.1
    have hit : IsRun Y (i,r.2) ∧ startsLeft k (i,r.2) := by
      have hEq : (i,r.2)=r := Prod.ext hi.symm rfl
      have hi₀ : 0 < i.val := by obtain ⟨j,hj,_⟩ := H.1.2; omega
      rw [hEq]
      exact ⟨hr,by simpa [startsLeft,leftClosed,hi] using And.intro hi₀ H.2⟩
    rw [Finset.sum_eq_single r.2]
    · simp [hit]
    · intro j _ hj
      have hF : ¬(IsRun Y (i,j) ∧ startsLeft k (i,j)) := by
        rintro ⟨hJ,_⟩
        have hEq := run_unique_at hJ hit.1 (i:=i) ⟨le_rfl,hJ.1⟩ ⟨le_rfl,hit.1.1⟩
        exact hj (congrArg Prod.snd hEq)
      simp [hF]
    · simp
  · rw [if_neg H]
    apply Finset.sum_eq_zero
    intro j _
    have hF : ¬(IsRun Y (i,j) ∧ startsLeft k (i,j)) := by
      rintro ⟨hr,hk⟩
      exact H ⟨run_left_startAt hr hk.1,hk.2⟩
    simp [hF]

theorem cnt_ends_expand {m : ℕ} (Y : Fin m→ℝ) (k : ℕ) :
    cnt Y (endsRight k)=∑ i : Fin m, if endAt Y i ∧ k ≤ i.val then 1 else 0 := by
  classical
  rw [cnt_expand,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H : endAt Y i ∧ k ≤ i.val
  · rw [if_pos H]
    obtain ⟨r,hr,hi⟩ := endAt_run_exists H.1
    have hit : IsRun Y (r.1,i) ∧ endsRight k (r.1,i) := by
      have hEq : (r.1,i)=r := Prod.ext rfl hi.symm
      have hi₀ : i.val+1<m := by obtain ⟨j,hj,_⟩ := H.1.2; have := j.isLt; omega
      rw [hEq]
      exact ⟨hr,by simpa [endsRight,rightClosed,hi] using And.intro hi₀ H.2⟩
    rw [Finset.sum_eq_single r.1]
    · simp [hit]
    · intro j _ hj
      have hF : ¬(IsRun Y (j,i) ∧ endsRight k (j,i)) := by
        rintro ⟨hJ,_⟩
        have hEq := run_unique_at hJ hit.1 (i:=i) ⟨hJ.1,le_rfl⟩ ⟨hit.1.1,le_rfl⟩
        exact hj (congrArg Prod.fst hEq)
      simp [hF]
    · simp
  · rw [if_neg H]
    apply Finset.sum_eq_zero
    intro j _
    have hF : ¬(IsRun Y (j,i) ∧ endsRight k (j,i)) := by
      rintro ⟨hr,hk⟩
      exact H ⟨run_right_endAt hr hk.1,hk.2⟩
    simp [hF]

theorem complete_le_starts {m : ℕ} (Y : Fin m→ℝ) (T : Threshold m) :
    C Y T≤cnt Y (startsLeft (m-1)) := by
  unfold C cnt
  apply Finset.sum_le_sum
  intro r hr
  have hR := (Finset.mem_filter.mp hr).2.1
  have hImp : complete r ∧ clear Y T r → startsLeft (m-1) r := by
    rintro ⟨⟨h₁,h₂⟩,_⟩
    have h₃ : r.1.val≤r.2.val := hR
    exact ⟨h₁,by change r.2.val+1<m at h₂; omega⟩
  split_ifs <;> first | omega | tauto

end OneExponent.GaussianSec3
