import OneExponent.GaussianBand
import OneExponent.GaussianStateAdapter

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian MeasureTheory ProbabilityTheory Real Matrix Filter Set Finset
open scoped Topology ENNReal Classical
set_option maxHeartbeats 1100000

theorem measurable_isRun {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : Ω→Fin m→ℝ) (hY : ∀ i, Measurable (fun q=>Y q i)) (r : Gaussian.Interval m) :
    Measurable (fun q=>IsRun (Y q) r) := by
  unfold IsRun
  refine measurable_const.and (Measurable.and ?_ (Measurable.and ?_ ?_))
  · apply Measurable.forall
    intro i
    exact measurable_const.imp (measurableSet_setOf.mp (measurableSet_lt measurable_const (hY i)))
  · apply Measurable.forall
    intro i
    exact measurable_const.imp (measurableSet_setOf.mp (measurableSet_le (hY i) measurable_const))
  · apply Measurable.forall
    intro i
    exact measurable_const.imp (measurableSet_setOf.mp (measurableSet_le (hY i) measurable_const))

theorem measurable_clear {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : Ω→Fin m→ℝ) (hY : ∀ i, Measurable (fun q=>Y q i))
    (T : Threshold m) (r : Gaussian.Interval m) :
    Measurable (fun q=>clear (Y q) T r) := by
  unfold clear blocks
  apply Measurable.forall
  intro i
  apply Measurable.imp measurable_const
  have h : ∀ q, (¬T i≤(Y q i : WithTop ℝ)) ↔ (Y q i : WithTop ℝ)<T i := fun _=>not_le
  simpa only [h] using (measurableSet_setOf.mp (measurable_under_threshold (hY i) (T i)))

theorem count_real_expand {m : ℕ} (Y : Fin m→ℝ) (Q : Gaussian.Interval m→Prop) :
    (cnt Y Q:ℝ)=∑ r : Gaussian.Interval m, if IsRun Y r ∧ Q r then 1 else 0 := by
  rw [cnt_expand,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> norm_num

theorem measurable_count {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Y : Ω→Fin m→ℝ) (hY : ∀ i, Measurable (fun q=>Y q i))
    (Q : Ω→Gaussian.Interval m→Prop)
    (hQ : ∀ r, Measurable (fun q=>Q q r)) : Measurable (fun q=>(cnt (Y q) (Q q):ℝ)) := by
  simp_rw [count_real_expand]
  apply Finset.measurable_sum
  intro r _
  exact Measurable.ite (((measurable_isRun Y hY r).and (hQ r)).setOf) measurable_const measurable_const

def CFn {n : ℕ} (T : Threshold (n+1)) (q : (Fin n→ℝ)×ℝ) : ℝ :=
  C (pathY q.1 q.2) T

def startsFn {n : ℕ} (k : ℕ) (q : (Fin n→ℝ)×ℝ) : ℝ :=
  cnt (pathY q.1 q.2) (startsLeft k)

def endsFn {n : ℕ} (k : ℕ) (q : (Fin n→ℝ)×ℝ) : ℝ :=
  cnt (pathY q.1 q.2) (endsRight k)

theorem pathY_measurable {n : ℕ} (i : Fin (n+1)) :
    Measurable (fun q : (Fin n→ℝ)×ℝ=>pathY q.1 q.2 i) :=
  measurable_snd.add ((dot_measurable _).comp measurable_fst)

theorem CFn_meas {n : ℕ} (T : Threshold (n+1)) : Measurable (CFn T) :=
  measurable_count _ pathY_measurable _
    (fun r=>measurable_const.and (measurable_clear _ pathY_measurable T r))

theorem startsFn_sum {n : ℕ} (k : ℕ) (q : (Fin n→ℝ)×ℝ) :
    startsFn k q=∑ i : Fin (n+1), if 0 < i.val ∧ i.val < k then eventFn (startEvent i) q else 0 := by
  unfold startsFn
  rw [cnt_starts_expand,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : startAt (pathY q.1 q.2) i
  · have hi : 0 < i.val := by obtain ⟨j,hj,_⟩ := h.2; omega
    have hm : q∈startEvent i := h
    by_cases hk : i.val < k <;> simp [h,hi,hk,eventFn,hm]
  · have hm : q∉startEvent i := h
    simp [h,eventFn,hm]

theorem endsFn_sum {n : ℕ} (k : ℕ) (q : (Fin n→ℝ)×ℝ) :
    endsFn k q=∑ i : Fin (n+1), if k ≤ i.val ∧ i.val < n then eventFn (endEvent i) q else 0 := by
  unfold endsFn
  rw [cnt_ends_expand,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : endAt (pathY q.1 q.2) i
  · have hi : i.val < n := by obtain ⟨j,hj,_⟩ := h.2; have := j.isLt; omega
    have hm : q∈endEvent i := h
    by_cases hk : k ≤ i.val <;> simp [h,hi,hk,eventFn,hm]
  · have hm : q∉endEvent i := h
    simp [h,eventFn,hm]

theorem startsFn_integral {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) (k : ℕ) :
    Integrable (startsFn (n:=n) k) (pathMeasure he) ∧
      (∫ q,startsFn (n:=n) k q ∂pathMeasure he)=
      ∑ i : Fin (n+1), if 0 < i.val ∧ i.val < k then crossingCash e else 0 := by
  have hI (i : Fin (n+1)) : Integrable
      (fun q=>if 0 < i.val ∧ i.val < k then eventFn (startEvent i) q else 0) (pathMeasure he) := by
    by_cases hi : 0 < i.val ∧ i.val < k
    · simpa only [if_pos hi] using (startEvent_cash he he' hi.1).1
    · simpa only [if_neg hi] using (integrable_zero ((Fin n→ℝ)×ℝ) ℝ (pathMeasure he))
  have hR : startsFn (n:=n) k = fun q=>∑ i : Fin (n+1), if 0 < i.val ∧ i.val < k then eventFn (startEvent i) q else 0 :=
    funext (startsFn_sum k)
  rw [hR]
  refine ⟨integrable_finset_sum _ (fun i _=>hI i),?_⟩
  rw [integral_finset_sum _ (fun i _=>hI i)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < i.val ∧ i.val < k
  · simpa only [if_pos hi] using (startEvent_cash he he' hi.1).2
  · simp only [if_neg hi,integral_zero]

theorem endsFn_integral {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) (k : ℕ) :
    Integrable (endsFn (n:=n) k) (pathMeasure he) ∧
      (∫ q,endsFn (n:=n) k q ∂pathMeasure he)=
      ∑ i : Fin (n+1), if k ≤ i.val ∧ i.val < n then crossingCash e else 0 := by
  have hI (i : Fin (n+1)) : Integrable
      (fun q=>if k ≤ i.val ∧ i.val < n then eventFn (endEvent i) q else 0) (pathMeasure he) := by
    by_cases hi : k ≤ i.val ∧ i.val < n
    · simpa only [if_pos hi] using (endEvent_cash he he' hi.2).1
    · simpa only [if_neg hi] using (integrable_zero ((Fin n→ℝ)×ℝ) ℝ (pathMeasure he))
  have hR : endsFn (n:=n) k = fun q=>∑ i : Fin (n+1), if k ≤ i.val ∧ i.val < n then eventFn (endEvent i) q else 0 :=
    funext (endsFn_sum k)
  rw [hR]
  refine ⟨integrable_finset_sum _ (fun i _=>hI i),?_⟩
  rw [integral_finset_sum _ (fun i _=>hI i)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : k ≤ i.val ∧ i.val < n
  · simpa only [if_pos hi] using (endEvent_cash he he' hi.2).2
  · simp only [if_neg hi,integral_zero]

theorem cash_interior_sum {n : ℕ} (hn : 1≤n) (c : ℝ) :
    (∑ i : Fin (n+1), if 0 < i.val ∧ i.val < n then c else 0) = (n-1:ℕ)*c := by
  classical
  let j : Fin (n+1) := ⟨n,by omega⟩
  have hj : j≠0 := by intro h; have h' := congrArg Fin.val h; simp [j] at h'; omega
  have hSet : (Finset.univ.filter (fun i : Fin (n+1)=>0 < i.val ∧ i.val < n)) =
      ((Finset.univ : Finset (Fin (n+1))).erase 0).erase j := by
    ext i
    constructor
    · intro h
      have hh := (Finset.mem_filter.mp h).2
      apply Finset.mem_erase.mpr
      refine ⟨fun he=>?_ ,Finset.mem_erase.mpr ⟨fun he=>?_ ,mem_univ _⟩⟩
      · have hv := congrArg Fin.val he; change i.val=n at hv; omega
      · have hv := congrArg Fin.val he; change i.val=0 at hv; omega
    · intro h
      have h₁ := (Finset.mem_erase.mp h).1
      have h₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1
      have hv := i.isLt
      apply Finset.mem_filter.mpr
      refine ⟨mem_univ _,Nat.pos_of_ne_zero (fun h=>h₂ (Fin.ext h)),?_⟩
      exact Nat.lt_of_le_of_ne (by omega) (fun h=>h₁ (Fin.ext h))
  rw [←Finset.sum_filter,hSet,Finset.sum_const,nsmul_eq_mul,
    card_erase_of_mem (by simp [hj]),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [show n+1-1-1=n-1 by omega]

theorem cut_cash {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) {k : ℕ} (hk : 1≤k) (hk' : k≤n) :
    (∫ q,startsFn (n:=n) k q ∂pathMeasure he)+(∫ q,endsFn (n:=n) k q ∂pathMeasure he)=
      (n-1:ℕ)*crossingCash e := by
  rw [(startsFn_integral (n:=n) he he' k).2,(endsFn_integral (n:=n) he he' k).2,←Finset.sum_add_distrib,
    ←cash_interior_sum (hk.trans hk') (crossingCash e)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < k
  · have hh : i.val < n := h.trans_le hk'
    simp [h,hh,not_le_of_gt h]
  · have hh : 0 < i.val := by omega
    simp [h,hh,Nat.le_of_not_gt h]

theorem CFn_integrable {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) (T : Threshold (n+1)) :
    Integrable (CFn T) (pathMeasure he) := by
  apply Integrable.mono (startsFn_integral (n:=n) he he' n).1 (CFn_meas T).aestronglyMeasurable
  refine Eventually.of_forall (fun q=>?_ )
  have h : CFn T q≤startsFn n q := by
    unfold CFn startsFn
    exact_mod_cast (complete_le_starts (pathY q.1 q.2) T)
  have hC : 0≤CFn T q := Nat.cast_nonneg _
  have hS : 0≤startsFn n q := Nat.cast_nonneg _
  rwa [norm_of_nonneg hC,norm_of_nonneg hS]

def pathPotential {n : ℕ} {e : ℝ} (he : 0≤e) (T : Threshold (n+1)) :=
  (n-1:ℕ)*crossingCash e-∫ q,CFn T q ∂pathMeasure he

theorem erase_threshold_C_mono {m : ℕ} (Y : Fin m→ℝ) {T U : Threshold m}
    (h : onlyErase T U) : C Y U≤C Y T := by
  classical
  unfold C cnt
  apply Finset.sum_le_sum
  intro r _
  have hQ : (complete r ∧ clear Y U r) → complete r ∧ clear Y T r := by
    rintro ⟨h₁,h₂⟩
    refine ⟨h₁,fun i hi=>?_⟩
    rcases h i with hh|hh
    · simpa only [blocks,hh] using h₂ i hi
    · simp [blocks,hh]
  split_ifs <;> first | omega | tauto

theorem pathPotential_mono {n : ℕ} {e : ℝ} (he : 0≤e) (he' : e<1/2) {T U : Threshold (n+1)}
    (h : onlyErase T U) : pathPotential he T≤pathPotential he U := by
  unfold pathPotential
  apply sub_le_sub_left
  exact integral_mono (CFn_integrable he he' U) (CFn_integrable he he' T)
    (fun q=>by unfold CFn; exact Nat.cast_le.mpr (erase_threshold_C_mono (pathY q.1 q.2) h))

end OneExponent.GaussianSec3
