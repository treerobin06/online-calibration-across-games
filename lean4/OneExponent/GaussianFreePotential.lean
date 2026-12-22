import OneExponent.GaussianCountMass
import OneExponent.GaussianVertical
import OneExponent.GaussianCountLift

noncomputable section
namespace OneExponent.GaussianSec3
open Gaussian MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Topology ENNReal Classical
set_option maxHeartbeats 950000

theorem pathMax_meas {n : ℕ} : Measurable (pathMax n) := by
  have h : Measurable ((univ : Finset (Fin (n+1))).sup' ⟨0,mem_univ _⟩ (fun j x=>partialSum n j.val x)) :=
    Finset.measurable_sup' _ (fun i _=>dot_measurable _)
  convert h using 1
  funext x; rw [Finset.sup'_apply]; rfl

theorem pathNegMax_meas {n : ℕ} : Measurable (pathNegMax n) := by
  have h : Measurable ((univ : Finset (Fin (n+1))).sup' ⟨0,mem_univ _⟩ (fun j x=> -partialSum n j.val x)) :=
    Finset.measurable_sup' _ (fun i _=>(dot_measurable _).neg)
  convert h using 1
  funext x; rw [Finset.sup'_apply]; rfl

theorem free_count_decomposition {n : ℕ} (Y : Fin (n+1)→ℝ) :
    cnt Y (startsLeft n)=C Y (fun _=>⊤)+cnt Y (fun r=>startsLeft n r∧¬rightClosed r) := by
  classical
  unfold C cnt
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs := (Finset.mem_filter.mp hr).2.1
  have hc : (complete r ∧ clear Y (fun _=>⊤) r) ↔ startsLeft n r ∧ rightClosed r := by
    have hclear : clear Y (fun _=>⊤) r := by intro i hi; simp [blocks]
    constructor
    · rintro ⟨⟨hl,hr⟩,_⟩
      have hL : r.1.val≤r.2.val := hrs
      have hR : r.2.val+1<n+1 := hr
      exact ⟨⟨hl,by omega⟩,hr⟩
    · rintro ⟨hl,hr⟩; exact ⟨⟨hl.1,hr⟩,hclear⟩
  simp_rw [hc]
  split_ifs <;> first | omega | tauto

def spanBand (n : ℕ) : Set ((Fin n→ℝ)×ℝ) :=
  band (fun x=> -pathMax n x) (pathNegMax n)

theorem exists_leak_subset_span {n : ℕ} (q : (Fin n→ℝ)×ℝ)
    (hleak : ∃ r,IsRun (pathY q.1 q.2) r ∧ startsLeft n r ∧ ¬rightClosed r) :
    q∈spanBand n := by
  obtain ⟨r,hr,hL,hR⟩ := hleak
  have hp : 0<pathY q.1 q.2 r.1 := hr.2.1 r.1 ⟨le_rfl,hr.1⟩
  let j : Fin (n+1) := ⟨r.1.val-1,by have := r.1.isLt; omega⟩
  have h0 : 0<r.1.val := hL.1
  have hJ : j.val+1=r.1.val := by dsimp [j]; omega
  have hn := hr.2.2.1 j hJ
  have hm : partialSum n r.1.val q.1≤pathMax n q.1 :=
    le_sup' (fun k : Fin (n+1)=>partialSum n k.val q.1) (mem_univ r.1)
  have hm' : -partialSum n j.val q.1≤pathNegMax n q.1 :=
    le_sup' (fun k : Fin (n+1)=> -partialSum n k.val q.1) (mem_univ j)
  unfold pathY at hp hn
  change -pathMax n q.1<q.2 ∧ q.2≤pathNegMax n q.1
  constructor <;> linarith

theorem freePotential_pointwise {n : ℕ} (q : (Fin n→ℝ)×ℝ) :
    startsFn n q-CFn (fun _=>⊤) q≤eventFn (spanBand n) q := by
  let Y := pathY q.1 q.2
  let j : Fin (n+1) := ⟨n,by omega⟩
  have hDecomp := free_count_decomposition Y
  have hQ (r : Gaussian.Interval (n+1)) :
      (startsLeft n r∧¬rightClosed r) → r.2=j := by
    rintro ⟨_,hr⟩
    have hV := r.2.isLt
    have hh : ¬r.2.val+1<n+1 := hr
    exact Fin.ext (by change r.2.val=n; omega)
  let L : Gaussian.Interval (n+1)→Prop :=
    fun r=>startsLeft n r∧¬rightClosed r∧inside r j
  have hI (r : Gaussian.Interval (n+1)) (hr : IsRun Y r) :
      (startsLeft n r∧¬rightClosed r) ↔ L r := by
    constructor
    · intro h
      have heq := hQ r h
      exact ⟨h.1,h.2,by rw [←heq]; exact ⟨hr.1,le_rfl⟩⟩
    · exact fun h=>⟨h.1,h.2.1⟩
  have heq : cnt Y (fun r=>startsLeft n r∧¬rightClosed r)=cnt Y L := by
    unfold cnt
    apply Finset.sum_congr rfl
    intro r hr
    dsimp only
    have hh := hI r (Finset.mem_filter.mp hr).2
    by_cases h : L r
    · rw [if_pos (hh.mpr h),if_pos h]
    · rw [if_neg (mt hh.mp h),if_neg h]
  rw [heq,cnt_one_at Y j L (fun _ h=>h.2.2)] at hDecomp
  change (cnt Y (startsLeft n):ℝ)-(C Y (fun _=>⊤):ℝ)≤_
  by_cases h : ∃ r,IsRun Y r∧L r
  · rw [if_pos h] at hDecomp
    have hc : (cnt Y (startsLeft n):ℝ)=(C Y (fun _=>⊤):ℝ)+1 := by
      exact_mod_cast hDecomp
    obtain ⟨r,hr,hL⟩ := h
    have hq := exists_leak_subset_span q ⟨r,hr,hL.1,hL.2.1⟩
    rw [eventFn,Set.indicator_of_mem hq]
    linarith
  · rw [if_neg h,add_zero] at hDecomp
    have hc : (cnt Y (startsLeft n):ℝ)=(C Y (fun _=>⊤):ℝ) :=
      congrArg (fun k : ℕ=>(k:ℝ)) hDecomp
    rw [hc,sub_self]
    exact (eventFn_bounds (spanBand n) q).1

theorem starts_cash_full {n : ℕ} {e : ℝ} (hn : 1≤n) (he : 0≤e) (he' : e<1/2) :
    (∫ q,startsFn (n:=n) n q ∂pathMeasure he)=(n-1:ℕ)*crossingCash e :=
  (startsFn_integral he he' n).2.trans (cash_interior_sum hn _)

theorem free_pathPotential_le_range {n : ℕ} {e : ℝ} (hn : 1≤n) (he : 0≤e) (he' : e<1/2) :
    pathPotential (n:=n) he (fun _=>⊤)≤∫ x,pathRange n x ∂law n he := by
  have hI : Integrable
      (fun x : Fin n→ℝ=>max (pathNegMax n x- -pathMax n x) 0) (law n he) := by
    convert pathRange_integrable (n:=n) he using 1
    funext x
    rw [sub_neg_eq_add,add_comm]
    exact max_eq_left (pathRange_nonneg x)
  have hB := band_indicator_integrable pathMax_meas.neg pathNegMax_meas hI
  have hB' := band_indicator_expectation pathMax_meas.neg pathNegMax_meas hI
  have hEq : (fun x : Fin n→ℝ=>max (pathNegMax n x- -pathMax n x) 0)=pathRange n := by
    funext x
    rw [sub_neg_eq_add,add_comm]
    exact max_eq_left (pathRange_nonneg x)
  rw [hEq] at hB'
  change (∫ q,eventFn (band (fun x=> -pathMax n x) (pathNegMax n)) q ∂pathMeasure he)=_ at hB'
  have h := integral_mono ((startsFn_integral (n:=n) he he' n).1.sub
    (CFn_integrable he he' (fun _=>⊤))) hB (@freePotential_pointwise n)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (startsFn_integral (n:=n) he he' n).1 (CFn_integrable he he' (fun _=>⊤)),
    starts_cash_full hn he he',hB'] at h
  exact h

end OneExponent.GaussianSec3
