import OneExponent.MarkerInsertion
import OneExponent.Terminal
import OneExponent.Composition

/-! A latent plus marker carries half the opposite survival probability,
and similarly for minus. Conditioning on the remaining suffix turns both
pieces into half the product at entry, without dividing by a null event. -/
noncomputable section
namespace OneExponent
open Real
open scoped Classical

variable {n k : ℕ} {f : Marks}
def Admissible (f : Marks) : Prop := (∃ c, Cut f c) ∧ ∀ j, (f j).1 ≤ 1

def posterior (w : Word n) (f : Marks) : Marks := fun j =>
  let P := (f j).2 * surv (fun i => j < i.val) w
  let M := ((f j).1 - (f j).2) * surv (fun i => i.val < j) w
  (P+M,P)

def nextMarks (i : Fin n) (w : Word n) (f : Marks) : Marks := fun j =>
  if j < i.val then ((f j).2, (f j).2)
  else if i.val < j then ((f j).1 - (f j).2, 0)
  else ((up i w + down i w)/2, down i w/2)

theorem empty_marks : Admissible 0 := by
  exact ⟨⟨0, by simp [Cut, Good]⟩, by simp⟩

theorem posterior_zero (w : Word n) : posterior w 0 = 0 := by
  funext j
  simp [posterior]

theorem posterior_stop (f : Marks) : posterior (.stop : Word n) f = f := by
  funext j
  ext <;> simp [posterior, surv]

theorem posterior_cut {c : ℕ} (hf : Cut f c) (w : Word n) : Cut (posterior w f) c := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have h := hf.1 j
    exact ⟨mul_nonneg h.1 (surv_bounds _ w).1,
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.2) (surv_bounds _ w).1)⟩
  · intro j hj
    simp [posterior, hf.2.1 j hj]
  · intro j hj
    simp [posterior, hf.2.2 j hj]

theorem posterior_mix (p : Price) (u v : Word n) (f : Marks) :
    posterior (.mix p u v) f = (1-p.val) • posterior u f + p.val • posterior v f := by
  funext j
  ext <;> simp [posterior, surv] <;> ring

theorem next_admissible (hf : Admissible f) (i : Fin n) (w : Word n) :
    Admissible (nextMarks i w f) := by
  obtain ⟨⟨_,hc⟩, hu⟩ := hf
  have hp : 0 ≤ up i w ∧ up i w ≤ 1 := surv_bounds _ _
  have hm : 0 ≤ down i w ∧ down i w ≤ 1 := surv_bounds _ _
  refine ⟨⟨i.val, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    obtain ⟨h,h'⟩ := hc.1 j
    unfold nextMarks
    split
    · exact ⟨h,le_rfl⟩
    split
    · exact ⟨le_rfl,sub_nonneg.mpr h'⟩
    · exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  · intro j hj
    simp [nextMarks,hj]
  · intro j hj
    simp [nextMarks,hj,not_lt.mpr hj.le]
  · intro j
    obtain ⟨h,h'⟩ := hc.1 j
    unfold nextMarks
    split
    · exact h'.trans (hu j)
    split
    · exact (sub_le_self _ h).trans (hu j)
    · dsimp; linarith

theorem vacant_cut (hf : Admissible f) (i : Fin n) (w : Word n) :
    Cut (posterior (.emit i w) f) i.val := by
  obtain ⟨⟨_, h⟩,_⟩ := hf
  refine ⟨(posterior_cut h _).1, ?_, ?_⟩
  · intro j hj
    simp [posterior,surv,not_lt.mpr hj.le]
  · intro j hj
    simp [posterior,surv,not_lt.mpr hj.le]

theorem posterior_insert (i : Fin n) (w : Word n) (f : Marks) :
    InsertMark (posterior (.emit i w) f) (posterior w (nextMarks i w f)) i.val (product i w) := by
  refine ⟨by simp [posterior, surv], ?_, ?_⟩
  · ext <;> simp only [posterior,nextMarks,lt_self_iff_false,if_false,product,up,down,Fin.lt_def] <;> ring
  · intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · simp [posterior,nextMarks,h,not_lt.mpr h.le,surv]
    · simp [posterior,nextMarks,h,not_lt.mpr h.le,surv]

def reward (k : ℕ) (x : ℝ) := (k:ℝ)*x/24 + 8192 * massLog x

def terminalLine (k : ℕ) (y : ℝ) (T : ℝ) :=
  (4*k*log 3 + 6 - 4*(1+log y))*T + 4*y

theorem marker_account (hn : n ≤ 3^k) {y : ℝ} (hy : 0 < y) (w : Word n) (hf : Admissible f) :
    let W := posterior w f
    potential k 0 W + score (reward k) w ≤
      terminalLine k y ((aggregate k 0 W).1 + Z 0 w) := by
  induction w generalizing f with
  | stop =>
    obtain ⟨⟨_,h⟩,hu⟩ := hf
    simp only [posterior_stop, score, Z, add_zero]
    have he := potential_terminal h hu k 0
    have hl := massLog_tangent (good_total (aggregate_good h.1 k 0)) hy
    dsimp only at he
    unfold terminalLine
    linarith only [he, hl]
  | mix p u v ih jh =>
    obtain ⟨c,h⟩ := hf.1
    have hp := p.property.1
    have hm := sub_nonneg.mpr p.property.2
    have hs : 1-p.val+p.val = 1 := sub_add_cancel _ _
    have h₁ := mul_le_mul_of_nonneg_left (ih hf) hm
    have h₂ := mul_le_mul_of_nonneg_left (jh hf) hp
    have h₃ := potential_mix (posterior_cut h u) (posterior_cut h v) hm hp hs k 0
    simp only [posterior_mix, score, Z_mix, aggregate_add, aggregate_scale, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul, terminalLine] at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₃]
  | emit i w ih =>
    have hi : i.val < 0 + 3^k := by simpa using (i.isLt.trans_le hn)
    obtain ⟨ht,hp⟩ := insert_path (vacant_cut hf i w) (posterior_insert i w f)
      (product_bounds i w).1 k 0 (Nat.zero_le _) hi
    have h := ih (next_admissible hf i w)
    dsimp only at h ⊢
    rw [ht, Prod.fst_add] at h
    rw [Z_emit, score]
    simp only [zero_div, add_zero, Real.rpow_one, reward, terminalLine] at h ⊢
    linarith only [h,hp]

theorem tree_budget (hn : n ≤ 3^k) {y : ℝ} (hy : 0 < y) (w : Word n) :
    score (reward k) w ≤ terminalLine k y (Z 0 w) := by
  simpa only [posterior_zero, potential_zero, aggregate_zero, Prod.fst_zero, zero_add] using
    marker_account hn hy w empty_marks
end OneExponent
