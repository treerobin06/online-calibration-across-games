import OneExponent.PriceLedger
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! Filtered word laws. Branching *before* an emission is a revealed signal.
Branching *after* it is hidden at entry. A branch can terminate at any time. -/
noncomputable section
namespace OneExponent
open Finset
open scoped Classical
inductive Word (n : ℕ) where
  | stop
  | emit (i : Fin n) (tail : Word n)
  | mix (p : Price) (left right : Word n)
  deriving Inhabited

variable {n m : ℕ}
def surv (P : Fin n → Prop) : Word n → ℝ
  | .stop => 1
  | .emit i w => if P i then surv P w else 0
  | .mix p u v => (1-p.val) * surv P u + p.val * surv P v

def up (i : Fin n) (w : Word n) := surv (fun j => i < j) w
def down (i : Fin n) (w : Word n) := surv (fun j => j < i) w
def product (i : Fin n) (w : Word n) := up i w * down i w

def score (f : ℝ → ℝ) : Word n → ℝ
  | .stop => 0
  | .emit i w => f (product i w) + score f w
  | .mix p u v => (1-p.val) * score f u + p.val * score f v

def Z (s : ℝ) (w : Word n) := score (fun x => x ^ (1+s/2)) w
def D (s : ℝ) (n : ℕ) := ⨆ w : Word n, Z s w

structure Arrival (n : ℕ) where
  symbol : Fin n
  q : ℝ
  plus : ℝ
  minus : ℝ

def arrivals (q : ℝ) : Word n → List (Arrival n)
  | .stop => []
  | .emit i w => ⟨i, q, up i w, down i w⟩ :: arrivals q w
  | .mix p u v => arrivals (q * (1-p.val)) u ++ arrivals (q * p.val) v

theorem score_ledger (f : ℝ → ℝ) (q : ℝ) (w : Word n) :
    ((arrivals q w).map (fun v => v.q * f (v.plus * v.minus))).sum = q * score f w := by
  induction w generalizing q with
  | stop => simp [arrivals, score]
  | emit i w ih => simp only [arrivals, List.map_cons, List.sum_cons, ih, score, product]; ring
  | mix p u v ih jh =>
    simp only [arrivals, List.map_append, List.sum_append, ih, jh, score]
    ring

theorem Z_ledger (s : ℝ) (w : Word n) : Z s w =
    ((arrivals 1 w).map (fun v => v.q * (v.plus * v.minus) ^ (1+s/2))).sum := by
  simpa [Z] using (score_ledger (fun x => x ^ (1+s/2)) 1 w).symm

theorem surv_bounds (P : Fin n → Prop) (w : Word n) : 0 ≤ surv P w ∧ surv P w ≤ 1 := by
  induction w with
  | stop => simp [surv]
  | emit i w ih => rw [surv]; split <;> simp [ih]
  | mix p u v ih jh =>
    rw [surv]
    have hl := sub_nonneg.mpr p.property.2
    have hr := p.property.1
    exact ⟨add_nonneg (mul_nonneg hl ih.1) (mul_nonneg hr jh.1),
      by nlinarith [mul_le_mul_of_nonneg_left ih.2 hl, mul_le_mul_of_nonneg_left jh.2 hr]⟩

theorem product_bounds (i : Fin n) (w : Word n) : 0 ≤ product i w ∧ product i w ≤ 1 := by
  have a := surv_bounds (fun j => i < j) w
  have b := surv_bounds (fun j => j < i) w
  exact ⟨mul_nonneg a.1 b.1, (mul_le_mul a.2 b.2 b.1 zero_le_one).trans_eq (one_mul _)⟩

theorem Z_nonneg (s : ℝ) (w : Word n) : 0 ≤ Z s w := by
  unfold Z
  induction w with
  | stop => exact le_rfl
  | emit i w ih => exact add_nonneg (Real.rpow_nonneg (product_bounds i w).1 _) ih
  | mix p u v ih jh =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.property.2) ih)
      (mul_nonneg p.property.1 jh)

theorem Z_antitone {s t : ℝ} (hs : -1 ≤ s) (hst : s ≤ t) (w : Word n) : Z t w ≤ Z s w := by
  unfold Z
  induction w with
  | stop => exact le_rfl
  | emit i w ih =>
    exact add_le_add (Real.rpow_le_rpow_of_exponent_ge' (product_bounds i w).1
      (product_bounds i w).2 (by linarith : 0 ≤ 1+s/2) (by linarith : 1+s/2 ≤ 1+t/2)) ih
  | mix p u v ih jh =>
    exact add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left jh p.property.1)

/-- At each threshold reserve half of each remaining directional record probability. -/
def reserve (w : Word n) (j : Fin n) := (up j w + down j w) / 2

theorem reserve_nonneg (w : Word n) (j : Fin n) : 0 ≤ reserve w j :=
  div_nonneg (add_nonneg (surv_bounds _ w).1 (surv_bounds _ w).1) (by norm_num)

theorem reserve_step (i : Fin n) (w : Word n) :
    Real.sqrt (product i w) + ∑ j, reserve (.emit i w) j ≤ ∑ j, reserve w j := by
  have h : ∀ j : Fin n, 0 ≤ reserve w j - reserve (.emit i w) j := by
    intro j
    have hp := (surv_bounds (fun k => j < k) w).1
    have hm := (surv_bounds (fun k => k < j) w).1
    simp only [reserve, up, down, surv]
    split <;> split <;> linarith
  rw [← le_sub_iff_add_le, ← sum_sub_distrib]
  apply le_trans _ (single_le_sum (fun j _ => h j) (mem_univ i))
  have hz : reserve (.emit i w) i = 0 := by simp [reserve, up, down, surv]
  rw [hz, sub_zero, Real.sqrt_le_left (reserve_nonneg w i)]
  unfold reserve product
  nlinarith [sq_nonneg (up i w - down i w)]

theorem record_budget (w : Word n) : score Real.sqrt w + ∑ j, reserve w j ≤ n := by
  induction w with
  | stop => simp [score, reserve, up, down, surv]
  | emit i w ih => rw [score]; linarith [reserve_step i w]
  | mix p u v ih jh =>
    have h : ∀ j, reserve (.mix p u v) j = (1-p.val)*reserve u j + p.val*reserve v j := by
      intro j
      simp only [reserve, up, down, surv]
      ring
    rw [score]
    simp only [h, sum_add_distrib, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2),
      mul_le_mul_of_nonneg_left jh p.property.1]

theorem cauchy_arrival (w : Word n) : score Real.sqrt w ≤ n := by
  exact (le_add_of_nonneg_right (sum_nonneg fun j _ => reserve_nonneg w j)).trans (record_budget w)

theorem Z_record (w : Word n) : Z (-1) w = score Real.sqrt w := by
  simp only [Z, show (1:ℝ)+ -1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]

theorem Z_bound {s : ℝ} (hs : -1 ≤ s) (w : Word n) : Z s w ≤ n :=
  (Z_antitone le_rfl hs w).trans ((Z_record w).trans_le (cauchy_arrival w))

theorem Z_le_D {s : ℝ} (hs : -1 ≤ s) (w : Word n) : Z s w ≤ D s n := by
  have hb : BddAbove (Set.range (@Z n s)) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact Z_bound hs a
  exact le_ciSup hb w

theorem D_bound {s : ℝ} (hs : -1 ≤ s) (n : ℕ) : D s n ≤ n := ciSup_le (Z_bound hs)

theorem D_nonneg {s : ℝ} (hs : -1 ≤ s) (n : ℕ) : 0 ≤ D s n :=
  (Z_nonneg s (.stop : Word n)).trans (Z_le_D hs _)

theorem single_letter (i : Fin n) (s : ℝ) : Z s (.emit i .stop) = 1 := by
  simp [Z, score, product, up, down, surv]

theorem one_le_D {s : ℝ} (hs : -1 ≤ s) (hn : 1 ≤ n) : 1 ≤ D s n :=
  (single_letter ⟨0, hn⟩ s).symm.trans_le (Z_le_D hs _)

theorem D_antitone {s t : ℝ} (hs : -1 ≤ s) (hst : s ≤ t) (n : ℕ) : D t n ≤ D s n :=
  ciSup_le (fun w => (Z_antitone hs hst w).trans (Z_le_D hs w))

def leftLast : Word 3 := .emit 0 .stop
def rightLast : Word 3 := .emit 2 .stop
def hidden : Word 3 := .emit 1 (.mix halfPrice leftLast rightLast)
def revealed : Word 3 := .mix halfPrice (.emit 1 leftLast) (.emit 1 rightLast)

theorem hidden_product : product 1 (.mix halfPrice leftLast rightLast) = 1/4 := by
  norm_num [product, up, down, surv, leftLast, rightLast, halfPrice, Fin.lt_def, show (2 : Fin 3) ≠ 0 by decide]

theorem revealed_product : product 1 leftLast = 0 ∧ product 1 rightLast = 0 := by
  norm_num [product, up, down, surv, leftLast, rightLast, Fin.lt_def, show (2 : Fin 3) ≠ 0 by decide]

theorem hidden_score : Z 0 hidden = 5/4 := by
  norm_num [Z, hidden, score, hidden_product, leftLast, rightLast, halfPrice,
    product, up, down, surv, Fin.lt_def, show (2 : Fin 3) ≠ 0 by decide]

theorem revealed_score : Z 0 revealed = 1 := by
  norm_num [Z, revealed, score, leftLast, rightLast, halfPrice, product, up, down, surv, Fin.lt_def, show (2 : Fin 3) ≠ 0 by decide]

theorem three_letter_lower : (5:ℝ)/4 ≤ D 0 3 ∧ 1 < D 0 3 := by
  have h := hidden_score.symm.trans_le (Z_le_D (by norm_num) hidden)
  exact ⟨h, by linarith⟩
end OneExponent
