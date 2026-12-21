import OneExponent.PriceLedger

/-! Binary probability trees represent finite mixtures with arbitrary real weights. -/
noncomputable section
namespace OneExponent
open Finset
inductive Lottery (α : Type) where
  | pure (x : α)
  | mix (w : Price) (left right : Lottery α)

variable {α β ι : Type}
def Lottery.avg : Lottery α → (α → ℝ) → ℝ
  | .pure x, f => f x
  | .mix w u v, f => (1 - w.val) * u.avg f + w.val * v.avg f

def Lottery.map (f : α → β) : Lottery α → Lottery β
  | .pure x => .pure (f x)
  | .mix w u v => .mix w (u.map f) (v.map f)

theorem avg_const (Q : Lottery α) (c : ℝ) : Q.avg (fun _ => c) = c := by
  induction Q with
  | pure => rfl
  | mix w a b ha hb => rw [Lottery.avg, ha, hb]; ring

theorem avg_map (Q : Lottery α) (f : α → β) (g : β → ℝ) :
    (Q.map f).avg g = Q.avg (fun x => g (f x)) := by
  induction Q with
  | pure => rfl
  | mix w a b ha hb => rw [Lottery.map, Lottery.avg, ha, hb, Lottery.avg]

theorem avg_mono (Q : Lottery α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : Q.avg f ≤ Q.avg g := by
  induction Q with
  | pure x => exact h x
  | mix w a b ha hb =>
    rw [Lottery.avg, Lottery.avg]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr w.property.2))
      (mul_le_mul_of_nonneg_left hb w.property.1)

theorem avg_le (Q : Lottery α) {f : α → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : Q.avg f ≤ c :=
  (avg_mono Q (g := fun _ => c) h).trans_eq (avg_const Q c)

theorem le_avg (Q : Lottery α) {f : α → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ Q.avg f :=
  (avg_const Q c).symm.trans_le (avg_mono Q (f := fun _ => c) h)

theorem avg_finset (Q : Lottery α) (S : Finset ι) (f : ι → α → ℝ) :
    Q.avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, Q.avg (f i) := by
  induction Q with
  | pure => rfl
  | mix w a b ha hb => simp only [Lottery.avg, ha, hb, mul_sum, sum_add_distrib]

theorem avg_mul (Q : Lottery α) (c : ℝ) (f : α → ℝ) :
    Q.avg (fun x => c * f x) = c * Q.avg f := by
  induction Q with
  | pure => rfl
  | mix w a b ha hb => rw [Lottery.avg, ha, hb, Lottery.avg]; ring

theorem avg_abs (Q : Lottery α) (f : α → ℝ) : |Q.avg f| ≤ Q.avg (fun x => |f x|) := by
  induction Q with
  | pure => exact le_rfl
  | mix w a b ha hb =>
    rw [Lottery.avg, Lottery.avg]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg w.property.1, abs_of_nonneg (sub_nonneg.mpr w.property.2)]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr w.property.2))
      (mul_le_mul_of_nonneg_left hb w.property.1)
end OneExponent
