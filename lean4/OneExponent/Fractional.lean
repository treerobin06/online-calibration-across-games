import OneExponent.Farey
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! Finite supports may be pooled across the finitely many outcome prefixes. -/
noncomputable section
namespace OneExponent
open Finset

structure Fractional (T : ℕ) where
  support : Finset Price
  mass : Node T → Price → ℝ
  nonneg : ∀ x r, 0 ≤ mass x r
  total : ∀ x, ∑ r ∈ support, mass x r = 1
  off : ∀ x r, r ∉ support → mass x r = 0

variable {T : ℕ}
def fractionalLoss (z : Fractional T) (y : BinarySequence T) : ℝ :=
  ∑ r ∈ z.support, |∑ t, z.mass (entry y t) r * (bitValue (y t) - r.val)|

def marginal (Q : Lottery (GridPolicy T)) : Fractional T where
  support := grid T
  mass x r := Q.avg (fun P => if (P x).val = r then 1 else 0)
  nonneg x r := le_avg Q (by intro P; split <;> norm_num)
  total x := by
    rw [← avg_finset Q (grid T) (fun r P => if (P x).val = r then 1 else 0)]
    have h : ∀ P : GridPolicy T, (P x).val ∈ grid T := fun P => (P x).property
    simp only [sum_ite_eq, h, if_true, avg_const]
  off x r hr := by
    have h : ∀ P : GridPolicy T, (P x).val ≠ r := fun P e => hr (e ▸ (P x).property)
    simp [h, avg_const]

theorem marginal_bucket (Q : Lottery (GridPolicy T)) (y : BinarySequence T) (r : Price) :
    (∑ t, (marginal Q).mass (entry y t) r * (bitValue (y t) - r.val)) =
      Q.avg (fun P => bucket y (path (asPolicy P) y) r r.val) := by
  simp only [bucket, sum_filter, asPolicy, path, marginal]
  rw [avg_finset Q univ (fun t P => if (P (entry y t)).val = r then bitValue (y t) - r.val else 0)]
  apply sum_congr rfl
  intro t _
  rw [mul_comm, ← avg_mul]
  simp

theorem marginal_jensen (Q : Lottery (GridPolicy T)) (y : BinarySequence T) :
    fractionalLoss (marginal Q) y ≤ Q.avg (fun P => loss (asPolicy P) y) := by
  have he : ∀ P : GridPolicy T, loss (asPolicy P) y =
      ∑ r ∈ grid T, |bucket y (path (asPolicy P) y) r r.val| :=
    fun P => error_extend _ _ _ (fun t => (P (entry y t)).property)
  simp only [fractionalLoss, marginal_bucket, he]
  rw [avg_finset Q (grid T) (fun r P => |bucket y (path (asPolicy P) y) r r.val|)]
  exact sum_le_sum (fun r _ => avg_abs _ _)

/-- The pure sequence law in the known-law game is sampled before play. -/
structure Law (Y : Type) [Fintype Y] where
  prob : Y → ℝ
  nonneg : ∀ y, 0 ≤ prob y
  total : ∑ y, prob y = 1

variable {Y A : Type} [Fintype Y]
def Law.ev (μ : Law Y) (f : Y → ℝ) := ∑ y, μ.prob y * f y

theorem ev_mono (μ : Law Y) {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) : μ.ev f ≤ μ.ev g :=
  sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (μ.nonneg y))

theorem ev_const (μ : Law Y) (c : ℝ) : μ.ev (fun _ => c) = c := by
  rw [Law.ev, ← sum_mul, μ.total, one_mul]

theorem ev_avg (μ : Law Y) (Q : Lottery A) (f : A → Y → ℝ) :
    μ.ev (fun y => Q.avg (fun a => f a y)) = Q.avg (fun a => μ.ev (f a)) := by
  unfold Law.ev
  rw [avg_finset Q univ (fun y a => μ.prob y * f a y)]
  simp only [avg_mul]

instance lawNonempty [Nonempty Y] : Nonempty (Law Y) := by
  classical
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨⟨fun x => if y = x then 1 else 0, by intro; dsimp only; split <;> norm_num, by simp⟩⟩

instance priceNonempty : Nonempty Price := ⟨zeroPrice⟩
instance gridNonempty : Nonempty (Grid T) := ⟨⟨zeroPrice, zero_grid T⟩⟩
instance fractionalNonempty : Nonempty (Fractional T) :=
  ⟨marginal (.pure (fun _ => ⟨zeroPrice, zero_grid T⟩))⟩

def F (T : ℕ) : ℝ := ⨅ z : Fractional T, ⨆ y, fractionalLoss z y
def B (T : ℕ) : ℝ := ⨆ μ : Law (BinarySequence T), ⨅ P : Policy T, μ.ev (loss P)

theorem fractional_upper (z : Fractional T) {r : ℝ} (h : ∀ y, fractionalLoss z y ≤ r) : F T ≤ r := by
  have hb : BddBelow (Set.range (fun z : Fractional T => ⨆ y, fractionalLoss z y)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact le_ciSup_of_le (Finite.bddAbove_range _) (fun _ => false)
      (sum_nonneg (fun _ _ => abs_nonneg _))
  exact (ciInf_le hb z).trans (ciSup_le h)

theorem bayes_lower (μ : Law (BinarySequence T)) {r : ℝ}
    (h : ∀ P : Policy T, r ≤ μ.ev (loss P)) : r ≤ B T := by
  have hb : BddAbove (Set.range (fun ν : Law (BinarySequence T) => ⨅ P : Policy T, ν.ev (loss P))) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨ν, rfl⟩
    have hlo : BddBelow (Set.range (fun P : Policy T => ν.ev (loss P))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨P, rfl⟩
      exact (ev_const ν 0).symm.trans_le (ev_mono ν (fun y => (error_bounds y (path P y)).1))
    exact (ciInf_le hlo (fun _ => zeroPrice)).trans ((ev_mono ν
      (fun y => (error_bounds y (path (fun _ => zeroPrice) y)).2)).trans_eq (ev_const ν T))
  exact le_ciSup_of_le hb μ (le_ciInf h)

theorem grid_bayes_lower (μ : Law (BinarySequence T)) {r : ℝ}
    (h : ∀ A : GridPolicy T, r ≤ μ.ev (loss (asPolicy A))) : r ≤ B T := by
  apply bayes_lower μ
  intro P
  obtain ⟨Q, hQ⟩ := round_policy P
  have H := ev_mono μ hQ
  rw [ev_avg μ Q (fun A => loss (asPolicy A))] at H
  exact (le_avg Q h).trans H
end OneExponent
