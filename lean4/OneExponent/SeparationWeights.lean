import OneExponent.Fractional
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Constructions
import Mathlib.Algebra.BigOperators.Pi

/-! Turning separation of payoff vectors into a probability law on columns. -/
noncomputable section
namespace OneExponent
open Finset
variable {Y A : Type} [Fintype Y]

def strictBox (Y : Type) (r : ℝ) : Set (Y → ℝ) := {v | ∀ i, v i < r}
def payoffSet (f : A → Y → ℝ) : Set (Y → ℝ) :=
  Set.range (fun q : Lottery A => fun i => q.avg (fun a => f a i))

theorem convex_box (Y : Type) (r : ℝ) : Convex ℝ (strictBox Y r) := by
  intro x hx y hy a b ha hb h i
  change a * x i + b * y i < r
  have h₁ := mul_nonneg ha (sub_pos.mpr (hx i)).le
  have h₂ := mul_nonneg hb (sub_pos.mpr (hy i)).le
  rcases ha.eq_or_lt with h0 | h0
  · have h' : 0 < b := by linarith
    nlinarith [mul_pos h' (sub_pos.mpr (hy i)), congrArg (fun t => t * r) h]
  · nlinarith [mul_pos h0 (sub_pos.mpr (hx i)), congrArg (fun t => t * r) h]

theorem open_box (Y : Type) [Fintype Y] (r : ℝ) : IsOpen (strictBox Y r) := by
  simp only [strictBox, Set.setOf_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt (continuous_apply i) continuous_const)

omit [Fintype Y] in
theorem convex_payoff (f : A → Y → ℝ) : Convex ℝ (payoffSet f) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
  refine ⟨.mix ⟨b, hb, by linarith⟩ p q, ?_⟩
  funext i
  change (1-b) * p.avg _ + b * q.avg _ = a * p.avg _ + b * q.avg _
  rw [show 1 - b = a by linarith]

theorem separation_law [Nonempty A] (f : A → Y → ℝ) {c r u : ℝ} (hc : c < r)
    (L : (Y → ℝ) →ₗ[ℝ] ℝ) (lo : ∀ x ∈ strictBox Y r, L x < u)
    (hi : ∀ z ∈ payoffSet f, u ≤ L z) :
    ∃ μ : Law Y, ∃ b : ℝ, c < b ∧ ∀ a, b ≤ μ.ev (f a) := by
  classical
  let e (i : Y) : Y → ℝ := fun j => if i = j then 1 else 0
  let w (i : Y) := L (e i)
  have expand : ∀ x : Y → ℝ, L x = ∑ i, w i * x i := by
    intro x
    have h : (∑ i, x i • e i) = x := by
      funext j
      simp [sum_apply, e, mul_ite]
    calc
      L x = L (∑ i, x i • e i) := congrArg L h.symm
      _ = _ := by simp [map_sum, w, mul_comm]
  let C : Y → ℝ := fun _ => c
  have hcu : L C < u := lo _ (fun _ => hc)
  have nonneg : ∀ i, 0 ≤ w i := by
    intro i
    by_contra! hn
    let t := (u - L C) / w i
    have ht : t < 0 := div_neg_of_pos_of_neg (sub_pos.mpr hcu) hn
    have hh : C + t • e i ∈ strictBox Y r := by
      intro j
      change c + t * (if i = j then 1 else 0) < r
      split <;> linarith
    have hlt := lo _ hh
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have heq : t * L (e i) = u - L C := div_mul_cancel₀ _ hn.ne
    linarith
  let W := ∑ i, w i
  have pos : 0 < W := by
    by_contra! hn
    have hw : ∀ i, w i = 0 := by
      intro i
      exact le_antisymm ((single_le_sum (f := w) (fun j _ => nonneg j) (mem_univ i)).trans hn)
        (nonneg i)
    obtain ⟨a⟩ := ‹Nonempty A›
    have htop : u ≤ L (f a) := hi _ ⟨.pure a, rfl⟩
    rw [expand] at htop hcu
    simp [hw] at htop hcu
    linarith
  let μ : Law Y := ⟨fun i => w i / W, fun i => div_nonneg (nonneg i) pos.le,
    by dsimp only; rw [← sum_div]; exact div_self pos.ne'⟩
  refine ⟨μ, u / W, (lt_div_iff₀ pos).mpr ?_, fun a => ?_⟩
  · rw [expand] at hcu
    simpa [C, W, mul_sum, mul_comm] using hcu
  · have htop : u ≤ L (f a) := hi _ ⟨.pure a, rfl⟩
    rw [expand] at htop
    simp only [Law.ev, μ, div_mul_eq_mul_div, ← sum_div]
    exact div_le_div_of_nonneg_right htop pos.le
end OneExponent
