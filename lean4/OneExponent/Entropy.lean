import OneExponent.Fractional
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-! Appendix E. Mixtures of conditional next-edge laws. A zero-mass term
contributes zero. Absolute continuity is required only on the used support. -/
noncomputable section
namespace OneExponent
open Finset Real
variable {U E : Type} [Fintype U] [Fintype E]

def finiteKL (p q : E → ℝ) : ℝ := ∑ e, p e * log (p e / q e)

def mixture (a : U → ℝ) (K : U → Law E) (e : E) : ℝ :=
  (∑ u, a u * (K u).prob e) / (∑ u, a u)

def joint (a : U → ℝ) (K : U → Law E) (u : U) (e : E) :=
  a u * (K u).prob e / (∑ v, a v)

def mutualInfo (a : U → ℝ) (K : U → Law E) :=
  ∑ u, ∑ e, joint a K u e * log (joint a K u e / ((a u / (∑ v, a v)) * mixture a K e))

theorem mixture_total (a : U → ℝ) (K : U → Law E) (hA : 0 < ∑ u, a u) :
    ∑ e, mixture a K e = 1 := by
  unfold mixture
  rw [← sum_div, sum_comm]
  simp only [← mul_sum, Law.total, mul_one]
  exact div_self hA.ne'

theorem mixture_nonneg {a : U → ℝ} (K : U → Law E) (ha : ∀ u, 0 ≤ a u) (e : E) :
    0 ≤ mixture a K e :=
  div_nonneg (sum_nonneg (fun u _ => mul_nonneg (ha u) ((K u).nonneg e)))
    (sum_nonneg (fun u _ => ha u))

theorem mixture_positive {a : U → ℝ} (K : U → Law E) (ha : ∀ u, 0 ≤ a u)
    (hA : 0 < ∑ u, a u) {u : U} {e : E} (h : 0 < a u * (K u).prob e) :
    0 < mixture a K e := by
  apply div_pos _ hA
  exact h.trans_le (single_le_sum (f := fun v => a v * (K v).prob e)
    (fun v _ => mul_nonneg (ha v) ((K v).nonneg e)) (mem_univ u))

theorem kl_nonnegative {p q : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, 0 ≤ q e)
    (hs : ∀ e, 0 < p e → 0 < q e) (hp' : ∑ e, p e = 1) (hq' : ∑ e, q e = 1) :
    0 ≤ finiteKL p q := by
  have h (e : E) : p e - q e ≤ p e * log (p e / q e) := by
    rcases (hp e).eq_or_lt with hz | ht
    · rw [← hz, zero_mul]; linarith [hq e]
    have hu := hs e ht
    have hl := log_le_sub_one_of_pos (div_pos hu ht)
    rw [log_div hu.ne' ht.ne'] at hl
    rw [log_div ht.ne' hu.ne']
    have hm := mul_le_mul_of_nonneg_left hl ht.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ ht.ne'] at hm
    linarith
  have hk := sum_le_sum (s := univ) (fun e _ => h e)
  rwa [sum_sub_distrib, hp', hq', sub_self] at hk

theorem kl_edge_decomposition {a k m q A : ℝ} (hA : 0 < A)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hm : 0 < a*k → 0 < m) (hq : 0 < a*k → 0 < q) :
    a * (k * log (k/q)) = A * (a*k/A * log ((a*k/A) / ((a/A)*m))) + (a*k) * log (m/q) := by
  rcases (mul_nonneg ha hk).eq_or_lt with h | h
  · rw [← mul_assoc, ← h]; simp
  have ha' : a ≠ 0 := left_ne_zero_of_mul h.ne'
  have hk' : k ≠ 0 := right_ne_zero_of_mul h.ne'
  have hq' := (hq h).ne'
  have hm' := (hm h).ne'
  have he : (a*k/A) / ((a/A)*m) = k/m := by field_simp; ring
  rw [he, log_div hk' hq', log_div hk' hm', log_div hm' hq']
  field_simp
  ring

theorem kl_mixture_telescoping (a : U → ℝ) (K : U → Law E) (π : Law E)
    (ha : ∀ u, 0 ≤ a u) (hA : 0 < ∑ u, a u)
    (hs : ∀ e, 0 < mixture a K e → 0 < π.prob e) :
    ∑ u, a u * finiteKL (K u).prob π.prob =
      (∑ u, a u) * mutualInfo a K + (∑ u, a u) * finiteKL (mixture a K) π.prob := by
  let A := ∑ u, a u
  let M := mixture a K
  have he (u : U) (e : E) :
      a u * ((K u).prob e * log ((K u).prob e / π.prob e)) =
      A * (joint a K u e * log (joint a K u e / ((a u/A)*M e))) +
        (a u * (K u).prob e) * log (M e / π.prob e) :=
    kl_edge_decomposition hA (ha u) ((K u).nonneg e) (mixture_positive K ha hA)
      (fun h => hs e (mixture_positive K ha hA h))
  simp only [finiteKL, mutualInfo, mul_sum, he, sum_add_distrib]
  refine congrArg₂ (· + ·) rfl ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_mul, ← mul_assoc]
  have hm : A * M e = ∑ u, a u * (K u).prob e := mul_div_cancel₀ _ hA.ne'
  rw [← hm]

theorem kl_information_budget (a : U → ℝ) (K : U → Law E) (π : Law E)
    (ha : ∀ u, 0 ≤ a u) (hA : 0 < ∑ u, a u)
    (hs : ∀ e, 0 < mixture a K e → 0 < π.prob e) :
    (∑ u, a u) * mutualInfo a K ≤ ∑ u, a u * finiteKL (K u).prob π.prob := by
  rw [kl_mixture_telescoping a K π ha hA hs]
  exact le_add_of_nonneg_right (mul_nonneg hA.le (kl_nonnegative (mixture_nonneg K ha) π.nonneg hs
    (mixture_total a K hA) π.total))
end OneExponent
