import OneExponent.Prelude
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! Appendix A. Exact equality indexes a bucket. A replacement price is shared by
all occurrences of the same original price, even on different branches. -/
noncomputable section
namespace OneExponent
open Finset
abbrev Price := Set.Icc (0 : ℝ) 1
abbrev BinarySequence (T : ℕ) := Fin T → Bool
abbrev PriceSequence (T : ℕ) := Fin T → Price

def zeroPrice : Price := ⟨0, le_rfl, zero_le_one⟩
def halfPrice : Price := ⟨1/2, by norm_num, by norm_num⟩
def bitValue (b : Bool) : ℝ := if b then 1 else 0
variable {T : ℕ}

def bucket (y : BinarySequence T) (p : PriceSequence T) (r : Price) (z : ℝ) : ℝ :=
  ∑ t ∈ univ.filter (fun t => p t = r), (bitValue (y t) - z)

def calibrationError (y : BinarySequence T) (p : PriceSequence T) : ℝ :=
  ∑ r ∈ univ.image p, |bucket y p r r.val|

theorem bucket_counts (y : BinarySequence T) (p : PriceSequence T) (r : Price) :
    ∃ k j : ℕ, k ≤ j ∧ j ≤ T ∧ ∀ z, bucket y p r z = k - (j : ℝ) * z := by
  let A := univ.filter (fun t => p t = r)
  refine ⟨(A.filter (fun t => y t = true)).card, A.card, card_filter_le _ _, ?_, ?_⟩
  · simpa using card_le_univ A
  · intro z
    simp only [bucket, bitValue, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, A]

theorem error_extend (y : BinarySequence T) (p : PriceSequence T) (S : Finset Price)
    (h : ∀ t, p t ∈ S) : calibrationError y p = ∑ r ∈ S, |bucket y p r r.val| := by
  apply sum_subset
  · intro r hr
    obtain ⟨t, _, rfl⟩ := mem_image.mp hr
    exact h t
  · intro r _ hr
    have hn : ∀ t, p t ≠ r := by simpa using hr
    simp [bucket, hn]

theorem error_bounds (y : BinarySequence T) (p : PriceSequence T) :
    0 ≤ calibrationError y p ∧ calibrationError y p ≤ T := by
  refine ⟨sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  have hm : ∀ t ∈ (univ : Finset (Fin T)), p t ∈ univ.image p := fun t ht => mem_image_of_mem p ht
  calc
    _ ≤ ∑ r ∈ univ.image p, ∑ _t ∈ univ.filter (fun t => p t = r), (1 : ℝ) := by
      apply sum_le_sum
      intro r _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro t _
      have h₁ := r.property.1
      have h₂ := r.property.2
      rw [abs_sub_le_iff]
      unfold bitValue
      split <;> constructor <;> linarith
    _ = _ := by rw [sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ))]; simp

theorem collision_identity (y : BinarySequence T) (p : PriceSequence T) (R : Price → Price)
    (z : Price) : bucket y (R ∘ p) z z.val =
      ∑ r ∈ (univ.image p).filter (fun r => R r = z), bucket y p r (R r).val := by
  simp only [bucket, sum_filter, Function.comp_apply, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have hm : p t ∈ univ.image p := mem_image_of_mem p (mem_univ _)
  rw [sum_eq_single_of_mem (p t) hm]
  · by_cases h : R (p t) = z <;> simp [h]
  · intro b _ hb
    simp [Ne.symm hb]

theorem collision_le (y : BinarySequence T) (p : PriceSequence T) (R : Price → Price) :
    calibrationError y (R ∘ p) ≤ ∑ r ∈ univ.image p, |bucket y p r (R r).val| := by
  have hm : ∀ r ∈ univ.image p, R r ∈ univ.image (R ∘ p) := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hr
    exact mem_image_of_mem (R ∘ p) ht
  rw [← sum_fiberwise_of_maps_to hm (fun r => |bucket y p r (R r).val|)]
  apply sum_le_sum
  intro r _
  rw [collision_identity]
  exact abs_sum_le_sum_abs _ _

def dryWet : BinarySequence 2 := fun i => decide (i.val = 1)
def wetShift (δ : ℝ) (hd : 0 < δ) (hu : δ < 1/2) : Price :=
  ⟨1/2 + δ, by linarith, by linarith⟩

theorem dry_wet_same : calibrationError dryWet (fun _ => halfPrice) = 0 := by
  rw [error_extend _ _ {halfPrice} (by simp)]
  simp only [bucket, sum_filter, Fin.sum_univ_two]
  norm_num [dryWet, bitValue, halfPrice]

theorem dry_wet_split (δ : ℝ) (hd : 0 < δ) (hu : δ < 1/2) :
    calibrationError dryWet (fun i => if i.val = 0 then halfPrice else wetShift δ hd hu) = 1 - δ := by
  have hne : halfPrice ≠ wetShift δ hd hu := by
    intro he
    have h : (1:ℝ)/2 = 1/2 + δ := congrArg Subtype.val he
    linarith
  rw [error_extend _ _ {halfPrice, wetShift δ hd hu} (by intro t; split <;> simp),
    sum_insert (by simp [hne]), sum_singleton]
  simp only [bucket, sum_filter, Fin.sum_univ_two]
  simp [dryWet, bitValue, hne, Ne.symm hne]
  change |(1 / 2 : ℝ)| + |1 - (1 / 2 + δ)| = _
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), abs_of_pos (by linarith : 0 < 1 - (1 / 2 + δ))]
  ring
end OneExponent
