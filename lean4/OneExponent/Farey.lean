import OneExponent.Lottery
import Mathlib.Data.Finset.Preimage

/-! The Farey partition and simultaneous mean-preserving rounding on a finite tree. -/
noncomputable section
namespace OneExponent
open Finset

def farey (T : ℕ) : Finset ℝ :=
  ((range (T + 1)).erase 0).biUnion fun j => (range (j + 1)).image fun k : ℕ => (k : ℝ) / j

variable {T : ℕ}
theorem mem_farey {x : ℝ} : x ∈ farey T ↔
    ∃ j : ℕ, 0 < j ∧ j ≤ T ∧ ∃ k : ℕ, k ≤ j ∧ (k : ℝ) / j = x := by
  simp only [farey, mem_biUnion, mem_erase, mem_range, Nat.lt_succ_iff, mem_image,
    Nat.pos_iff_ne_zero, and_assoc]

def Gap (T : ℕ) (l h : ℝ) : Prop := ∀ x ∈ farey T, x ≤ l ∨ h ≤ x

theorem farey_affine {l h : ℝ} (gap : Gap T l h) {k j : ℕ} (hk : k ≤ j) (hj : j ≤ T) :
    ∃ c m : ℝ, ∀ z ∈ Set.Icc l h, |(k : ℝ) - j * z| = c + m * z := by
  by_cases hz : j = 0
  · subst j
    have : k = 0 := by omega
    exact ⟨0, 0, by simp [this]⟩
  have hpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hz
  rcases gap _ (mem_farey.mpr ⟨j, Nat.pos_of_ne_zero hz, hj, k, hk, rfl⟩) with ha | hb
  · refine ⟨-k, j, fun z hZ => ?_⟩
    have hu := (div_le_iff₀ hpos).mp (ha.trans hZ.1)
    rw [abs_of_nonpos (by nlinarith : (k : ℝ) - j * z ≤ 0)]
    ring
  · refine ⟨k, -(j : ℝ), fun z hZ => ?_⟩
    have hu := (le_div_iff₀ hpos).mp (hZ.2.trans hb)
    rw [abs_of_nonneg (by nlinarith : 0 ≤ (k : ℝ) - j * z)]
    ring

/-- Use a nonempty dictionary also at the empty horizon, where there are no nodes. -/
def grid (T : ℕ) : Finset Price :=
  (farey (max 1 T)).preimage (fun p : Price => p.val) Subtype.val_injective.injOn
abbrev Grid (T : ℕ) := ↥(grid T)

theorem grid_mem {p : Price} : p ∈ grid T ↔ p.val ∈ farey (max 1 T) := mem_preimage

theorem zero_grid (T : ℕ) : zeroPrice ∈ grid T :=
  grid_mem.mpr (mem_farey.mpr ⟨1, by decide, le_max_left _ _, 0, by decide, by simp [zeroPrice]⟩)

theorem bracket (p : Price) (T : ℕ) : ∃ l h : Grid T, ∃ w : Price,
    l.val.val ≤ p.val ∧ p.val ≤ h.val.val ∧ Gap (max 1 T) l.val.val h.val.val ∧
    (1 - w.val) * l.val.val + w.val * h.val.val = p.val := by
  let A := (grid T).filter (fun x => x ≤ p)
  let B := (grid T).filter (fun x => p ≤ x)
  have ha : A.Nonempty := ⟨zeroPrice, mem_filter.mpr ⟨zero_grid T, p.property.1⟩⟩
  have hb : B.Nonempty := by
    refine ⟨⟨1, zero_le_one, le_rfl⟩, mem_filter.mpr ⟨grid_mem.mpr ?_, p.property.2⟩⟩
    exact mem_farey.mpr ⟨1, by decide, le_max_left _ _, 1, by decide, by simp⟩
  let l := A.max' ha
  let h := B.min' hb
  obtain ⟨hlg, hl⟩ := mem_filter.mp (A.max'_mem ha)
  obtain ⟨hhg, hh⟩ := mem_filter.mp (B.min'_mem hb)
  change l.val ≤ p.val at hl
  change p.val ≤ h.val at hh
  have gap : Gap (max 1 T) l.val h.val := by
    intro x hx
    by_cases hx' : x ≤ l.val
    · exact Or.inl hx'
    by_cases hx'' : h.val ≤ x
    · exact Or.inr hx''
    let r : Price := ⟨x, l.property.1.trans (le_of_not_ge hx'),
      (le_of_not_ge hx'').trans h.property.2⟩
    rcases le_total r p with hr | hr
    · exact Or.inl (show r ≤ l from le_max' A r (mem_filter.mpr ⟨grid_mem.mpr hx, hr⟩))
    · exact Or.inr (show h ≤ r from min'_le B r (mem_filter.mpr ⟨grid_mem.mpr hx, hr⟩))
  refine ⟨⟨l, hlg⟩, ⟨h, hhg⟩, ?_⟩
  rcases (hl.trans hh).eq_or_lt with he | he
  · exact ⟨zeroPrice, hl, hh, gap, by simp [zeroPrice]; linarith⟩
  · have hd := sub_pos.mpr he
    refine ⟨⟨(p.val - l.val) / (h.val - l.val), div_nonneg (sub_nonneg.mpr hl) hd.le,
      (div_le_one hd).mpr (by linarith)⟩, hl, hh, gap, ?_⟩
    dsimp only
    field_simp
    ring

theorem farey_mean {l h p w : ℝ} (hl : l ≤ p) (hh : p ≤ h) (gap : Gap T l h)
    (mean : (1-w)*l + w*h = p) {k j : ℕ} (hk : k ≤ j) (hj : j ≤ T) :
    (1-w) * |(k : ℝ) - j*l| + w * |(k : ℝ) - j*h| = |(k : ℝ) - j*p| := by
  obtain ⟨c, m, he⟩ := farey_affine gap hk hj
  rw [he l ⟨le_rfl, hl.trans hh⟩, he h ⟨hl.trans hh, le_rfl⟩, he p ⟨hl, hh⟩, ← mean]
  ring

theorem shared_rounding (T : ℕ) (S : Finset Price) : ∃ Q : Lottery (Price → Grid T),
    ∀ r ∈ S, ∀ k j : ℕ, k ≤ j → j ≤ T →
      Q.avg (fun R => |(k : ℝ) - j * (R r).val.val|) = |(k : ℝ) - j * r.val| := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.pure (fun _ => ⟨zeroPrice, zero_grid T⟩), by simp⟩
  | @insert p S hp ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨l, h, w, hl, hh, gap, mean⟩ := bracket p T
    refine ⟨.mix w (Q.map (fun R => Function.update R p l))
      (Q.map (fun R => Function.update R p h)), ?_⟩
    intro r hr k j hk hj
    rw [Lottery.avg, avg_map, avg_map]
    rcases mem_insert.mp hr with rfl | hr
    · simp only [Function.update_self, avg_const]
      exact farey_mean hl hh gap mean hk (hj.trans (le_max_right _ _))
    · have hn : r ≠ p := by rintro rfl; contradiction
      simp only [Function.update_of_ne hn, hQ r hr k j hk hj]
      ring

abbrev Node (T : ℕ) := Σ t : Fin T, Fin t.val → Bool
abbrev Policy (T : ℕ) := Node T → Price
abbrev GridPolicy (T : ℕ) := Node T → Grid T

def entry (y : BinarySequence T) (t : Fin T) : Node T :=
  ⟨t, fun i => y ⟨i.val, i.isLt.trans t.isLt⟩⟩
def path (P : Policy T) (y : BinarySequence T) : PriceSequence T := fun t => P (entry y t)
def loss (P : Policy T) (y : BinarySequence T) := calibrationError y (path P y)
def asPolicy (P : GridPolicy T) : Policy T := fun x => (P x).val

theorem round_policy (P : Policy T) : ∃ Q : Lottery (GridPolicy T),
    ∀ y, Q.avg (fun A => loss (asPolicy A) y) ≤ loss P y := by
  obtain ⟨Q, hQ⟩ := shared_rounding T (univ.image P)
  refine ⟨Q.map (fun R => R ∘ P), fun y => ?_⟩
  rw [avg_map]
  let p := path P y
  apply (avg_mono Q (fun R => collision_le y p (fun r => (R r).val))).trans
  rw [avg_finset Q (univ.image p) (fun r R => |bucket y p r (R r).val.val|)]
  apply le_of_eq
  apply sum_congr rfl
  intro r hr
  obtain ⟨k, j, hk, hj, H⟩ := bucket_counts y p r
  change _ = |bucket y p r r.val|
  simp only [H]
  refine hQ r ?_ k j hk hj
  obtain ⟨t, _, rfl⟩ := mem_image.mp hr
  exact mem_image_of_mem P (mem_univ (entry y t))
end OneExponent
