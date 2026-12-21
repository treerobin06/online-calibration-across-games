import OneExponent.WordTree

/-! Alphabet embeddings and independent lexicographic substitution. -/
noncomputable section
namespace OneExponent
open scoped Classical
variable {n m : ℕ}

theorem Z_emit (s : ℝ) (i : Fin n) (w : Word n) :
    Z s (.emit i w) = (product i w) ^ (1+s/2) + Z s w := by rw [Z, score, Z]

theorem Z_mix (s : ℝ) (p : Price) (u v : Word n) :
    Z s (.mix p u v) = (1-p.val) * Z s u + p.val * Z s v := by simp only [Z, score]

def relabel (e : Fin n → Fin m) : Word n → Word m
  | .stop => .stop
  | .emit i w => .emit (e i) (relabel e w)
  | .mix p u v => .mix p (relabel e u) (relabel e v)

theorem surv_relabel (e : Fin n → Fin m) (P : Fin m → Prop) (w : Word n) :
    surv P (relabel e w) = surv (fun i => P (e i)) w := by
  induction w with
  | stop => rfl
  | emit i w ih => simp only [relabel, surv, ih]
  | mix p u v ih jh => simp only [relabel, surv, ih, jh]

theorem Z_relabel {e : Fin n → Fin m} (he : StrictMono e) (s : ℝ) (w : Word n) :
    Z s (relabel e w) = Z s w := by
  induction w with
  | stop => rfl
  | emit i w ih => simp only [relabel, Z_emit, product, up, down, surv_relabel, he.lt_iff_lt, ih]
  | mix p u v ih jh => simp only [relabel, Z_mix, ih, jh]

theorem D_alphabet {s : ℝ} (hs : -1 ≤ s) (hnm : n ≤ m) : D s n ≤ D s m := by
  let e (i : Fin n) : Fin m := ⟨i.val, i.isLt.trans_le hnm⟩
  have he : StrictMono e := fun _ _ h => h
  exact ciSup_le (fun w => (Z_relabel he s w).symm.trans_le (Z_le_D hs _))

def digit (i : Fin n) (j : Fin m) : Fin (n*m) :=
  ⟨i.val*m + j.val, by
    have h := Nat.mul_le_mul_right m i.isLt
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left j.isLt _).trans_le h⟩

theorem digit_across {i k : Fin n} (h : i < k) (j l : Fin m) : digit i j < digit k l := by
  have h₁ := Nat.mul_le_mul_right m (show i.val + 1 ≤ k.val from h)
  rw [Nat.succ_mul] at h₁
  simp only [Fin.lt_def, digit]
  omega

theorem digit_within (i : Fin n) (j k : Fin m) : digit i j < digit i k ↔ j < k := by
  simp only [Fin.lt_def, digit, Nat.add_lt_add_iff_left]

/-- Empty inner emissions continue the outer generator. -/
def block (i : Fin n) (tail : Word (n*m)) : Word m → Word (n*m)
  | .stop => tail
  | .emit j w => .emit (digit i j) (block i tail w)
  | .mix p u v => .mix p (block i tail u) (block i tail v)

def substitute (b : Word m) : Word n → Word (n*m)
  | .stop => .stop
  | .emit i w => block i (substitute b w) b
  | .mix p u v => .mix p (substitute b u) (substitute b v)

theorem surv_block (i : Fin n) (t : Word (n*m)) (w : Word m) (P : Fin (n*m) → Prop) :
    surv P (block i t w) = surv (fun j => P (digit i j)) w * surv P t := by
  induction w with
  | stop => simp [block, surv]
  | emit j w ih => simp only [block, surv, ih]; split <;> simp
  | mix p u v ih jh => simp only [block, surv, ih, jh]; ring

theorem surv_certain {P : Fin n → Prop} (h : ∀ i, P i) (w : Word n) : surv P w = 1 := by
  induction w with
  | stop => rfl
  | emit i w ih => simp [surv, h, ih]
  | mix p u v ih jh => simp [surv, ih, jh]

theorem surv_substitute (b : Word m) (w : Word n) (P : Fin n → Prop) (Q : Fin (n*m) → Prop)
    (h : ∀ i, P i → ∀ j : Fin m, Q (digit i j)) : surv P w ≤ surv Q (substitute b w) := by
  induction w with
  | stop => exact le_rfl
  | emit i w ih =>
    rw [substitute, surv_block, surv]
    split
    · rename_i hi
      rw [surv_certain (h i hi), one_mul]
      exact ih
    · exact mul_nonneg (surv_bounds _ _).1 (surv_bounds _ _).1
  | mix p u v ih jh =>
    rw [substitute, surv, surv]
    exact add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left jh p.property.1)

theorem product_block (i : Fin n) (j : Fin m) (w : Word m) (t : Word n) (b : Word m) :
    product i t * product j w ≤ product (digit i j) (block i (substitute b t) w) := by
  have hp : up i t ≤ up (digit i j) (substitute b t) :=
    surv_substitute b t _ _ (fun _ h l => digit_across h j l)
  have hm : down i t ≤ down (digit i j) (substitute b t) :=
    surv_substitute b t _ _ (fun _ h l => digit_across h l j)
  have h := mul_le_mul hp hm (surv_bounds _ t).1 (surv_bounds _ _).1
  have hh := mul_le_mul_of_nonneg_right h (product_bounds j w).1
  simp only [product, up, down, surv_block, digit_within] at hh ⊢
  exact hh.trans_eq (by ring)

theorem Z_block {s : ℝ} (hs : -1 ≤ s) (i : Fin n) (t : Word n) (b w : Word m) :
    (product i t) ^ (1+s/2) * Z s w + Z s (substitute b t) ≤
      Z s (block i (substitute b t) w) := by
  induction w with
  | stop => simp [block, Z, score]
  | emit j w ih =>
    rw [block, Z_emit, Z_emit, mul_add, add_assoc]
    apply add_le_add _ ih
    rw [← Real.mul_rpow (product_bounds i t).1 (product_bounds j w).1]
    exact Real.rpow_le_rpow (mul_nonneg (product_bounds i t).1 (product_bounds j w).1)
      (product_block i j w t b) (by linarith)
  | mix p u v ih jh =>
    rw [block, Z_mix, Z_mix]
    exact le_trans (le_of_eq (by ring)) (add_le_add
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left jh p.property.1))

theorem Z_substitute {s : ℝ} (hs : -1 ≤ s) (w : Word n) (b : Word m) :
    Z s w * Z s b ≤ Z s (substitute b w) := by
  induction w with
  | stop => simp [substitute, Z, score]
  | emit i w ih =>
    rw [substitute, Z_emit, add_mul]
    exact (add_le_add le_rfl ih).trans (Z_block hs i w b b)
  | mix p u v ih jh =>
    rw [substitute, Z_mix, Z_mix, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left jh p.property.1)

theorem D_mul_le {s x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ w : Word n, Z s w * x ≤ y) : D s n * x ≤ y := by
  rcases hx.eq_or_lt with he | he
  · simpa [← he] using hy
  · exact (le_div_iff₀ he).mp (ciSup_le (fun w => (le_div_iff₀ he).mpr (h w)))

theorem D_supermultiplicative {s : ℝ} (hs : -1 ≤ s) (n m : ℕ) :
    D s n * D s m ≤ D s (n*m) := by
  apply D_mul_le (D_nonneg hs _) (D_nonneg hs _)
  intro w
  rw [mul_comm]
  apply D_mul_le (Z_nonneg _ _) (D_nonneg hs _)
  intro b
  rw [mul_comm]
  exact (Z_substitute hs w b).trans (Z_le_D hs _)
end OneExponent
