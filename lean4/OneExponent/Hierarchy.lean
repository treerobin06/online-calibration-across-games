import OneExponent.TernaryNode

/-! Complete ordered ternary partitions. Endpoints are natural offsets.
A cut has plus-only masses strictly to its left and minus-only masses to its right. -/
noncomputable section
namespace OneExponent
open Real
abbrev Marks := ℕ → Mass

def Cut (f : Marks) (c : ℕ) : Prop :=
  (∀ j, Good (f j)) ∧ (∀ j, j < c → (f j).2 = (f j).1) ∧ (∀ j, c < j → (f j).2 = 0)

def aggregate : ℕ → ℕ → Marks → Mass
  | 0, a, f => f a
  | k+1, a, f => aggregate k a f + aggregate k (a+3^k) f + aggregate k (a+3^k+3^k) f

def energy : ℕ → ℕ → Marks → ℝ
  | 0, _, _ => 0
  | k+1, a, f =>
    splitEnergy (aggregate k a f) (aggregate k (a+3^k) f) (aggregate k (a+3^k+3^k) f) +
      energy k a f + energy k (a+3^k) f + energy k (a+3^k+3^k) f

def potential (k a : ℕ) (f : Marks) := energy k a f + 8192 * massLog (aggregate k a f).1

variable {f g : Marks} {c a k : ℕ}

theorem potential_succ (k a : ℕ) (f : Marks) :
    potential (k+1) a f =
      splitCharge (aggregate k a f) (aggregate k (a+3^k) f) (aggregate k (a+3^k+3^k) f) +
      potential k a f + potential k (a+3^k) f + potential k (a+3^k+3^k) f := by
  simp only [potential, aggregate, energy, splitEnergy, triEntropy, Prod.fst_add]
  ring

theorem aggregate_good (hf : ∀ i, Good (f i)) (k a : ℕ) : Good (aggregate k a f) := by
  induction k generalizing a with
  | zero => exact hf a
  | succ k ih => exact good_add (good_add (ih _) (ih _)) (ih _)

theorem aggregate_plus (h : Cut f c) (ha : a+3^k ≤ c) : (aggregate k a f).2 = (aggregate k a f).1 := by
  induction k generalizing a with
  | zero => exact h.2.1 _ (by simp at ha; omega : a < c)
  | succ k ih =>
    rw [pow_succ] at ha
    simp only [aggregate, Prod.fst_add, Prod.snd_add]
    rw [ih (a := a) (by omega), ih (a := a+3^k) (by omega), ih (a := a+3^k+3^k) (by omega)]

theorem aggregate_minus (h : Cut f c) (ha : c < a) (k : ℕ) : (aggregate k a f).2 = 0 := by
  induction k generalizing a with
  | zero => exact h.2.2 _ ha
  | succ k ih =>
    have hk : (0:ℕ) < 3^k := by positivity
    simp only [aggregate, Prod.snd_add]
    rw [ih ha, ih (a := a+3^k) (by omega), ih (a := a+3^k+3^k) (by omega)]
    ring

theorem aggregate_add (f g : Marks) (k a : ℕ) :
    aggregate k a (f+g) = aggregate k a f + aggregate k a g := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [aggregate, ih]; abel

theorem aggregate_scale (w : ℝ) (f : Marks) (k a : ℕ) :
    aggregate k a (w • f) = w • aggregate k a f := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [aggregate, ih, smul_add]

theorem cut_scale (h : Cut f c) {w : ℝ} (hw : 0 ≤ w) : Cut (w • f) c := by
  refine ⟨fun i => good_scale hw (h.1 i), ?_, ?_⟩
  · intro i hi
    simp [h.2.1 i hi]
  · intro i hi
    simp [h.2.2 i hi]

theorem energy_scale (hf : ∀ i, Good (f i)) {w : ℝ} (hw : 0 ≤ w) (k a : ℕ) :
    energy k a (w • f) = w * energy k a f := by
  induction k generalizing a with
  | zero => simp [energy]
  | succ k ih =>
    simp only [energy, aggregate_scale, ih, split_scale _ _ _ (aggregate_good hf _ _)
      (aggregate_good hf _ _) (aggregate_good hf _ _) hw, mul_add]

theorem node_aligned (hf : Cut f c) (hg : Cut g c) (k a : ℕ) :
    let x := aggregate k a f
    let y := aggregate k (a+3^k) f
    let z := aggregate k (a+3^k+3^k) f
    let u := aggregate k a g
    let v := aggregate k (a+3^k) g
    let w := aggregate k (a+3^k+3^k) g
    splitEnergy (x+u) (y+v) (z+w) ≤ splitEnergy x y z + splitEnergy u v w := by
  have plus {j : ℕ} (h : j+3^k ≤ c) : Aligned (aggregate k j f) (aggregate k j g) :=
    Or.inr ⟨aggregate_plus hf h, aggregate_plus hg h⟩
  have minus {j : ℕ} (h : c < j) : Aligned (aggregate k j f) (aggregate k j g) :=
    Or.inl ⟨aggregate_minus hf h k, aggregate_minus hg h k⟩
  have hk : (0:ℕ) < 3^k := by positivity
  have hF := aggregate_good hf.1 k
  have hG := aggregate_good hg.1 k
  dsimp only
  rcases lt_or_ge c (a+3^k) with h | h
  · exact energy_aligned (hF _) (hF _) (hF _) (hG _) (hG _) (hG _) (minus h) (minus (by omega))
  rcases lt_or_ge c (a+3^k+3^k) with h' | h'
  · rw [energy_swap, energy_swap (aggregate k a f), energy_swap (aggregate k a g)]
    exact energy_aligned (hF _) (hF _) (hF _) (hG _) (hG _) (hG _) (plus h) (minus h')
  · rw [energy_cycle, energy_cycle (aggregate k a f), energy_cycle (aggregate k a g)]
    exact energy_aligned (hF _) (hF _) (hF _) (hG _) (hG _) (hG _) (plus h) (plus h')

theorem energy_subadditive (hf : Cut f c) (hg : Cut g c) (k a : ℕ) :
    energy k a (f+g) ≤ energy k a f + energy k a g := by
  induction k generalizing a with
  | zero => simp [energy]
  | succ k ih =>
    simp only [energy, aggregate_add]
    have h := node_aligned hf hg k a
    dsimp only at h
    linarith only [h, ih a, ih (a+3^k), ih (a+3^k+3^k)]

theorem potential_mix (hf : Cut f c) (hg : Cut g c) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) (k a : ℕ) :
    potential k a (u • f + v • g) ≤ u * potential k a f + v * potential k a g := by
  have h := energy_subadditive (cut_scale hf hu) (cut_scale hg hv) k a
  rw [energy_scale hf.1 hu, energy_scale hg.1 hv] at h
  have ht := massLog_convex (good_total (aggregate_good hf.1 k a))
    (good_total (aggregate_good hg.1 k a)) hu hv hs
  simp only [potential, aggregate_add, aggregate_scale, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  linarith only [h, ht]
end OneExponent
