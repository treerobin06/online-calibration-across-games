import OneExponent.Hierarchy

/-! At most one child contains the cut. The other two children are pure,
so their excesses are nonpositive and their masses telescope along the cut. -/
noncomputable section
namespace OneExponent
open Real

def excess (k a : ℕ) (f : Marks) :=
  potential k a f - 4*((k:ℝ)*log 3 * (aggregate k a f).1 - massLog (aggregate k a f).1)

def localExcess (x y z : Mass) :=
  splitCharge x y z - 4*((x.1+y.1+z.1)*log 3 - triEntropy x.1 y.1 z.1)

theorem excess_swap (x y z : Mass) : localExcess x y z = localExcess y x z := by
  unfold localExcess triEntropy
  rw [charge_swap, add_comm x.1 y.1]
  ring

theorem excess_cycle (x y z : Mass) : localExcess x y z = localExcess z x y := by
  unfold localExcess triEntropy
  rw [charge_cycle, show x.1+y.1+z.1 = z.1+x.1+y.1 by ring]
  ring

theorem excess_succ (k a : ℕ) (f : Marks) :
    excess (k+1) a f =
      localExcess (aggregate k a f) (aggregate k (a+3^k) f) (aggregate k (a+3^k+3^k) f) +
      excess k a f + excess k (a+3^k) f + excess k (a+3^k+3^k) f := by
  unfold excess localExcess triEntropy
  rw [potential_succ, aggregate, Nat.cast_succ]
  simp only [Prod.fst_add]
  ring

variable {f : Marks} {a c : ℕ}
theorem excess_leaf (hf : Cut f c) (hl : ∀ i, (f i).1 ≤ 1) (a : ℕ) : excess 0 a f ≤ 0 := by
  have hn := good_total (hf.1 a)
  have h : massLog (f a).1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn (log_nonpos hn (hl a))
  simp only [excess, potential, energy, aggregate, Nat.cast_zero]
  linarith

theorem excess_outside (hf : Cut f c) (hl : ∀ i, (f i).1 ≤ 1)
    (k a : ℕ) (hout : c < a ∨ a+3^k ≤ c) : excess k a f ≤ 0 := by
  induction k generalizing a with
  | zero => exact excess_leaf hf hl a
  | succ k ih =>
    have hk : (0:ℕ) < 3^k := by positivity
    rw [pow_succ] at hout
    rw [excess_succ]
    have hg := aggregate_good hf.1 k
    have h₀ : localExcess (aggregate k a f) (aggregate k (a+3^k) f) (aggregate k (a+3^k+3^k) f) ≤ 0 := by
      apply sub_nonpos.mpr
      apply split_pure (hg _) (hg _) (hg _)
      rcases hout with h | h
      · exact Or.inl ⟨aggregate_minus hf h k, aggregate_minus hf (by omega) k,
          aggregate_minus hf (by omega) k⟩
      · exact Or.inr ⟨aggregate_plus hf (by omega), aggregate_plus hf (by omega),
          aggregate_plus hf (by omega)⟩
    exact add_nonpos (add_nonpos (add_nonpos h₀ (ih _ (by omega))) (ih _ (by omega))) (ih _ (by omega))

theorem terminal_excess (hf : Cut f c) (hl : ∀ i, (f i).1 ≤ 1) (k a : ℕ) :
    excess k a f ≤ 6*(aggregate k a f).1 := by
  induction k generalizing a with
  | zero => exact (excess_leaf hf hl a).trans (mul_nonneg (by norm_num) (good_total (hf.1 a)))
  | succ k ih =>
    have hk : (0:ℕ) < 3^k := by positivity
    have plus {j : ℕ} (h : j+3^k ≤ c) : PureMass (aggregate k j f) := Or.inr (aggregate_plus hf h)
    have minus {j : ℕ} (h : c < j) : PureMass (aggregate k j f) := Or.inl (aggregate_minus hf h k)
    have hg := aggregate_good hf.1 k
    have ho := excess_outside hf hl k
    have hlocal {i j l : ℕ} (hj : PureMass (aggregate k j f)) (hl' : PureMass (aggregate k l f)) :
        localExcess (aggregate k i f) (aggregate k j f) (aggregate k l f) ≤
          6 * ((aggregate k j f).1 + (aggregate k l f).1) := by
      apply sub_le_iff_le_add'.mpr
      exact split_terminal (hg _) (hg _) (hg _) hj hl'
    rw [excess_succ, aggregate]
    simp only [Prod.fst_add]
    rcases lt_or_ge c (a+3^k) with h | h
    · have hh := hlocal (i := a) (minus h) (minus (by omega : c < a+3^k+3^k))
      linarith only [hh, ih a, ho (a+3^k) (by omega), ho (a+3^k+3^k) (by omega)]
    rcases lt_or_ge c (a+3^k+3^k) with h' | h'
    · rw [excess_swap]
      have hh := hlocal (i := a+3^k) (plus (j := a) h) (minus h')
      linarith only [hh, ho a (by omega), ih (a+3^k), ho (a+3^k+3^k) (by omega)]
    · rw [excess_cycle]
      have hh := hlocal (i := a+3^k+3^k) (plus (j := a) h) (plus (j := a+3^k) h')
      linarith only [hh, ho a (by omega), ho (a+3^k) (by omega), ih (a+3^k+3^k)]

theorem potential_terminal (hf : Cut f c) (hl : ∀ i, (f i).1 ≤ 1) (k a : ℕ) :
    let T := (aggregate k a f).1
    potential k a f ≤ 4 * (k * log 3 * T - massLog T) + 6*T := by
  apply sub_le_iff_le_add'.mp
  exact terminal_excess hf hl k a
end OneExponent
