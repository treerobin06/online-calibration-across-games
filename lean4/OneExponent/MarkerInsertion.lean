import OneExponent.Hierarchy

/-! A balanced insertion at a vacant position increases the potential along
one path of the hierarchy. The leaf accounts for the new mass times its log. -/
noncomputable section
namespace OneExponent
variable {f g : Marks} {a i : ℕ} {m : ℝ}

def InsertMark (f g : Marks) (i : ℕ) (m : ℝ) : Prop :=
  f i = 0 ∧ g i = (m,m/2) ∧ ∀ j, j ≠ i → g j = f j

theorem unchanged_blocks (h : InsertMark f g i m) (k a : ℕ) (hout : i < a ∨ a+3^k ≤ i) :
    aggregate k a g = aggregate k a f ∧ potential k a g = potential k a f := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hout
    simp [aggregate, potential, energy, h.2.2 a (by omega)]
  | succ k ih =>
    have hk : (0:ℕ) < 3^k := by positivity
    rw [pow_succ] at hout
    obtain ⟨h₁,h₁'⟩ := ih a (by omega)
    obtain ⟨h₂,h₂'⟩ := ih (a+3^k) (by omega)
    obtain ⟨h₃,h₃'⟩ := ih (a+3^k+3^k) (by omega)
    simp only [aggregate, potential_succ, h₁, h₁', h₂, h₂', h₃, h₃', and_self]

theorem insert_path (hf : Cut f i) (h : InsertMark f g i m) (hm : 0 ≤ m) (k a : ℕ)
    (hlo : a ≤ i) (hhi : i < a+3^k) :
    aggregate k a g = aggregate k a f + (m,m/2) ∧
    potential k a f + (k:ℝ)*m/24 + 8192 * massLog m ≤ potential k a g := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hhi
    have he : a = i := by omega
    simp [aggregate, potential, energy, he, h.1, h.2.1, massLog]
  | succ k ih =>
    have hk : (0:ℕ) < 3^k := by positivity
    rw [pow_succ] at hhi
    have plus {j : ℕ} (h : j+3^k ≤ i) : PureMass (aggregate k j f) := Or.inr (aggregate_plus hf h)
    have minus {j : ℕ} (h : i < j) : PureMass (aggregate k j f) := Or.inl (aggregate_minus hf h k)
    have hg := aggregate_good hf.1 k
    have ho := unchanged_blocks h k
    rw [aggregate, aggregate, potential_succ, potential_succ, Nat.cast_succ]
    rcases lt_or_ge i (a+3^k) with h₁ | h₁
    · obtain ⟨ha, hp⟩ := ih a hlo h₁
      obtain ⟨hb, hq⟩ := ho (a+3^k) (by omega)
      obtain ⟨hc, hr⟩ := ho (a+3^k+3^k) (by omega)
      rw [ha, hb, hc, hq, hr]
      refine ⟨by abel, ?_⟩
      have hh := split_insert (hg a) (hg (a+3^k)) (hg (a+3^k+3^k)) (minus h₁) (minus (by omega)) hm
      linarith only [hp, hh]
    rcases lt_or_ge i (a+3^k+3^k) with h₂ | h₂
    · obtain ⟨ha, hp⟩ := ho a (by omega)
      obtain ⟨hb, hq⟩ := ih (a+3^k) h₁ h₂
      obtain ⟨hc, hr⟩ := ho (a+3^k+3^k) (by omega)
      rw [ha, hb, hc, hp, hr]
      refine ⟨by abel, ?_⟩
      rw [charge_swap, charge_swap (aggregate k a f) (aggregate k (a+3^k) f + _)]
      have hh := split_insert (hg (a+3^k)) (hg a) (hg (a+3^k+3^k)) (plus h₁) (minus h₂) hm
      linarith only [hq, hh]
    · obtain ⟨ha, hp⟩ := ho a (by omega)
      obtain ⟨hb, hq⟩ := ho (a+3^k) (by omega)
      obtain ⟨hc, hr⟩ := ih (a+3^k+3^k) h₂ (by omega)
      rw [ha, hb, hc, hp, hq]
      refine ⟨by abel, ?_⟩
      rw [charge_cycle, charge_cycle (aggregate k a f) (aggregate k (a+3^k) f) (_ + _)]
      have hh := split_insert (hg (a+3^k+3^k)) (hg a) (hg (a+3^k)) (plus h₁) (plus h₂) hm
      linarith only [hr, hh]

theorem aggregate_zero (k a : ℕ) : aggregate k a (0 : Marks) = 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [aggregate, ih]

theorem potential_zero (k a : ℕ) : potential k a (0 : Marks) = 0 := by
  induction k generalizing a with
  | zero => simp [potential, energy, aggregate, massLog]
  | succ k ih => simp [potential_succ, aggregate_zero, ih, splitCharge]
end OneExponent
