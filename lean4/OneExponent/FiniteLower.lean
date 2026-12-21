import OneExponent.SeparatedBlocks
import OneExponent.FourGames

/-! # The midpoint construction and its finite-horizon lower bound -/
noncomputable section
namespace OneExponent

/-! Appendix C. The grid embedding and propagation of a uniform directional
promise through the same substitution used to prove supermultiplicativity. -/
section ProtectedWords
open scoped Classical
variable {n m T : ℕ} {α β : ℝ}

def directional (ξ : ℝ) : Word n → Prop
  | .stop => True
  | .mix _ u v => directional ξ u ∧ directional ξ v
  | .emit i w => ξ ≤ up i w ∧ ξ ≤ down i w ∧ directional ξ w

def meanGrid (i : Fin n) : Price :=
  ⟨1/4 + i.val / (2*(n:ℝ)), by
    have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
    have hp : 0 < n := Nat.zero_lt_of_lt i.isLt
    have hh : (i.val:ℝ)/(2*n) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    constructor <;> first | positivity | linarith⟩

theorem mean_grid_band (i : Fin n) : 1/4 ≤ (meanGrid i).val ∧ (meanGrid i).val ≤ 3/4 := by
  have hp : 0 < n := Nat.zero_lt_of_lt i.isLt
  have h : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have hh : (i.val:ℝ)/(2*n) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨le_add_of_nonneg_right (by positivity), by simp only [meanGrid]; linarith⟩

theorem mean_grid_gap {i j : Fin n} (h : i < j) :
    (meanGrid i).val + 6 * radius n ≤ (meanGrid j).val := by
  have hp : 0 < n := Nat.zero_lt_of_lt i.isLt
  have he : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  simp only [meanGrid, radius]
  rw [show 6 * (1/(12*(n:ℝ))) = 1/(2*n) by field_simp; ring, add_assoc, ← add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))

theorem grid_protected (w : Word n) (hw : directional α w) :
    protectedWord meanGrid (radius n) α w := by
  induction w with
  | stop => trivial
  | mix p u v ih jh => exact ⟨ih hw.1, jh hw.2⟩
  | emit i w ih =>
    exact ⟨(mean_grid_band i).1, (mean_grid_band i).2,
      hw.1.trans (survival_weaken (fun _ h => mean_grid_gap h) _),
      hw.2.1.trans (survival_weaken (fun _ h => mean_grid_gap h) _), ih hw.2.2⟩

theorem directional_lower (hn : 0 < n) (hα : 0 ≤ α) (w : Word n) (hw : directional α w)
    (ht : maxVisits w * n^2 ≤ T) : α*n*meanVisits w/384 ≤ F T :=
  separated_blocks meanGrid hn hα w (grid_protected w hw) ht

theorem direction_block (ha : 0 ≤ α) (hb : 0 ≤ β) (i : Fin n) (t : Word n)
    (b w : Word m) (h₁ : α ≤ up i t) (h₂ : α ≤ down i t)
    (ht : directional (α*β) (substitute b t)) (hw : directional β w) :
    directional (α*β) (block i (substitute b t) w) := by
  induction w with
  | stop => exact ht
  | mix p u v ih jh => exact ⟨ih hw.1, jh hw.2⟩
  | emit j w ih =>
    rw [block, directional]
    have hp : α ≤ up (digit i j) (substitute b t) := h₁.trans
      (surv_substitute b t _ _ (fun _ h l => digit_across h j l))
    have hm : α ≤ down (digit i j) (substitute b t) := h₂.trans
      (surv_substitute b t _ _ (fun _ h l => digit_across h l j))
    rw [directional] at hw
    simp only [up, down, surv_block, digit_within] at hp hm hw ⊢
    refine ⟨?_, ?_, ih hw.2.2⟩
    · rw [mul_comm α β]
      exact mul_le_mul hw.1 hp ha (hb.trans hw.1)
    · rw [mul_comm α β]
      exact mul_le_mul hw.2.1 hm ha (hb.trans hw.2.1)

theorem direction_substitute (ha : 0 ≤ α) (hb : 0 ≤ β) (w : Word n) (b : Word m)
    (hw : directional α w) (he : directional β b) : directional (α*β) (substitute b w) := by
  induction w with
  | stop => trivial
  | mix p u v ih jh => exact ⟨ih hw.1, jh hw.2⟩
  | emit i w ih => exact direction_block ha hb i w b b hw.1 hw.2.1 (ih hw.2.2) he

theorem counts_block (i : Fin n) (t : Word (n*m)) (w : Word m) :
    maxVisits (block i t w) = maxVisits w + maxVisits t ∧
    meanVisits (block i t w) = meanVisits w + meanVisits t := by
  induction w with
  | stop => simp [block, maxVisits, meanVisits, score]
  | emit j w ih =>
    simp only [meanVisits, block, maxVisits, score] at ih ⊢
    rw [ih.1, ih.2, add_assoc, add_assoc]
    exact ⟨rfl, rfl⟩
  | mix p u v ih jh =>
    simp only [meanVisits, block, maxVisits, score] at ih jh ⊢
    rw [ih.1, ih.2, jh.1, jh.2, max_add_add_right]
    exact ⟨rfl, by ring⟩

theorem counts_substitute (w : Word n) (b : Word m) :
    maxVisits (substitute b w) = maxVisits w * maxVisits b ∧
    meanVisits (substitute b w) = meanVisits w * meanVisits b := by
  induction w with
  | stop => simp [substitute, maxVisits, meanVisits, score]
  | emit i w ih =>
    rw [substitute, (counts_block _ _ _).1, (counts_block _ _ _).2, ih.1, ih.2]
    simp [maxVisits, meanVisits, score, add_mul]
  | mix p u v ih jh =>
    simp only [meanVisits, substitute, maxVisits, score] at ih jh ⊢
    rw [ih.1, ih.2, jh.1, jh.2, max_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact ⟨rfl, by ring⟩

end ProtectedWords

/-! A direct application of Appendix C. A string of midpoint queries has
a uniform half-probability of protecting either direction. Nesting eight
queries per digit gives a concrete exponent strictly above one half. -/
section Midpoint
open Real
open scoped Classical
variable {n : ℕ}

def middleIndex (l d : ℕ) (h : l + 2^(d+1) ≤ n) : Fin n :=
  ⟨l+2^d, by have hp := Nat.two_pow_pos d; rw [pow_succ] at h; omega⟩

def midpointWord (n : ℕ) : (d l : ℕ) → l + 2^d ≤ n → Word n
  | 0, _, _ => .stop
  | d+1, l, h => .emit (middleIndex l d h) (.mix halfPrice
      (midpointWord n d l (by rw [pow_succ] at h; omega))
      (midpointWord n d (l+2^d) (by rw [pow_succ] at h; omega)))

theorem midpoint_range (d l : ℕ) (h : l + 2^d ≤ n) (P : Fin n → Prop)
    (hp : ∀ j, l < j.val → j.val < l + 2^d → P j) :
    surv P (midpointWord n d l h) = 1 := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
    have hpt := Nat.two_pow_pos d
    have hmid : P (middleIndex l d h) := by
      apply hp <;> simp only [middleIndex, pow_succ] <;> omega
    have hu : l + 2^d ≤ n := by rw [pow_succ] at h; omega
    have hv : l+2^d + 2^d ≤ n := by rw [pow_succ] at h; omega
    rw [midpointWord, surv, if_pos hmid, surv,
      ih l hu (fun j ha hb => hp j ha (by rw [pow_succ]; omega)),
      ih (l+2^d) hv (fun j ha hb => hp j (by omega) (by rw [pow_succ]; omega))]
    ring

theorem midpoint_directions (d l : ℕ) (h : l + 2^d ≤ n) :
    directional (1/2) (midpointWord n d l h) := by
  induction d generalizing l with
  | zero => trivial
  | succ d ih =>
    have hu : l + 2^d ≤ n := by rw [pow_succ] at h; omega
    have hv : l+2^d + 2^d ≤ n := by rw [pow_succ] at h; omega
    let i := middleIndex l d h
    have h₁ := midpoint_range (n := n) d (l+2^d) hv (fun j => i < j) (fun _ a _ => a)
    have h₂ := midpoint_range (n := n) d l hu (fun j => j < i) (fun _ _ a => a)
    rw [midpointWord, directional]
    refine ⟨?_, ?_, ih l hu, ih (l+2^d) hv⟩
    · unfold up
      rw [surv, h₁]
      have he := (surv_bounds (fun j => i < j) (midpointWord n d l hu)).1
      simp only [halfPrice]
      dsimp only [i] at he
      linarith
    · unfold down
      rw [surv, h₂]
      have he := (surv_bounds (fun j => j < i) (midpointWord n d (l+2^d) hv)).1
      simp only [halfPrice]
      dsimp only [i] at he
      linarith

theorem midpoint_counts (d l : ℕ) (h : l + 2^d ≤ n) :
    maxVisits (midpointWord n d l h) = d ∧ meanVisits (midpointWord n d l h) = d := by
  induction d generalizing l with
  | zero => simp [midpointWord, maxVisits, meanVisits, score]
  | succ d ih =>
    have hu : l + 2^d ≤ n := by rw [pow_succ] at h; omega
    have hv : l+2^d + 2^d ≤ n := by rw [pow_succ] at h; omega
    obtain ⟨h₁, h₂⟩ := ih l hu
    obtain ⟨h₃, h₄⟩ := ih (l+2^d) hv
    unfold meanVisits at h₂ h₄ ⊢
    rw [midpointWord, maxVisits, maxVisits, h₁, h₃, score, score, h₂, h₄, Nat.cast_succ]
    exact ⟨by omega, by ring⟩

/-- Each digit has 2^8 slots and contributes eight visits. -/
def octet : Word 256 := midpointWord 256 8 0 (by decide)

def nestedMidpoints : (k : ℕ) → Word (256^k)
  | 0 => .emit 0 .stop
  | k+1 => substitute octet (nestedMidpoints k)

theorem nested_directions (k : ℕ) :
    directional ((1/2)^k) (nestedMidpoints k) := by
  induction k with
  | zero => simp [nestedMidpoints, directional, up, down, surv]
  | succ k ih =>
    rw [pow_succ (1/2:ℝ) k, nestedMidpoints]
    exact direction_substitute (by positivity) (by norm_num) (nestedMidpoints k) octet ih
      (midpoint_directions (n := 256) 8 0 (by decide))

theorem nested_counts (k : ℕ) :
    maxVisits (nestedMidpoints k) = 8^k ∧ meanVisits (nestedMidpoints k) = (8:ℝ)^k := by
  have hc : maxVisits octet = 8 ∧ meanVisits octet = (8:ℝ) := by
    simpa only [Nat.cast_ofNat] using (midpoint_counts (n := 256) 8 0 (by decide))
  induction k with
  | zero => simp [nestedMidpoints, maxVisits, meanVisits, score]
  | succ k ih =>
    rw [nestedMidpoints, (counts_substitute _ _).1, (counts_substitute _ _).2, ih.1, ih.2,
      hc.1, hc.2, pow_succ, pow_succ]
    exact ⟨rfl, rfl⟩

end Midpoint

/-! A concrete finite-horizon benchmark independent of both transfer bounds
and of the numerical certificates. Each nesting multiplies the time cost
by 8 · 256² = 2^19 and the guaranteed gain by 8 · 256 / 2 = 2^10. -/
section FiniteLower
open Real

theorem lower_on_powers {k T : ℕ} (h : ((2:ℕ)^19)^k ≤ T) :
    ((2:ℝ)^10)^k / 384 ≤ F T := by
  have ht : maxVisits (nestedMidpoints k) * (256^k)^2 ≤ T := by
    rw [(nested_counts k).1, ← pow_mul, Nat.mul_comm k 2, pow_mul, ← mul_pow]
    exact h
  have hb := directional_lower (by positivity : 0 < 256^k) (by positivity : (0:ℝ) ≤ (1/2)^k)
    (nestedMidpoints k) (nested_directions k) ht
  rw [Nat.cast_pow, Nat.cast_ofNat, (nested_counts k).2, ← mul_pow, ← mul_pow,
    show (1/2:ℝ)*256*8 = 2^10 by norm_num] at hb
  exact hb

theorem power_rounding (T : ℕ) :
    (T:ℝ)^((10:ℝ)/19) ≤ ((2:ℝ)^10)^(Nat.log (2^19) T) * 2^10 := by
  let k := Nat.log (2^19) T
  have h : (T:ℝ) ≤ ((2:ℝ)^19)^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)^19) T).le
  apply (rpow_le_rpow (Nat.cast_nonneg _) h (by norm_num : (0:ℝ) ≤ 10/19)).trans_eq
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← rpow_natCast _ 19, ← rpow_mul (by positivity),
    show (↑(19:ℕ):ℝ) * (10/19) = ↑(10:ℕ) by norm_num, rpow_natCast, ← pow_mul,
    Nat.mul_comm, pow_mul, pow_succ]

theorem midpoint_lower {T : ℕ} (ht : 0 < T) :
    (T:ℝ)^((10:ℝ)/19) / (384 * 2^10) ≤ F T := by
  have h := lower_on_powers (Nat.pow_log_le_self (2^19) ht.ne')
  apply le_trans _ h
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith only [power_rounding T]

theorem midpoint_lower_games {T : ℕ} (ht : 0 < T) :
    let b := (T:ℝ)^((10:ℝ)/19) / (384 * 2^10)
    b ≤ F T ∧ b ≤ B T ∧ b ≤ O T ∧ b ≤ V T := by
  have h := midpoint_lower ht
  have ho := h.trans (fractional_le_oblivious T)
  exact ⟨h, h.trans (fractional_le_bayes T), ho, ho.trans (oblivious_le_adaptive T)⟩

end FiniteLower

end OneExponent
