import OneExponent.LowerTransfer
import OneExponent.Fractional

/-! # Expected progress in a block of independent trials -/
noncomputable section
namespace OneExponent

/-! Appendix C. A visit generates a fresh block of independent binary trials.
The fourth moment below is computed for every block length, with the correction
from the fourth cumulant of a single trial. -/
section BlockTrials
open Finset Real

variable {α β : Type}

def Lottery.bind : Lottery α → (α → Lottery β) → Lottery β
  | .pure a, f => f a
  | .mix w u v, f => .mix w (u.bind f) (v.bind f)

def Lottery.All : Lottery α → (α → Prop) → Prop
  | .pure a, P => P a
  | .mix _ u v, P => u.All P ∧ v.All P

theorem avg_bind (Q : Lottery α) (f : α → Lottery β) (g : β → ℝ) :
    (Q.bind f).avg g = Q.avg (fun a => (f a).avg g) := by
  induction Q with
  | pure => rfl
  | mix p u v ih jh => rw [Lottery.bind, Lottery.avg, ih, jh, Lottery.avg]

theorem all_bind (Q : Lottery α) (f : α → Lottery β) (P : β → Prop) :
    (Q.bind f).All P ↔ Q.All (fun a => (f a).All P) := by
  induction Q with
  | pure => rfl
  | mix p u v ih jh => rw [Lottery.bind, Lottery.All, ih, jh, Lottery.All]

theorem all_map (Q : Lottery α) (f : α → β) (P : β → Prop) :
    (Q.map f).All P ↔ Q.All (fun a => P (f a)) := by
  induction Q with
  | pure => rfl
  | mix p u v ih jh => rw [Lottery.map, Lottery.All, ih, jh, Lottery.All]

theorem all_mono (Q : Lottery α) {P R : α → Prop} (h : Q.All P) (hr : ∀ a, P a → R a) :
    Q.All R := by
  induction Q with
  | pure a => exact hr a h
  | mix p u v ih jh => exact ⟨ih h.1, jh h.2⟩

theorem avg_le_all (Q : Lottery α) {P : α → Prop} (h : Q.All P)
    {f : α → ℝ} {c : ℝ} (hc : ∀ a, P a → f a ≤ c) : Q.avg f ≤ c := by
  induction Q with
  | pure a => exact hc a h
  | mix p u v ih jh =>
    rw [Lottery.avg]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih h.1) (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (jh h.2) p.property.1)).trans_eq (by ring)

theorem avg_add (Q : Lottery α) (f g : α → ℝ) :
    Q.avg (fun a => f a + g a) = Q.avg f + Q.avg g := by
  induction Q with
  | pure => rfl
  | mix p u v ih jh => rw [Lottery.avg, ih, jh, Lottery.avg, Lottery.avg]; ring

theorem avg_sub (Q : Lottery α) (f g : α → ℝ) :
    Q.avg (fun a => f a - g a) = Q.avg f - Q.avg g := by
  induction Q with
  | pure => rfl
  | mix p u v ih jh => rw [Lottery.avg, ih, jh, Lottery.avg, Lottery.avg]; ring

theorem avg_div (Q : Lottery α) (f : α → ℝ) (c : ℝ) :
    Q.avg (fun a => f a / c) = Q.avg f / c := by
  simp only [div_eq_inv_mul, avg_mul]

theorem avg_sq (Q : Lottery α) (f : α → ℝ) :
    (Q.avg (fun a => |f a|))^2 ≤ Q.avg (fun a => f a ^ 2) := by
  let c := Q.avg (fun a => |f a|)
  have h := le_avg Q (f := fun a => f a ^ 2 - 2*c*|f a| + c^2)
    (c := 0) (fun a => by
      change 0 ≤ f a ^ 2 - 2*c*|f a| + c^2
      rw [← sq_abs (f a)]
      nlinarith only [sq_nonneg (|f a| - c)])
  rw [avg_add, avg_sub, avg_mul, avg_const] at h
  dsimp only [c] at h
  linarith

/-- A pointwise quartic minorant for the absolute value. -/
theorem abs_quartic {u : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    3*u^2*x^2 ≤ x^4 + 2*u^3*|x| := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-u)))
    (add_nonneg (abs_nonneg x) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu))
  have hh : 3*u^2*|x|^2 ≤ |x|^4 + 2*u^3*|x| := by linarith only [h]
  rwa [show |x|^4 = x^4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul],
    sq_abs] at hh

theorem abs_from_moments (Q : Lottery α) (f : α → ℝ) {v : ℝ}
    (hv : 0 < v) (h₂ : Q.avg (fun a => f a ^ 2) = v)
    (h₄ : Q.avg (fun a => f a ^ 4) ≤ 3*v^2) :
    sqrt (v/3) ≤ Q.avg (fun a => |f a|) := by
  let t := sqrt (v/3)
  have ht : 0 < t := by unfold t; positivity
  have he : v = 3*t^2 := by unfold t; rw [sq_sqrt (by positivity)]; ring
  have h := avg_mono Q (fun a => abs_quartic (by positivity : 0 ≤ 3*t) (f a))
  rw [avg_mul, avg_add, avg_mul, h₂] at h
  rw [he] at h h₄
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 54*t^3 by positivity)
  change 54*t^3*t ≤ _
  linarith only [h, h₄]

abbrev Bits := List Bool
def trials (p : Price) : ℕ → Lottery Bits
  | 0 => .pure []
  | k+1 => (trials p k).bind (fun xs => .mix p (.pure (false::xs)) (.pure (true::xs)))

theorem trials_length (p : Price) (k : ℕ) : (trials p k).All (fun xs => xs.length = k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [trials, all_bind]
    apply all_mono _ ih
    intro xs hx
    simp [Lottery.All, hx]

theorem trials_avg (p : Price) (k : ℕ) (f : Bits → ℝ) :
    (trials p (k+1)).avg f =
      (trials p k).avg (fun xs => (1-p.val) * f (false::xs) + p.val * f (true::xs)) := by
  rw [trials, avg_bind]
  rfl

def noise (p : Price) : Bits → ℝ
  | [] => 0
  | b::xs => bitValue b - p.val + noise p xs

def trialVar (p : Price) := p.val * (1-p.val)

theorem block_moments (p : Price) (k : ℕ) :
    (trials p k).avg (noise p) = 0 ∧
    (trials p k).avg (fun xs => noise p xs ^ 2) = k * trialVar p ∧
    (trials p k).avg (fun xs => noise p xs ^ 4) =
      3 * ((k:ℝ) * trialVar p)^2 + k * bernoulliCumulant p.val := by
  induction k with
  | zero => simp [trials, Lottery.avg, noise]
  | succ k ih =>
    obtain ⟨h₁, h₂, h₄⟩ := ih
    have l₁ (xs : Bits) :
        (1-p.val) * noise p (false::xs) + p.val * noise p (true::xs) = noise p xs := by
      simp [noise, bitValue]; ring
    have l₂ (xs : Bits) :
        (1-p.val) * noise p (false::xs)^2 + p.val * noise p (true::xs)^2 =
          noise p xs^2 + trialVar p := by simp [noise, bitValue, trialVar]; ring
    have l₄ (xs : Bits) :
        (1-p.val) * noise p (false::xs)^4 + p.val * noise p (true::xs)^4 =
          noise p xs^4 + 6*trialVar p*noise p xs^2 +
          4*trialVar p*(1-2*p.val)*noise p xs +
          (3 * trialVar p^2 + bernoulliCumulant p.val) := by
      simp [noise, bitValue, trialVar, bernoulliCumulant]
      ring
    simp only [trials_avg, l₁, l₂, l₄, avg_add, avg_mul, avg_const, h₁, h₂, h₄,
      Nat.cast_succ]
    constructor
    · trivial
    constructor <;> ring

theorem block_noise_lower (p : Price) (hl : 1/4 ≤ p.val) (hu : p.val ≤ 3/4)
    {m : ℕ} (hm : 0 < m) :
    (m:ℝ)/4 ≤ (trials p (m^2)).avg (fun xs => |noise p xs|) := by
  have hv : 3/16 ≤ trialVar p := (bernoulli_variance hl hu).1
  obtain ⟨_, h₂, h₄⟩ := block_moments p (m^2)
  have hp : 0 < trialVar p := by linarith
  have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (m^2))
    (bernoulli_fourth_cumulant_nonpos hl hu)
  refine le_trans ?_ (abs_from_moments _ _ (by positivity) h₂ (h₄.trans_le (by linarith)))
  apply le_sqrt_of_sq_le
  rw [Nat.cast_pow]
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (m:ℝ))]

end BlockTrials

/-! Appendix C. Predictable fractional bets in a Bernoulli block. Each bet
can depend on all earlier bits. The variance estimate uses squared weights
before replacing them by the weights themselves. -/
section Predictable
open Finset Real

abbrev Bet := Bits → ℝ
def nextBet (w : Bet) (b : Bool) : Bet := fun xs => w (b::xs)

def stake (w : Bet) : Bits → ℝ
  | [] => 0
  | b::xs => w [] + stake (nextBet w b) xs

def gain (w : Bet) (p : Price) : Bits → ℝ
  | [] => 0
  | b::xs => w [] * (bitValue b - p.val) + gain (nextBet w b) p xs

theorem stake_nonneg {w : Bet} (h : ∀ l, 0 ≤ w l) (xs : Bits) : 0 ≤ stake w xs := by
  induction xs generalizing w with
  | nil => exact le_rfl
  | cons b xs ih => exact add_nonneg (h []) (ih (w := nextBet w b) (fun l => h (b::l)))

theorem gain_split (w : Bet) (p r : Price) (xs : Bits) :
    gain w r xs = gain w p xs + (p.val-r.val)*stake w xs := by
  induction xs generalizing w with
  | nil => simp [gain, stake]
  | cons b xs ih => rw [gain, gain, stake, ih]; ring

theorem gain_append (w : Bet) (r : Price) (xs ys : Bits) :
    gain w r (xs ++ ys) = gain w r xs + gain (fun l => w (xs ++ l)) r ys := by
  induction xs generalizing w with
  | nil => simp [gain]
  | cons b xs ih =>
    rw [List.cons_append, gain, gain, ih, add_assoc]
    rfl

theorem gain_one (p : Price) (xs : Bits) : gain (fun _ => 1) p xs = noise p xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [gain, noise, one_mul]
    exact congrArg _ ih

theorem stake_length (xs : Bits) : stake (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => simp [stake]
  | cons b xs ih =>
    rw [stake, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    exact congrArg (· + 1) ih

theorem avg_length (p : Price) (k : ℕ) : (trials p k).avg (fun xs => (xs.length:ℝ)) = k := by
  induction k with
  | zero => simp [trials, Lottery.avg]
  | succ k ih =>
    rw [trials_avg]
    simp only [List.length_cons, Nat.cast_succ, avg_add, avg_mul, avg_const, ih]
    ring

theorem fair_gain (p : Price) (k : ℕ) (w : Bet) : (trials p k).avg (gain w p) = 0 := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [trials_avg]
    simp only [gain, bitValue, Bool.false_eq_true, if_false, if_true, avg_add, avg_mul, avg_const, ih]
    ring

theorem expected_gain (p r : Price) (k : ℕ) (w : Bet) :
    (trials p k).avg (gain w r) = (p.val-r.val) * (trials p k).avg (stake w) := by
  rw [show gain w r = fun xs => gain w p xs + (p.val-r.val)*stake w xs from
    funext (gain_split w p r), avg_add, fair_gain, avg_mul, zero_add]

theorem centered_shift (p : Price) (k : ℕ) (w : Bet) (u : ℝ) :
    (trials p k).avg (fun xs => (u + gain w p xs)^2) =
      u^2 + (trials p k).avg (fun xs => gain w p xs^2) := by
  simp only [add_sq, avg_add, avg_const, avg_mul, fair_gain, mul_zero, add_zero]

theorem predictable_second (p : Price) (k : ℕ) (w : Bet) :
    (trials p k).avg (fun xs => gain w p xs ^ 2) =
      trialVar p * (trials p k).avg (stake (fun l => (w l)^2)) := by
  induction k generalizing w with
  | zero => simp [trials, Lottery.avg, stake, gain]
  | succ k ih =>
    rw [trials_avg, trials_avg]
    simp only [gain, bitValue, Bool.false_eq_true, if_false, if_true, stake, avg_add, avg_mul,
      centered_shift, avg_const, ih]
    unfold nextBet trialVar
    ring

theorem stake_sq_le {w : Bet} (hw : ∀ l, 0 ≤ w l ∧ w l ≤ 1) (xs : Bits) :
    stake (fun l => (w l)^2) xs ≤ stake w xs := by
  induction xs generalizing w with
  | nil => exact le_rfl
  | cons b xs ih =>
    rw [stake, stake]
    exact add_le_add (by nlinarith [(hw []).1, (hw []).2])
      (ih (w := nextBet w b) (fun l => hw (b::l)))

theorem far_noise_upper (p : Price) (m : ℕ) {w : Bet} (hw : ∀ l, 0 ≤ w l ∧ w l ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hwgt : (trials p (m^2)).avg (stake w) = (m:ℝ)^2*a) :
    (trials p (m^2)).avg (fun xs => |gain w p xs|) ≤ m * sqrt a / 2 := by
  have hp : 0 ≤ trialVar p := mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)
  have hu : trialVar p ≤ 1/4 := by unfold trialVar; nlinarith [sq_nonneg (p.val - 1/2)]
  have h := avg_sq (trials p (m^2)) (gain w p)
  rw [predictable_second] at h
  have h₁ := avg_mono (trials p (m^2)) (stake_sq_le hw)
  rw [hwgt] at h₁
  have h₂ := (h.trans (mul_le_mul_of_nonneg_left h₁ hp)).trans
    (mul_le_mul_of_nonneg_right hu (mul_nonneg (sq_nonneg _) ha))
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, mul_pow, sq_sqrt ha]
  linarith

end Predictable

/-! Appendix C. At near prices the block may use the sign of its realized
increment. At far prices its sign is fixed by the mean before any trials. -/
section VisitGain
open Finset Real
abbrev Forecast (ι : Type) [Fintype ι] := Bits → Law ι
variable {ι : Type} [Fintype ι]

def wager (z : Forecast ι) (i : ι) : Bet := fun l => (z l).prob i

def pooled (z : Forecast ι) (S : Finset ι) : Bet := fun l => ∑ i ∈ S, wager z i l

theorem pooled_range (z : Forecast ι) (S : Finset ι) (l : Bits) :
    0 ≤ pooled z S l ∧ pooled z S l ≤ 1 := by
  have h : ∀ i, 0 ≤ wager z i l := (z l).nonneg
  exact ⟨sum_nonneg (fun i _ => h i), (sum_le_univ_sum_of_nonneg h).trans_eq (z l).total⟩

theorem gain_pool (z : Forecast ι) (S : Finset ι) (p : Price) (xs : Bits) :
    ∑ i ∈ S, gain (wager z i) p xs = gain (pooled z S) p xs := by
  induction xs generalizing z with
  | nil => simp [gain]
  | cons b xs ih =>
    simp only [gain, sum_add_distrib, ← sum_mul]
    exact congrArg (_ + ·) (ih (fun l => z (b::l)))

theorem stake_pool (z : Forecast ι) (S : Finset ι) (xs : Bits) :
    ∑ i ∈ S, stake (wager z i) xs = stake (pooled z S) xs := by
  induction xs generalizing z with
  | nil => simp [stake]
  | cons b xs ih =>
    simp only [stake, sum_add_distrib]
    exact congrArg (_ + ·) (ih (fun l => z (b::l)))

theorem pool_all (z : Forecast ι) : pooled z univ = (fun _ => 1) := funext (fun l => (z l).total)

def oriented (h : ℝ) (p r : Price) (x : ℝ) :=
  if |p.val-r.val| ≤ h then |x| else if r.val ≤ p.val then x else -x

def visitScore (h : ℝ) (p : Price) (r : ι → Price) (z : Forecast ι) (xs : Bits) :=
  ∑ i, oriented h p (r i) (gain (wager z i) (r i) xs)

theorem near_price_sum (p : Price) (r : ι → Price) (z : Forecast ι) (xs : Bits)
    {h : ℝ} (S : Finset ι) (hs : ∀ i ∈ S, |p.val-(r i).val| ≤ h) :
    |gain (pooled z S) p xs| ≤
      (∑ i ∈ S, oriented h p (r i) (gain (wager z i) (r i) xs)) + h * stake (pooled z S) xs := by
  rw [← gain_pool, ← stake_pool, mul_sum, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hn := stake_nonneg (w := wager z i) (fun l => (z l).nonneg i) xs
  rw [oriented, if_pos (hs i hi), gain_split _ p (r i)]
  have hh := abs_sub (gain (wager z i) p xs + (p.val-(r i).val) * stake (wager z i) xs)
    ((p.val-(r i).val) * stake (wager z i) xs)
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg hn] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hs i hi) hn))

theorem avg_neg {α : Type} (Q : Lottery α) (f : α → ℝ) :
    Q.avg (fun a => -f a) = -Q.avg f := by
  simpa using avg_mul Q (-1) f

theorem far_price_sum (p : Price) (r : ι → Price) (z : Forecast ι) (k : ℕ)
    {h : ℝ} (S : Finset ι) (hs : ∀ i ∈ S, h < |p.val-(r i).val|) :
    h * (trials p k).avg (stake (pooled z S)) ≤
      (trials p k).avg (fun xs => ∑ i ∈ S, oriented h p (r i) (gain (wager z i) (r i) xs)) := by
  rw [show stake (pooled z S) = fun xs => ∑ i ∈ S, stake (wager z i) xs from
    funext (fun xs => (stake_pool z S xs).symm), avg_finset, avg_finset, mul_sum]
  apply sum_le_sum
  intro i hi
  have hn := le_avg (trials p k) (stake_nonneg (w := wager z i) (fun l => (z l).nonneg i))
  apply (mul_le_mul_of_nonneg_right (hs i hi).le hn).trans
  simp only [oriented, if_neg (not_le.mpr (hs i hi))]
  by_cases hr : (r i).val ≤ p.val
  · simp only [if_pos hr, expected_gain, abs_of_nonneg (sub_nonneg.mpr hr), le_refl]
  · simp only [if_neg hr, abs_of_nonpos (sub_nonpos.mpr (not_le.mp hr).le)]
    rw [avg_neg, expected_gain]
    exact le_of_eq (by ring)

variable [DecidableEq ι]

theorem pool_partition (p : Price) (z : Forecast ι) (S : Finset ι) (xs : Bits) :
    gain (pooled z S) p xs + gain (pooled z Sᶜ) p xs = noise p xs ∧
    stake (pooled z S) xs + stake (pooled z Sᶜ) xs = xs.length := by
  rw [← gain_pool, ← gain_pool, sum_add_sum_compl, gain_pool, pool_all, gain_one,
    ← stake_pool, ← stake_pool, sum_add_sum_compl, stake_pool, pool_all, stake_length]
  exact ⟨rfl, rfl⟩

/-- Near and far bounds retain the same expected far mass. -/
theorem visit_estimates (p : Price) (r : ι → Price) (z : Forecast ι) (k : ℕ)
    (h : ℝ) :
    ∃ w : Bet, (∀ l, 0 ≤ w l ∧ w l ≤ 1) ∧
      h * (trials p k).avg (stake w) ≤ (trials p k).avg (visitScore h p r z) ∧
      (trials p k).avg (fun xs => |noise p xs|) -
        (trials p k).avg (fun xs => |gain w p xs|) -
        h * (k - (trials p k).avg (stake w)) + h * (trials p k).avg (stake w) ≤
        (trials p k).avg (visitScore h p r z) := by
  let S := univ.filter (fun i => |p.val-(r i).val| ≤ h)
  have hs : ∀ i ∈ S, |p.val-(r i).val| ≤ h := fun _ hi => (mem_filter.mp hi).2
  have hf : ∀ i ∈ Sᶜ, h < |p.val-(r i).val| := by
    intro i hi
    exact lt_of_not_ge (fun hh => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, hh⟩))
  let W := pooled z Sᶜ
  let G (I : Finset ι) (xs : Bits) := ∑ i ∈ I, oriented h p (r i) (gain (wager z i) (r i) xs)
  have hadd : visitScore h p r z = fun xs => G S xs + G Sᶜ xs :=
    funext (fun _ => (sum_add_sum_compl _ _).symm)
  have h₁ : 0 ≤ (trials p k).avg (G S) := by
    apply le_avg
    intro xs
    apply sum_nonneg
    intro i hi
    rw [oriented, if_pos (hs i hi)]
    exact abs_nonneg _
  have h₂ : h * (trials p k).avg (stake W) ≤ (trials p k).avg (G Sᶜ) :=
    far_price_sum p r z k Sᶜ hf
  have h₃ (xs : Bits) : |noise p xs| ≤ G S xs + h * ((xs.length:ℝ) - stake W xs) + |gain W p xs| := by
    obtain ⟨ha, hb⟩ := pool_partition p z S xs
    rw [← ha, ← hb, add_sub_cancel_right]
    exact (abs_add_le _ _).trans (add_le_add (near_price_sum p r z xs S hs) le_rfl)
  have h₄ := avg_mono (trials p k) h₃
  rw [avg_add, avg_add, avg_mul, avg_sub, avg_length] at h₄
  refine ⟨W, pooled_range z _, ?_⟩
  rw [hadd, avg_add]
  exact ⟨h₂.trans (le_add_of_nonneg_left h₁), by linarith⟩

theorem visit_gain (p : Price) (r : ι → Price) (z : Forecast ι) {m : ℕ} (hm : 0 < m)
    (hl : 1/4 ≤ p.val) (hu : p.val ≤ 3/4) :
    (m:ℝ)/96 ≤ (trials p (m^2)).avg (visitScore (1/(12*m)) p r z) := by
  let h := 1/(12*(m:ℝ))
  obtain ⟨w, hw, h₁, h₂⟩ := visit_estimates p r z (m^2) h
  let a := (trials p (m^2)).avg (stake w) / (m:ℝ)^2
  have ha : 0 ≤ a := div_nonneg (le_avg _ (stake_nonneg (fun l => (hw l).1))) (sq_nonneg _)
  have he : (trials p (m^2)).avg (stake w) = (m:ℝ)^2 * a :=
    (mul_div_cancel₀ _ (by positivity : (m:ℝ)^2 ≠ 0)).symm
  have hv := far_noise_upper p m hw ha he
  have hlb := block_noise_lower p hl hu hm
  have he₁ : h * (trials p (m^2)).avg (stake w) = m*a/12 := by
    rw [he]; unfold h; field_simp; ring
  have he₂ : h * (↑(m^2) - (trials p (m^2)).avg (stake w)) = m*(1-a)/12 := by
    rw [he, Nat.cast_pow]; unfold h; field_simp; ring
  rw [he₁] at h₁
  rw [he₁, he₂] at h₂
  exact (block_gain ha (Nat.cast_nonneg m)).trans (max_le h₁ (by linarith))

end VisitGain

end OneExponent
