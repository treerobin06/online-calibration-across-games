import OneExponent.VisitGain
import Mathlib.Data.List.OfFn

/-! # A presampled string law for a protected word -/
noncomputable section
namespace OneExponent

/-! Appendix C. A backward version of the separated-block charge argument.
The potential stores the expected positive part on a successful suffix,
less a fraction of the unsigned balance. It never conditions a forecast on
the identity of a future success or the independent fill bit. -/
section SeparationPotential
open Finset Real
open scoped Classical
variable {n : ℕ} {ι : Type} [Fintype ι]

def protectedWord (ν : Fin n → Price) (h ξ : ℝ) : Word n → Prop
  | .stop => True
  | .mix _ u v => protectedWord ν h ξ u ∧ protectedWord ν h ξ v
  | .emit i w =>
    1/4 ≤ (ν i).val ∧ (ν i).val ≤ 3/4 ∧
    ξ ≤ surv (fun j => (ν i).val + 6*h ≤ (ν j).val) w ∧
    ξ ≤ surv (fun j => (ν j).val + 6*h ≤ (ν i).val) w ∧ protectedWord ν h ξ w

def account (u v ξ x : ℝ) := ((u+v-ξ)*|x| + (u-v)*x)/4

theorem account_parts (u v ξ x : ℝ) :
    account u v ξ x = (u * max x 0 + v * max (-x) 0)/2 - ξ*|x|/4 := by
  have hp := separated_block_identity 1 x (Or.inl rfl)
  have hn := separated_block_identity (-1) x (Or.inr rfl)
  rw [one_mul] at hp
  rw [neg_one_mul] at hn
  unfold account
  linarith only [congrArg (u * ·) hp, congrArg (v * ·) hn]

def bucketPotential (ν : Fin n → Price) (h ξ : ℝ) (w : Word n) (r : Price) (x : ℝ) :=
  account (surv (fun j => r.val + h < (ν j).val) w)
    (surv (fun j => (ν j).val + h < r.val) w) ξ x

def blockPotential (ν : Fin n → Price) (h ξ : ℝ) (w : Word n) (r : ι → Price) (B : ι → ℝ) :=
  ∑ i, bucketPotential ν h ξ w (r i) (B i)

theorem survival_weaken {P R : Fin n → Prop} (h : ∀ i, P i → R i) (w : Word n) :
    surv P w ≤ surv R w := by
  induction w with
  | stop => exact le_rfl
  | emit i w ih =>
    rw [surv, surv]
    by_cases hp : P i
    · rw [if_pos hp, if_pos (h i hp)]
      exact ih
    · rw [if_neg hp]
      split
      · exact (surv_bounds R w).1
      · exact le_rfl
  | mix p u v ih jh =>
    rw [surv, surv]
    exact add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left jh p.property.1)

theorem potential_mix_word (ν : Fin n → Price) (h ξ : ℝ) (p : Price) (u v : Word n)
    (r : ι → Price) (B : ι → ℝ) :
    blockPotential ν h ξ (.mix p u v) r B =
      (1-p.val)*blockPotential ν h ξ u r B + p.val*blockPotential ν h ξ v r B := by
  unfold blockPotential
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [bucketPotential, account, surv]
  ring

/-- Averaging commutes with the two linear terms after retaining the absolute moment. -/
theorem account_average {α : Type} (Q : Lottery α) (X : α → ℝ) (u v ξ b : ℝ) :
    Q.avg (fun a => account u v ξ (b + X a)) =
      ((u+v-ξ)*Q.avg (fun a => |b+X a|) + (u-v)*(b+Q.avg X))/4 := by
  simp only [account, avg_div, avg_add, avg_mul, avg_const]

theorem account_step {α : Type} (Q : Lottery α) (X : α → ℝ) (b : ℝ) (p r : Price)
    {h ξ u v : ℝ} (hh : 0 < h) (hξ : 0 ≤ ξ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : r.val ≤ p.val + h → ξ ≤ u) (ht : p.val ≤ r.val + h → ξ ≤ v)
    (hpos : r.val ≤ p.val → 0 ≤ Q.avg X) (hneg : p.val ≤ r.val → Q.avg X ≤ 0) :
    account (if r.val+h < p.val then u else 0) (if p.val+h < r.val then v else 0) ξ b +
      ξ/4 * Q.avg (fun a => oriented h p r (X a)) ≤
      Q.avg (fun a => account u v ξ (b + X a)) := by
  let M := Q.avg (fun a => |b+X a|)
  have habs := avg_abs Q (fun a => b+X a)
  rw [avg_add, avg_const] at habs
  have hm : |b+Q.avg X| ≤ M := habs
  have h₁ := (le_abs_self _).trans hm
  have h₂ := (neg_le_abs _).trans hm
  have h₃ : |b| ≤ M + |Q.avg X| :=
    calc
      _ = |b + Q.avg X - Q.avg X| := by rw [add_sub_cancel_right]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hm le_rfl)
  rw [account_average, account]
  by_cases hL : r.val+h < p.val
  · have hd := hpos (by linarith)
    have ha : ¬ |p.val-r.val| ≤ h := by rw [abs_le]; intro h; linarith
    simp only [if_pos hL, if_neg (show ¬ p.val+h < r.val by linarith), oriented,
      if_neg ha, if_pos (show r.val ≤ p.val by linarith)]
    rw [abs_of_nonneg hd] at h₃
    have he := mul_nonneg (sub_nonneg.mpr (hs (by linarith))) (sub_nonneg.mpr h₃)
    have hf := mul_nonneg hv (sub_nonneg.mpr h₁)
    dsimp only [M] at he hf
    linarith only [he, hf]
  by_cases hR : p.val+h < r.val
  · have hd := hneg (by linarith)
    have ha : ¬ |p.val-r.val| ≤ h := by rw [abs_le]; intro h; linarith
    simp only [if_neg hL, if_pos hR, oriented, if_neg ha,
      if_neg (show ¬ r.val ≤ p.val by linarith), avg_neg]
    rw [abs_of_nonpos hd] at h₃
    have he := mul_nonneg (sub_nonneg.mpr (ht (by linarith))) (sub_nonneg.mpr h₃)
    have hf := mul_nonneg hu (sub_nonneg.mpr h₂)
    dsimp only [M] at he hf
    linarith only [he, hf]
  have ha : |p.val-r.val| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [if_neg hL, if_neg hR, oriented, if_pos ha]
  have hd : Q.avg (fun a => |X a|) ≤ M + |b| := by
    have hd := avg_mono Q (f := fun a => |X a|) (g := fun a => |b+X a| + |b|)
      (fun a => by simpa only [add_sub_cancel_left] using abs_sub (b+X a) b)
    rw [avg_add, avg_const] at hd
    exact hd
  have he := mul_nonneg (sub_nonneg.mpr (hs (not_lt.mp hR))) (sub_nonneg.mpr h₂)
  have hf := mul_nonneg (sub_nonneg.mpr (ht (not_lt.mp hL))) (sub_nonneg.mpr h₁)
  have hg := mul_nonneg hξ (sub_nonneg.mpr hd)
  dsimp only [M] at he hf hg
  linarith only [he, hf, hg]

end SeparationPotential

/-! Appendix C. One independent visit increases the suffix potential by at
least ξ m / 384. Repeating the same independent fair bit for all remaining
rounds realizes the terminal bound for every collection of balances. -/
section BlockStep
open Finset Real
open scoped Classical
variable {n : ℕ} {ι : Type} [Fintype ι]

def follow (z : Forecast ι) (xs : Bits) : Forecast ι := fun l => z (xs ++ l)

def settle (r : ι → Price) (z : Forecast ι) (B : ι → ℝ) (xs : Bits) (i : ι) :=
  B i + gain (wager z i) (r i) xs

def bill (B : ι → ℝ) := ∑ i, |B i|

theorem settle_append (r : ι → Price) (z : Forecast ι) (B : ι → ℝ) (xs ys : Bits) :
    settle r z B (xs ++ ys) = settle r (follow z xs) (settle r z B xs) ys := by
  funext i
  simp only [settle, gain_append, add_assoc]
  rfl

theorem visit_account (ν : Fin n → Price) (r : Price) (b : ℝ) (f : Bet) (hf : ∀ x, 0 ≤ f x)
    {h ξ : ℝ} (hh : 0 < h) (hξ : 0 ≤ ξ) (k : ℕ) {j : Fin n} {w : Word n}
    (hw : protectedWord ν h ξ (.emit j w)) :
    bucketPotential ν h ξ (.emit j w) r b +
      ξ/4 * (trials (ν j) k).avg (fun xs => oriented h (ν j) r (gain f r xs)) ≤
    (trials (ν j) k).avg (fun xs => bucketPotential ν h ξ w r (b + gain f r xs)) := by
  rw [protectedWord] at hw
  obtain ⟨_, _, hu, hd, _⟩ := hw
  simp only [bucketPotential, surv]
  apply account_step (trials (ν j) k) (gain f r) b (ν j) r hh hξ
    (surv_bounds _ _).1 (surv_bounds _ _).1
  · intro hr
    apply hu.trans
    apply survival_weaken
    intro i hi
    dsimp at hi ⊢
    linarith
  · intro hr
    apply hd.trans
    apply survival_weaken
    intro i hi
    dsimp at hi ⊢
    linarith
  · intro hr
    rw [expected_gain]
    exact mul_nonneg (sub_nonneg.mpr hr) (le_avg _ (stake_nonneg hf))
  · intro hr
    rw [expected_gain]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (le_avg _ (stake_nonneg hf))

def radius (m : ℕ) : ℝ := 1/(12*m)

theorem visit_increase (ν : Fin n → Price) (r : ι → Price) (z : Forecast ι) (B : ι → ℝ)
    {m : ℕ} (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ) {j : Fin n} {w : Word n}
    (hw : protectedWord ν (radius m) ξ (.emit j w)) :
    blockPotential ν (radius m) ξ (.emit j w) r B + ξ*m/384 ≤
      (trials (ν j) (m^2)).avg (fun xs => blockPotential ν (radius m) ξ w r (settle r z B xs)) := by
  have hh : 0 < radius m := by unfold radius; positivity
  have he := sum_le_sum (s := univ) (fun i _ => visit_account ν (r i) (B i) (wager z i)
    (fun l => (z l).nonneg i) hh hξ (m^2) hw)
  have hw' := hw
  rw [protectedWord] at hw'
  have h := mul_le_mul_of_nonneg_left (visit_gain (ν j) r z hm hw'.1 hw'.2.1)
    (by positivity : 0 ≤ ξ/4)
  unfold visitScore at h
  rw [avg_finset] at h
  rw [sum_add_distrib, ← mul_sum] at he
  unfold blockPotential
  rw [avg_finset]
  exact (add_le_add le_rfl (show ξ*m/384 ≤ _ by
    rw [show ξ*(m:ℝ)/384 = ξ/4*(m/96) by ring]; exact h)).trans he

theorem all_dry_nonpos (w : Bet) (h : ∀ l, 0 ≤ w l) (p : Price) (k : ℕ) :
    gain w p (List.replicate k false) ≤ 0 := by
  induction k generalizing w with
  | zero => exact le_rfl
  | succ k ih =>
    rw [List.replicate_succ, gain]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (h []) (sub_nonpos.mpr p.property.1))
      (ih (nextBet w false) (fun l => h (false::l)))

theorem all_wet_nonneg (w : Bet) (h : ∀ l, 0 ≤ w l) (p : Price) (k : ℕ) :
    0 ≤ gain w p (List.replicate k true) := by
  induction k generalizing w with
  | zero => exact le_rfl
  | succ k ih =>
    rw [List.replicate_succ, gain]
    exact add_nonneg (mul_nonneg (h []) (sub_nonneg.mpr p.property.2))
      (ih (nextBet w true) (fun l => h (true::l)))

def fillLaw (k : ℕ) : Lottery Bits :=
  .mix halfPrice (.pure (List.replicate k false)) (.pure (List.replicate k true))

theorem fill_budget (ν : Fin n → Price) (r : ι → Price) (z : Forecast ι) (B : ι → ℝ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (h : ℝ) (k : ℕ) :
    blockPotential ν h ξ .stop r B ≤ (fillLaw k).avg (fun xs => bill (settle r z B xs)) := by
  unfold blockPotential bill
  rw [avg_finset]
  apply sum_le_sum
  intro i _
  have hd := all_dry_nonpos (wager z i) (fun l => (z l).nonneg i) (r i) k
  have hw := all_wet_nonneg (wager z i) (fun l => (z l).nonneg i) (r i) k
  have hn := mul_nonneg hξ (abs_nonneg (B i))
  simp only [bucketPotential, surv, account, fillLaw, Lottery.avg, halfPrice, settle]
  have hd' := neg_le_abs (B i + gain (wager z i) (r i) (List.replicate k false))
  have hw' := le_abs_self (B i + gain (wager z i) (r i) (List.replicate k true))
  rcases le_total 0 (B i) with hb | hb
  · rw [abs_of_nonneg hb] at hn ⊢
    linarith [abs_nonneg (B i + gain (wager z i) (r i) (List.replicate k false))]
  · rw [abs_of_nonpos hb] at hn ⊢
    linarith [abs_nonneg (B i + gain (wager z i) (r i) (List.replicate k true))]

end BlockStep

/-! Appendix C. Feed a finite fractional policy exactly the prefix it would
observe on each sampled outcome string. Branches beyond the horizon never
contribute to the bound. -/
section ForecastEncoding
open Finset
variable {T : ℕ}

def nodeBits (x : Node T) : Bits := List.ofFn x.2

theorem nodeBits_injective : Function.Injective (nodeBits (T := T)) := by
  rintro ⟨i, f⟩ ⟨j, g⟩ he
  change List.ofFn f = List.ofFn g at he
  have h : i = j := Fin.ext (by simpa using congrArg List.length he)
  subst j
  have hf : f = g := List.ofFn_injective he
  rw [hf]

def priceLaw (z : Fractional T) (x : Node T) : Law ↥z.support where
  prob r := z.mass x r.val
  nonneg r := z.nonneg x r.val
  total := (sum_attach z.support (z.mass x)).trans (z.total x)

def asForecast (z : Fractional T) (ht : 0 < T) : Forecast ↥z.support :=
  Function.extend nodeBits (priceLaw z) (fun _ => priceLaw z ⟨⟨0, ht⟩, fun _ => false⟩)

theorem forecast_node (z : Fractional T) (ht : 0 < T) (x : Node T) :
    asForecast z ht (nodeBits x) = priceLaw z x :=
  nodeBits_injective.extend_apply _ _ _

theorem gain_bits (w : Bet) (r : Price) (y : BinarySequence T) :
    gain w r (List.ofFn y) =
    ∑ i : Fin T, w (nodeBits (entry y i)) * (bitValue (y i) - r.val) := by
  induction T generalizing w with
  | zero => simp [gain]
  | succ T ih =>
    rw [List.ofFn_succ, gain, ih, Fin.sum_univ_succ]
    apply congrArg₂ (· + ·)
    · simp [nodeBits, entry]
    · apply sum_congr rfl
      intro i _
      simp [nodeBits, entry, nextBet, List.ofFn_succ]

theorem forecast_bill (z : Fractional T) (ht : 0 < T) (y : BinarySequence T) :
    bill (settle (fun r : ↥z.support => r.val) (asForecast z ht) (fun _ => 0) (List.ofFn y)) =
      fractionalLoss z y := by
  simp only [bill, settle, zero_add, gain_bits, wager, forecast_node, priceLaw]
  exact sum_attach z.support (fun r => |∑ t, z.mass (entry y t) r * (bitValue (y t) - r.val)|)

def readBits (T : ℕ) (l : Bits) : BinarySequence T := fun t => l[t.val]?.getD false

theorem readBits_exact (l : Bits) (hl : l.length = T) : List.ofFn (readBits T l) = l := by
  subst T
  have he : readBits l.length l = l.get := by
    funext t
    simp [readBits, List.getElem?_eq_getElem t.isLt]
  rw [he, List.ofFn_get]

theorem lottery_fractional_lower (Q : Lottery (BinarySequence T)) {c : ℝ}
    (h : ∀ z : Fractional T, c ≤ Q.avg (fractionalLoss z)) : c ≤ F T := by
  apply le_ciInf
  intro z
  exact (h z).trans (avg_le Q (fun y => le_ciSup (Finite.bddAbove_range _) y))

end ForecastEncoding

/-! Appendix C, separated-block lemma. The same finite lottery of complete
strings works against every fractional strategy. No action or observation
of the forecaster is an input to the lottery. -/
section SeparatedBlocks
open Finset Real
variable {n m T : ℕ} {ι : Type} [Fintype ι]

def maxVisits : Word n → ℕ
  | .stop => 0
  | .emit _ w => 1 + maxVisits w
  | .mix _ u v => max (maxVisits u) (maxVisits v)

def meanVisits (w : Word n) := score (fun _ => 1) w

theorem visits_ledger (w : Word n) : meanVisits w = ((arrivals 1 w).map Arrival.q).sum := by
  simpa [meanVisits, Function.comp_def] using (score_ledger (fun _ => 1) 1 w).symm

def visitLaw (ν : Fin n → Price) (m : ℕ) : Word n → ℕ → Lottery Bits
  | .stop, t => fillLaw t
  | .mix p u v, t => .mix p (visitLaw ν m u t) (visitLaw ν m v t)
  | .emit j w, t =>
      (trials (ν j) (m^2)).bind
        (fun xs => (visitLaw ν m w (t-m^2)).map (fun ys => xs ++ ys))

theorem visit_length (ν : Fin n → Price) (w : Word n) (ht : maxVisits w * m^2 ≤ T) :
    (visitLaw ν m w T).All (fun xs => xs.length = T) := by
  induction w generalizing T with
  | stop => simp [visitLaw, fillLaw, Lottery.All]
  | mix p u v ih jh =>
    rw [maxVisits, max_mul_of_nonneg _ _ (Nat.zero_le _), max_le_iff] at ht
    exact ⟨ih ht.1, jh ht.2⟩
  | emit j w ih =>
    rw [maxVisits, add_mul, one_mul] at ht
    rw [visitLaw, all_bind]
    apply all_mono _ (trials_length _ _)
    intro xs hx
    rw [all_map]
    apply all_mono _ (ih (T := T-m^2) (by omega))
    intro ys hy
    rw [List.length_append, hx, hy]
    omega

theorem visit_law_budget (ν : Fin n → Price) (r : ι → Price)
    (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ) (w : Word n) (hw : protectedWord ν (radius m) ξ w)
    (T : ℕ) (z : Forecast ι) (B : ι → ℝ) :
    blockPotential ν (radius m) ξ w r B + ξ*m/384 * meanVisits w ≤
      (visitLaw ν m w T).avg (fun xs => bill (settle r z B xs)) := by
  classical
  induction w generalizing T z B with
  | stop =>
    simp only [visitLaw, meanVisits, score, mul_zero, add_zero]
    exact fill_budget ν r z B hξ _ T
  | mix p u v ih jh =>
    rw [protectedWord] at hw
    have hu := mul_le_mul_of_nonneg_left (ih hw.1 T z B) (sub_nonneg.mpr p.property.2)
    have hv := mul_le_mul_of_nonneg_left (jh hw.2 T z B) p.property.1
    rw [visitLaw, Lottery.avg, potential_mix_word]
    apply le_trans _ (add_le_add hu hv)
    simp only [meanVisits, score]
    exact le_of_eq (by ring)
  | emit j w ih =>
    have hc := visit_increase ν r z B hm hξ hw
    rw [protectedWord] at hw
    let W := visitLaw ν m w (T-m^2)
    have ht := avg_mono (trials (ν j) (m^2)) (fun xs =>
      ih hw.2.2.2.2 (T-m^2) (follow z xs) (settle r z B xs))
    rw [avg_add, avg_const] at ht
    rw [visitLaw, avg_bind]
    simp only [avg_map, settle_append]
    apply le_trans _ ht
    unfold meanVisits
    rw [score]
    linarith only [hc]

theorem avg_on_support {α : Type} (Q : Lottery α) {P : α → Prop}
    (h : Q.All P) {f g : α → ℝ} (he : ∀ x, P x → f x = g x) : Q.avg f = Q.avg g := by
  induction Q with
  | pure x => exact he x h
  | mix p u v ih jh => rw [Lottery.avg, Lottery.avg, ih h.1, jh h.2]

/-- The presampled experiment, including its independent fill bit. -/
def presample (ν : Fin n → Price) (m : ℕ) (w : Word n) (T : ℕ) :=
  (visitLaw ν m w T).map (readBits T)

theorem separated_presample (ν : Fin n → Price) (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (w : Word n) (hw : protectedWord ν (radius m) ξ w)
    (ht : maxVisits w * m^2 ≤ T) (hT : 0 < T) (z : Fractional T) :
    ξ*m*meanVisits w/384 ≤ (presample ν m w T).avg (fractionalLoss z) := by
  let r : ↥z.support → Price := fun i => i.val
  let f := asForecast z hT
  have h := visit_law_budget ν r hm hξ w hw T f (fun _ => 0)
  have he : blockPotential ν (radius m) ξ w r (fun _ => 0) = 0 := by
    simp [blockPotential, bucketPotential, account]
  rw [he, zero_add] at h
  rw [presample, avg_map, show ξ*(m:ℝ)*meanVisits w/384 = ξ*m/384 * meanVisits w by ring]
  refine h.trans_eq (avg_on_support _ (visit_length ν w ht) ?_)
  intro xs hx
  have hh := forecast_bill z hT (readBits T xs)
  rw [readBits_exact xs hx] at hh
  exact hh

/-- The separated-block lemma in the fractional game. Each protected direction
has probability at least ξ at entry. The margin is 6/(12m) = 1/(2m). -/
theorem separated_blocks (ν : Fin n → Price) (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (w : Word n) (hw : protectedWord ν (radius m) ξ w) (ht : maxVisits w * m^2 ≤ T) :
    ξ*m*meanVisits w/384 ≤ F T := by
  rcases T.eq_zero_or_pos with hT | hT
  · have hv : maxVisits w = 0 := by
      by_contra! hn
      have hp := Nat.mul_pos (Nat.pos_of_ne_zero hn) (pow_pos hm 2)
      omega
    have hzero : ∀ v : Word n, maxVisits v = 0 → meanVisits v = 0 := by
      intro v
      induction v with
      | stop => intro; rfl
      | emit i v _ => simp [maxVisits]
      | mix p u v ih jh =>
        intro hh
        rw [maxVisits] at hh
        change (1-p.val) * meanVisits u + p.val * meanVisits v = 0
        rw [ih (by omega), jh (by omega)]
        ring
    rw [hzero w hv, mul_zero, zero_div]
    apply le_ciInf
    intro z
    exact le_ciSup_of_le (Finite.bddAbove_range _) (fun _ => false)
      (sum_nonneg (fun _ _ => abs_nonneg _))
  exact lottery_fractional_lower (presample ν m w T) (separated_presample ν hm hξ w hw ht hT)

/-- A single visit already yields a square-root lower bound at every horizon
containing m² trials, independently of the quantitative transfers. -/
theorem fractional_sqrt (hm : 0 < m) (ht : m^2 ≤ T) : (m:ℝ)/384 ≤ F T := by
  let w : Word 1 := .emit 0 .stop
  have hw : protectedWord (fun _ => halfPrice) (radius m) 1 w := by
    norm_num [w, protectedWord, halfPrice, surv]
  simpa [w, meanVisits, score] using separated_blocks (fun _ => halfPrice) hm zero_le_one w hw
    (T := T) (by simpa [w, maxVisits] using ht)

end SeparatedBlocks

end OneExponent
