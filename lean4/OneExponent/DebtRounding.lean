import OneExponent.UpperTransfer
import OneExponent.Fractional

/-! Appendix B, pure request policy. The input at a request is a probability
vector on the signed labels with at most D active options. The selected label
depends only on that vector and the accumulated reflected debts. -/
noncomputable section
namespace OneExponent
open Finset Real
variable {ι : Type} [Fintype ι] {D : ℕ}

structure Proposal (ι : Type) [Fintype ι] (D : ℕ) extends Law ι where
  sparse : (univ.filter (fun i => 0 < prob i)).card ≤ D

def cutoff (D : ℕ) : ℝ := 1 / (2 * D)

def keepWeight (z : Proposal ι D) (i : ι) : ℝ :=
  if cutoff D ≤ z.prob i then z.prob i else 0

theorem keep_range (z : Proposal ι D) (i : ι) :
    0 ≤ keepWeight z i ∧ keepWeight z i ≤ z.prob i := by
  unfold keepWeight
  split
  · exact ⟨z.nonneg i, le_rfl⟩
  · exact ⟨le_rfl, z.nonneg i⟩

theorem keep_half (hD : 0 < D) (z : Proposal ι D) : 1/2 ≤ ∑ i, keepWeight z i := by
  let S := univ.filter (fun i => 0 < z.prob i)
  have hc : (S.card:ℝ) ≤ (D:ℝ) := by exact_mod_cast z.sparse
  have hδ : 0 < cutoff D := by unfold cutoff; positivity
  have h : ∑ i, (z.prob i - keepWeight z i) ≤ 1/2 := by
    calc
      _ ≤ ∑ i, if 0 < z.prob i then cutoff D else 0 := by
        apply sum_le_sum
        intro i _
        unfold keepWeight
        split_ifs <;> linarith [z.nonneg i]
      _ = (S.card:ℝ) * cutoff D := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ (D:ℝ) * cutoff D := mul_le_mul_of_nonneg_right hc hδ.le
      _ = _ := by unfold cutoff; field_simp; ring
  rw [sum_sub_distrib, z.total] at h
  linarith

theorem retained_law (hD : 0 < D) (z : Proposal ι D) :
    ∃ μ : Law ι, (∀ i, μ.prob i ≤ 2*z.prob i) ∧
      (∀ i, 0 < μ.prob i → cutoff D ≤ z.prob i) := by
  let S := ∑ i, keepWeight z i
  have hs : 1/2 ≤ S := keep_half hD z
  have hp : 0 < S := by linarith
  refine ⟨⟨fun i => keepWeight z i / S, fun i => div_nonneg (keep_range z i).1 hp.le,
    by rw [← sum_div, div_self hp.ne']⟩, ?_, ?_⟩
  · intro i
    change keepWeight z i / S ≤ _
    apply (div_le_iff₀ hp).mpr
    nlinarith [(keep_range z i).2, z.nonneg i]
  · intro i hi
    change 0 < keepWeight z i / S at hi
    by_contra hn
    simp [keepWeight, hn] at hi

theorem supported_choice (μ : Law ι) (f : ι → ℝ) :
    ∃ i, 0 < μ.prob i ∧ f i ≤ μ.ev f := by
  by_contra! hn
  obtain ⟨j, hj, hne⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ i, μ.prob i ≠ 0 from μ.total.trans_ne one_ne_zero)
  have hlt : μ.ev (fun _ => μ.ev f) < μ.ev f := by
    apply sum_lt_sum
    · intro i _
      rcases (μ.nonneg i).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      exact (mul_lt_mul_of_pos_left (hn i h) h).le
    · have hp := lt_of_le_of_ne (μ.nonneg j) (Ne.symm hne)
      exact ⟨j, hj, mul_lt_mul_of_pos_left (hn j hp) hp⟩
  exact (ne_of_lt hlt) (ev_const μ _)

variable [DecidableEq ι]

def debtUpdate (d w : ι → ℝ) (a i : ι) :=
  max 0 (d i + (if a = i then 1 else 0) - 4*w i)

def expSum (d : ι → ℝ) := ∑ i, exp (d i)

theorem debt_one_label (d : ι → ℝ) (z : Proposal ι D) (μ : Law ι)
    (h : ∀ i, μ.prob i ≤ 2*z.prob i) (i : ι) :
    μ.ev (fun a => exp (debtUpdate d z.prob a i)) ≤ exp (d i) + 1 := by
  let x := exp (max 0 (d i - 4*z.prob i))
  let y := exp (max 0 (d i + 1 - 4*z.prob i))
  have hμ : μ.prob i ≤ 1 := μ.total ▸ single_le_sum (fun a _ => μ.nonneg a) (mem_univ i)
  have he (a : ι) :
      μ.prob a * exp (debtUpdate d z.prob a i) =
        μ.prob a * x + if a = i then μ.prob i * (y-x) else 0 := by
    by_cases ha : a = i
    · subst a
      simp only [debtUpdate, if_true, y]
      ring
    · simp [debtUpdate, ha, x]
  rw [Law.ev]
  simp only [he, sum_add_distrib, ← sum_mul, μ.total, one_mul, sum_ite_eq', mem_univ, if_true]
  have hr := reflected_debt (d := d i) (z.nonneg i) (μ.nonneg i) hμ (h i)
  change (1-μ.prob i) * x + μ.prob i * y ≤ _ at hr
  linarith

theorem pure_step (hD : 0 < D) (d : ι → ℝ) (z : Proposal ι D) :
    ∃ a, cutoff D ≤ z.prob a ∧ expSum (debtUpdate d z.prob a) ≤ expSum d + Fintype.card ι := by
  obtain ⟨μ, hμ, hs⟩ := retained_law hD z
  obtain ⟨a, ha, h⟩ := supported_choice μ (fun i => expSum (debtUpdate d z.prob i))
  refine ⟨a, hs a ha, h.trans ?_⟩
  unfold Law.ev expSum
  simp only [mul_sum]
  rw [sum_comm]
  simpa only [Law.ev, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] using
    sum_le_sum (s := univ) (fun i _ => debt_one_label d z μ hμ i)

variable (hD : 0 < D) (z : ℕ → Proposal ι D)

def pickLabel (hD : 0 < D) (d : ι → ℝ) (w : Proposal ι D) :=
  Classical.choose (pure_step hD d w)

def debtPath (hD : 0 < D) (z : ℕ → Proposal ι D) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | t+1 => debtUpdate (debtPath hD z t) (z t).prob (pickLabel hD (debtPath hD z t) (z t))

def issued (hD : 0 < D) (z : ℕ → Proposal ι D) (t : ℕ) :=
  pickLabel hD (debtPath hD z t) (z t)

theorem debt_prefix (w : ℕ → Proposal ι D) (t : ℕ) (h : ∀ j < t, z j = w j) :
    debtPath hD z t = debtPath hD w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [debtPath, debtPath, ih (fun j hj => h j (by omega)), h t (by omega)]

theorem issued_causal (w : ℕ → Proposal ι D) (t : ℕ) (h : ∀ j ≤ t, z j = w j) :
    issued hD z t = issued hD w t := by
  rw [issued, issued, debt_prefix hD z w t (fun j hj => h j hj.le), h t le_rfl]

theorem issued_supported (t : ℕ) : cutoff D ≤ (z t).prob (issued hD z t) :=
  (Classical.choose_spec (pure_step hD (debtPath hD z t) (z t))).1

theorem debt_energy (t : ℕ) :
    expSum (debtPath hD z t) ≤ (Fintype.card ι:ℝ) * (t+1) := by
  induction t with
  | zero => simp [expSum, debtPath]
  | succ t ih =>
    apply (Classical.choose_spec (pure_step hD (debtPath hD z t) (z t))).2.trans
    push_cast
    linarith

theorem debt_nonneg (t : ℕ) (i : ι) : 0 ≤ debtPath hD z t i := by
  cases t with
  | zero => exact le_rfl
  | succ t => exact le_max_left _ _

theorem debt_log (t : ℕ) (i : ι) :
    debtPath hD z t i ≤ log ((Fintype.card ι:ℝ) * (t+1)) := by
  have h : exp (debtPath hD z t i) ≤ expSum (debtPath hD z t) :=
    single_le_sum (f := fun a => exp (debtPath hD z t a)) (fun _ _ => (exp_pos _).le) (mem_univ i)
  simpa using log_le_log (exp_pos _) (h.trans (debt_energy hD z t))

/-- Every interval is covered simultaneously, including a terminal suffix picked
after observing which placements survive. -/
theorem rounded_interval {m n : ℕ} (hmn : m ≤ n) (i : ι) :
    (∑ t ∈ Ico m n, if issued hD z t = i then (1:ℝ) else 0) ≤
      4 * (∑ t ∈ Ico m n, (z t).prob i) + log ((Fintype.card ι:ℝ) * (n+1)) := by
  have hstep (t : ℕ) : (if issued hD z t = i then (1:ℝ) else 0) - 4*(z t).prob i ≤
      debtPath hD z (t+1) i - debtPath hD z t i := by
    rw [le_sub_iff_add_le, add_comm, ← add_sub_assoc]
    exact le_max_right _ _
  have ht := sum_le_sum (s := Ico m n) (fun t _ => hstep t)
  rw [sum_sub_distrib, ← mul_sum, sum_Ico_sub (fun t => debtPath hD z t i) hmn] at ht
  linarith [debt_nonneg hD z m i, debt_log hD z n i]

/-- One signed label. The opening charge uses the largest fractional placement
on its surviving suffix, whose start may be chosen after the last request. -/
theorem pure_label_cost {m n : ℕ} (hmn : m ≤ n) (i : ι) {h Γ b : ℝ}
    (hh : 0 < h) (hg : 0 ≤ Γ) (hb : 0 ≤ b) (hm : ∀ t ∈ Ico m n, (z t).prob i ≤ b) :
    h * (∑ t ∈ Ico m n, if issued hD z t = i then (1:ℝ) else 0) +
      (if ∃ t ∈ Ico m n, issued hD z t = i then Γ / h else 0) ≤
    4 * (h * (∑ t ∈ Ico m n, (z t).prob i) + (2*D*Γ)/h * b) +
      h * log ((Fintype.card ι:ℝ) * (n+1)) := by
  have h₁ := mul_le_mul_of_nonneg_left (rounded_interval hD z hmn i) hh.le
  have h₂ : (if ∃ t ∈ Ico m n, issued hD z t = i then Γ / h else 0) ≤ (2*D*Γ)/h * b := by
    split
    · next ht =>
      obtain ⟨t, htm, ha⟩ := ht
      have he := issued_supported hD z t
      rw [ha, cutoff] at he
      have h3 := (div_le_iff₀ (by positivity : (0:ℝ)<2*D)).mp (he.trans (hm t htm))
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hh]
      nlinarith [mul_le_mul_of_nonneg_left h3 hg]
    · positivity
  have h₃ : 0 ≤ (2*D*Γ)/h * b := by positivity
  linarith
end OneExponent
