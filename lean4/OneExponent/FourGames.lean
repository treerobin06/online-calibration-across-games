import OneExponent.Fractional
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OneExponent.FiniteMinimax

/-! # The four simultaneous games -/
noncomputable section
namespace OneExponent

/-! Appendix A. The exact-price discontinuities are Borel, so every probability
measure on contingent plans is legal. A last-round argument gives a uniform
positive lower bound for all four values whenever the horizon is nonempty. -/
section GameFoundations
open Finset MeasureTheory
variable {T : ℕ}

def visits (p : PriceSequence T) (r : Price) : ℝ :=
  ∑ t : Fin T, if p t = r then (1:ℝ) else 0

/-- Split each bucket equally over its visits to avoid summing over a varying support. -/
theorem error_per_visit (y : BinarySequence T) (p : PriceSequence T) :
    calibrationError y p =
      ∑ t, |bucket y p (p t) (p t).val| / visits p (p t) := by
  have hm : ∀ t ∈ (univ : Finset (Fin T)), p t ∈ univ.image p := fun t ht => mem_image_of_mem p ht
  rw [← sum_fiberwise_of_maps_to hm (fun t => |bucket y p (p t) (p t).val| / visits p (p t))]
  apply sum_congr rfl
  intro r hr
  let A := univ.filter (fun t => p t = r)
  obtain ⟨i, hi, hir⟩ := mem_image.mp hr
  have hcard : 0 < A.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hir⟩⟩
  have hv : visits p r = (A.card : ℝ) := by simp [visits, A]
  calc
    _ = ∑ _ ∈ A, |bucket y p r r.val| / visits p r := by
      rw [sum_const, nsmul_eq_mul, hv, mul_div_cancel₀ _ (by positivity)]
    _ = _ := sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2])

theorem loss_measurable (y : BinarySequence T) : Measurable (fun P : Policy T => loss P y) := by
  have hx (i : Fin T) : Measurable (fun P : Policy T => path P y i) :=
    measurable_pi_apply (entry y i)
  have he (i j : Fin T) : MeasurableSet {P : Policy T | path P y i = path P y j} := by
    simpa only [Function.comp_apply, Subtype.val_inj] using
      measurableSet_eq_fun (measurable_subtype_coe.comp (hx i)) (measurable_subtype_coe.comp (hx j))
  simp only [loss, error_per_visit]
  apply Finset.measurable_sum
  intro t _
  apply Measurable.div
  · simp only [← Real.norm_eq_abs]
    apply Measurable.norm
    simp only [bucket, sum_filter]
    apply Finset.measurable_sum
    intro i _
    exact (measurable_const.sub (measurable_subtype_coe.comp (hx t))).ite (he i t) measurable_const
  · unfold visits
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.ite (he i t) measurable_const

theorem loss_integrable (μ : Measure (Policy T)) [IsProbabilityMeasure μ] (y : BinarySequence T) :
    Integrable (fun P : Policy T => loss P y) μ := by
  refine (integrable_const (μ := μ) (T : ℝ)).mono' (loss_measurable y).aestronglyMeasurable ?_
  filter_upwards with P
  rw [Real.norm_eq_abs, loss, abs_of_nonneg (error_bounds y (path P y)).1]
  exact (error_bounds y (path P y)).2

/-- A lower bound under any presampled law also holds against the worst string. -/
theorem fractional_law_lower (μ : Law (BinarySequence T)) {c : ℝ}
    (h : ∀ z : Fractional T, c ≤ μ.ev (fractionalLoss z)) : c ≤ F T := by
  apply le_ciInf
  intro z
  exact (h z).trans ((ev_mono μ (g := fun _ => ⨆ y, fractionalLoss z y)
    (fun y => le_ciSup (Finite.bddAbove_range _) y)).trans_eq (ev_const μ _))

def lastWet (T : ℕ) : BinarySequence (T+1) := fun i => decide (i = Fin.last T)

theorem same_entry (i : Fin (T+1)) : entry (lastWet T) i = entry (fun _ => false) i := by
  unfold entry
  congr 1
  funext j
  have hn : (⟨j.val, j.isLt.trans i.isLt⟩ : Fin (T+1)) ≠ Fin.last T := by
    intro h
    have : j.val = T := congrArg Fin.val h
    omega
  exact decide_eq_false hn

theorem last_round_cost (z : Fractional (T+1)) :
    1 ≤ fractionalLoss z (lastWet T) + fractionalLoss z (fun _ => false) := by
  unfold fractionalLoss
  rw [← sum_add_distrib, ← z.total (entry (fun _ => false) (Fin.last T))]
  apply sum_le_sum
  intro r _
  have hf (i : Fin (T+1)) : bitValue (lastWet T i) = if i = Fin.last T then 1 else 0 := by
    simp [lastWet, bitValue]
  simp only [same_entry, hf]
  apply le_trans _ (abs_sub _ _)
  rw [← sum_sub_distrib]
  simp only [← mul_sub, sub_sub_sub_cancel_right, bitValue, Bool.false_eq_true, if_false, sub_zero]
  simp [abs_of_nonneg (z.nonneg _ _)]

theorem fractional_half (h : 1 ≤ T) : 1/2 ≤ F T := by
  cases T with
  | zero => omega
  | succ k =>
    apply le_ciInf
    intro z
    have h₀ := le_ciSup (Finite.bddAbove_range (fractionalLoss z)) (fun _ => false)
    have h₁ := le_ciSup (Finite.bddAbove_range (fractionalLoss z)) (lastWet k)
    linarith [last_round_cost z]

end GameFoundations

/-! Four simultaneous games. A private tape induces a random contingent plan.
The outcome rule below compares two plays with identical **past** transcripts.
Taking a supremum over pure such rules suffices for the maximizing player. -/
section FourGames
open Finset MeasureTheory
variable {T : ℕ}

/-- An arbitrary Borel probability law on entire contingent plans. -/
structure Tape (T : ℕ) where
  law : Measure (Policy T)
  prob : IsProbabilityMeasure law

attribute [instance] Tape.prob

/-- A pure opponent is represented by its outcome map on contingent plans.
The current price may not be used. Measurability is stated on the finitely many fibers. -/
structure Opponent (T : ℕ) where
  play : Policy T → BinarySequence T
  causal : ∀ P Q t, (∀ i : Fin T, i < t → play P i = play Q i ∧
    path P (play P) i = path Q (play Q) i) → play P t = play Q t
  borel : ∀ y, MeasurableSet {P | play P = y}

def fixed (y : BinarySequence T) : Opponent T where
  play _ := y
  causal _ _ _ _ := rfl
  borel z := by by_cases h : y = z <;> simp [h]

instance opponentNonempty : Nonempty (Opponent T) := ⟨fixed (fun _ => false)⟩
instance tapeNonempty : Nonempty (Tape T) :=
  ⟨⟨Measure.dirac (fun _ => zeroPrice), inferInstance⟩⟩

def fixedRisk (q : Tape T) (y : BinarySequence T) := ∫ P, loss P y ∂q.law
def adaptiveRisk (q : Tape T) (A : Opponent T) := ∫ P, loss P (A.play P) ∂q.law
def O (T : ℕ) := ⨅ q : Tape T, ⨆ y, fixedRisk q y
def V (T : ℕ) := ⨅ q : Tape T, ⨆ A, adaptiveRisk q A

theorem adaptive_integrable (q : Tape T) (A : Opponent T) :
    Integrable (fun P => loss P (A.play P)) q.law := by
  classical
  have he : (fun P => loss P (A.play P)) = fun P =>
      ∑ y, Set.indicator {x | A.play x = y} (fun x => loss x y) P := by
    funext P
    simp [Set.indicator, Fintype.sum_ite_eq]
  rw [he]
  exact integrable_finset_sum _ (fun y _ => (loss_integrable q.law y).indicator (A.borel y))

theorem adaptive_le_horizon (q : Tape T) (A : Opponent T) : adaptiveRisk q A ≤ T := by
  calc
    _ ≤ ∫ _P, (T : ℝ) ∂q.law := integral_mono (adaptive_integrable q A) (integrable_const _)
      (fun P => (error_bounds (A.play P) (path P (A.play P))).2)
    _ = _ := by simp

theorem lottery_measure {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (Q : Lottery α) : ∃ μ : Measure α, IsProbabilityMeasure μ ∧
      ∀ f : α → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) = Q.avg f := by
  induction Q with
  | pure a => exact ⟨Measure.dirac a, inferInstance, fun f => ⟨integrable_dirac, integral_dirac f a⟩⟩
  | mix w _ _ ha hb =>
    obtain ⟨μ, hμ, hm⟩ := ha
    obtain ⟨ν, hν, hn⟩ := hb
    refine ⟨ENNReal.ofReal (1-w.val) • μ + ENNReal.ofReal w.val • ν, ?_, fun f => ?_⟩
    · constructor
      simp [Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add
        (sub_nonneg.mpr w.property.2) w.property.1]
    · have h₁ := (hm f).1.smul_measure (c := ENNReal.ofReal (1-w.val)) ENNReal.ofReal_ne_top
      have h₂ := (hn f).1.smul_measure (c := ENNReal.ofReal w.val) ENNReal.ofReal_ne_top
      refine ⟨h₁.add_measure h₂, ?_⟩
      rw [integral_add_measure h₁ h₂, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (sub_nonneg.mpr w.property.2), ENNReal.toReal_ofReal w.property.1,
        (hm f).2, (hn f).2]
      rfl

theorem oblivious_upper (q : Tape T) {r : ℝ} (h : ∀ y, fixedRisk q y ≤ r) : O T ≤ r := by
  have hb : BddBelow (Set.range (fun a : Tape T => ⨆ y, fixedRisk a y)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    refine le_ciSup_of_le (Finite.bddAbove_range _) (fun _ => false) ?_
    exact integral_nonneg (fun P => (error_bounds _ (path P _)).1)
  exact (ciInf_le hb q).trans (ciSup_le h)

theorem oblivious_le_bayes (T : ℕ) : O T ≤ B T := by
  by_contra! hn
  obtain ⟨r, hr, hr'⟩ := exists_between hn
  obtain ⟨Q, hQ⟩ := grid_minimax hr
  obtain ⟨μ, hμ, h⟩ := lottery_measure (Q.map asPolicy)
  let q : Tape T := ⟨μ, hμ⟩
  apply (not_le.mpr hr')
  apply oblivious_upper q
  intro y
  change (∫ P, loss P y ∂μ) ≤ r
  rw [(h (fun P => loss P y)).2, avg_map]
  exact (hQ y).le

theorem bayes_le_oblivious (T : ℕ) : B T ≤ O T := by
  apply le_ciInf
  intro q
  apply ciSup_le
  intro μ
  have hi : ∀ y ∈ (univ : Finset (BinarySequence T)),
      Integrable (fun P => μ.prob y * loss P y) q.law := fun y _ => (loss_integrable q.law y).const_mul _
  have he : (∫ P, μ.ev (loss P) ∂q.law) = μ.ev (fixedRisk q) := by
    unfold Law.ev fixedRisk
    rw [integral_finset_sum univ hi]
    simp only [integral_const_mul]
  have hb : BddBelow (Set.range (fun P : Policy T => μ.ev (loss P))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact (ev_const μ 0).symm.trans_le (ev_mono μ (fun y => (error_bounds y (path P y)).1))
  calc
    _ = ∫ _P, (⨅ P : Policy T, μ.ev (loss P)) ∂q.law := by simp
    _ ≤ ∫ P, μ.ev (loss P) ∂q.law := integral_mono (integrable_const _)
      (integrable_finset_sum _ hi) (fun P => ciInf_le hb P)
    _ = _ := he
    _ ≤ _ := (ev_mono μ (g := fun _ => ⨆ y, fixedRisk q y)
      (fun y => le_ciSup (Finite.bddAbove_range _) y)).trans_eq (ev_const μ _)

theorem oblivious_le_adaptive (T : ℕ) : O T ≤ V T := by
  apply le_ciInf
  intro q
  apply oblivious_upper q
  intro y
  have hb : BddAbove (Set.range (adaptiveRisk q)) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨A, rfl⟩
    exact adaptive_le_horizon q A
  exact le_ciSup hb (fixed y)

theorem fractional_le_oblivious (T : ℕ) : F T ≤ O T :=
  (fractional_le_bayes T).trans (bayes_le_oblivious T)

theorem four_game_sandwich (T : ℕ) : F T ≤ B T ∧ B T = O T ∧ O T ≤ V T :=
  ⟨fractional_le_bayes T, le_antisymm (bayes_le_oblivious T) (oblivious_le_bayes T),
    oblivious_le_adaptive T⟩

/-- The logarithmic rate is defined on positive values at every nonempty horizon. -/
theorem game_value_bounds (h : 1 ≤ T) :
    1/2 ≤ F T ∧ F T ≤ B T ∧ B T = O T ∧ O T ≤ V T ∧ V T ≤ T := by
  refine ⟨fractional_half h, fractional_le_bayes T, (four_game_sandwich T).2.1,
    oblivious_le_adaptive T, ?_⟩
  have hb : BddBelow (Set.range (fun q : Tape T => ⨆ A, adaptiveRisk q A)) := by
    refine ⟨O T, ?_⟩
    rintro _ ⟨q, rfl⟩
    have hs : BddAbove (Set.range (adaptiveRisk q)) := by
      refine ⟨(T:ℝ), ?_⟩
      rintro _ ⟨A, rfl⟩
      exact adaptive_le_horizon q A
    exact oblivious_upper q (fun y => le_ciSup hs (fixed y))
  obtain ⟨q⟩ := (inferInstance : Nonempty (Tape T))
  exact (ciInf_le hb q).trans (ciSup_le (adaptive_le_horizon q))

end FourGames

end OneExponent
