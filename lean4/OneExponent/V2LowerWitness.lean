import OneExponent.V2Bounds
import OneExponent.WordPressure
import Mathlib.Data.Real.Pi.Bounds

/-! Exact real arithmetic for the ordered-walk inequality (Noarov, Lemma 6.2).
The probabilistic inequality itself is a hypothesis, not a consequence of numerical algebra. -/
noncomputable section
namespace OneExponent.V2LowerWitness

def I (u v : ℝ) : ℝ := (u^2 + (1-v)^2/v)/4
def vx (w v : ℝ) : ℝ := (w+3*v)/2-4*v/Real.pi
def A (c w v : ℝ) : ℝ := I (Real.sqrt 2*c) w + 3*I 0 v
def B (c w v : ℝ) : ℝ := I (c-2*Real.sqrt (v/Real.pi)) (vx w v)
def gamma62 (c w v : ℝ) : ℝ := (4-A c w v-B c w v)/(7-2*B c w v)
def c₀ : ℝ := -49/491
def w₀ : ℝ := 375/389
def v₀ : ℝ := 410/397

theorem witness_domain : 0 < w₀ ∧ 0 < v₀ := by norm_num [w₀,v₀]

theorem pi_ratio_bracket :
    0.328733131827 < v₀/Real.pi ∧ v₀/Real.pi < 0.328733131828 := by
  constructor
  · apply (lt_div_iff₀ Real.pi_pos).2
    unfold v₀
    linarith only [Real.pi_lt_d20]
  · apply (div_lt_iff₀ Real.pi_pos).2
    unfold v₀
    linarith only [Real.pi_gt_d20]

theorem sqrt_ratio_bracket :
    0.57335253712 < Real.sqrt (v₀/Real.pi) ∧
      Real.sqrt (v₀/Real.pi) < 0.57335253713 := by
  obtain ⟨h1,h2⟩ := pi_ratio_bracket
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2
    linarith only [h1]
  · apply (Real.sqrt_lt (by linarith) (by norm_num)).2
    linarith only [h2]

theorem vx_bracket : 0.71619100198 < vx w₀ v₀ ∧ vx w₀ v₀ < 0.71619100200 := by
  obtain ⟨h1,h2⟩ := pi_ratio_bracket
  rw [vx, mul_div_assoc]
  unfold w₀ v₀ at *
  constructor <;> linarith only [h1,h2]

theorem vx_pos : 0 < vx w₀ v₀ := by linarith only [vx_bracket.1]

theorem A_bracket : 0.00609426431 < A c₀ w₀ v₀ ∧ A c₀ w₀ v₀ < 0.00609426432 := by
  norm_num [A,I,c₀,w₀,v₀,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- The cancellation in 4B is exact, without suppressing the reciprocal variance. -/
theorem B_cancel (c w v : ℝ) (hv : 0 ≤ v) (hx : vx w v ≠ 0) :
    4 * B c w v = c^2-4*c*Real.sqrt (v/Real.pi)+(w+3*v)/2-2+1/vx w v := by
  have hs := Real.sq_sqrt (div_nonneg hv Real.pi_pos.le)
  have h : 4*(v/Real.pi) + vx w v = (w+3*v)/2 := by unfold vx; ring
  have recip (x : ℝ) (hx : x ≠ 0) : (1-x)^2/x = x-2+1/x := by
    field_simp
    ring
  unfold B I
  rw [recip _ hx]
  linear_combination 4*hs + h

theorem B_bracket : 0.41655808335 < B c₀ w₀ v₀ ∧ B c₀ w₀ v₀ < 0.41655808338 := by
  obtain ⟨hx,hx'⟩ := vx_bracket
  obtain ⟨ha,ha'⟩ := sqrt_ratio_bracket
  have hlo : 1.39627557063 < 1 / vx w₀ v₀ := by
    apply (lt_div_iff₀ vx_pos).2; linarith only [hx']
  have hhi : 1 / vx w₀ v₀ < 1.39627557068 := by
    apply (div_lt_iff₀ vx_pos).2; linarith only [hx]
  have he := B_cancel c₀ w₀ v₀ witness_domain.2.le vx_pos.ne'
  generalize B c₀ w₀ v₀ = b at *
  generalize Real.sqrt (v₀/Real.pi) = a at *
  generalize (1:ℝ)/vx w₀ v₀ = t at *
  unfold c₀ w₀ v₀ at he
  constructor <;> linarith only [he,hlo,hhi,ha,ha']

theorem gamma62_denom_pos : 0 < 7-2*B c₀ w₀ v₀ := by linarith only [B_bracket.2]

theorem gamma62_witness_enclosure :
    0.580090001535 < gamma62 c₀ w₀ v₀ ∧ gamma62 c₀ w₀ v₀ < 0.580090001539 := by
  unfold gamma62
  constructor
  · apply (lt_div_iff₀ gamma62_denom_pos).2
    linarith only [A_bracket.2,B_bracket.1]
  · apply (div_lt_iff₀ gamma62_denom_pos).2
    linarith only [A_bracket.1,B_bracket.2]

theorem gamma62_witness_gt : 58009/100000 < gamma62 c₀ w₀ v₀ := by
  unfold gamma62
  apply (lt_div_iff₀ gamma62_denom_pos).2
  linarith only [A_bracket.2,B_bracket.1]

theorem gamma62_witness_gt_hand : 58008/100000 < gamma62 c₀ w₀ v₀ :=
  lt_trans (by norm_num) gamma62_witness_gt

theorem ordered_walk_implies_floor (γ : ℝ)
    (h : 5-7*γ ≤ 1+A c₀ w₀ v₀-(2*γ-1)*B c₀ w₀ v₀) :
    58009/100000 < γ := by
  apply gamma62_witness_gt.trans_le
  unfold gamma62
  apply (div_le_iff₀ gamma62_denom_pos).2
  linarith only [h]

/-- The Corollary 2.11 change of parameters on the binary domain. -/
theorem cor211_bridge (γ : ℝ) (hl : 1/2 ≤ γ) (hu : γ ≤ 2/3) :
    let s := (2*γ-1)/(1-γ)
    let q := 1/(2-2*γ)
    0 ≤ s ∧ s ≤ 1 ∧ 1 ≤ q ∧ q ≤ 3/2 ∧
      2*γ-1 = s/(2+s) ∧ q = 1/(1-(2*γ-1)) ∧ q = 1+s/2 ∧
      2*(2*γ-1)*q = s ∧ g_of_s_real s = γ := by
  let s := (2*γ-1)/(1-γ)
  have hd : 0 < 1-γ := by linarith
  have hd' : 0 < 2-2*γ := by linarith
  have hs : 0 ≤ s := div_nonneg (by linarith) hd.le
  have hsd : 0 < 2+s := by linarith
  have he : s*(1-γ) = 2*γ-1 := div_mul_cancel₀ _ hd.ne'
  dsimp only
  change 0 ≤ s ∧ s ≤ 1 ∧ _ ∧ _ ∧ 2*γ-1 = s/(2+s) ∧ _ ∧ _ = 1+s/2 ∧ _ = s ∧ g_of_s_real s = γ
  refine ⟨hs,(div_le_iff₀ hd).2 (by linarith),(le_div_iff₀ hd').2 (by linarith),
    (div_le_iff₀ hd').2 (by linarith), (eq_div_iff hsd.ne').2 (by linarith only [he]),
    by congr 1; ring, (div_eq_iff hd'.ne').2 (by linarith only [he]), ?_, ?_⟩
  · change 2*(2*γ-1)*(1/(2-2*γ)) = s
    rw [mul_one_div]
    exact (div_eq_iff hd'.ne').2 (by linarith only [he])
  · exact (div_eq_iff hsd.ne').2 (by linarith only [he])

/-- On the project's *finite words*, the q-root score comparison for every word
is equivalent to the actual supremum bound for D. This equivalence proves neither
inequality in isolation and uses no probabilistic representation theorem. -/
theorem cor211_finite_word_iff (γ : ℝ) (hl : 1/2 ≤ γ) (hu : γ ≤ 2/3) (N : ℕ) :
    let s := (2*γ-1)/(1-γ)
    let q := 1/(2-2*γ)
    D s N ≤ (N:ℝ)^s ↔ ∀ w : Word N,
      (score (fun x : ℝ => x^q) w)^(1/q) ≤ (N:ℝ)^(2*(2*γ-1)) := by
  let s := (2*γ-1)/(1-γ)
  let q := 1/(2-2*γ)
  change D s N ≤ (N:ℝ)^s ↔ ∀ w : Word N,
    (score (fun x : ℝ => x^q) w)^(1/q) ≤ (N:ℝ)^(2*(2*γ-1))
  obtain ⟨hs,_,hq,_,_,_,hq',he,_⟩ := cor211_bridge γ hl hu
  change 0 ≤ s at hs
  change 1 ≤ q at hq
  change q = 1+s/2 at hq'
  change 2*(2*γ-1)*q = s at he
  have hq0 : 0 < q := by linarith
  have hpow : s*(1/q) = 2*(2*γ-1) := by rw [mul_one_div,div_eq_iff hq0.ne',he]
  have heq (w : Word N) : ((score (fun x : ℝ => x^q) w)^(1/q) ≤ (N:ℝ)^(2*(2*γ-1))) ↔
      Z s w ≤ (N:ℝ)^s := by
    rw [← hpow, Real.rpow_mul (Nat.cast_nonneg _),
      show score (fun x : ℝ => x^q) w = Z s w by rw [hq']; rfl]
    exact Real.rpow_le_rpow_iff (Z_nonneg _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (one_div_pos.mpr hq0)
  constructor
  · intro h w
    exact (heq w).2 ((Z_le_D (by linarith) w).trans h)
  · intro h
    exact ciSup_le (fun w => (heq w).1 (h w))

theorem s_threshold_iff {s : ℝ} (hs : -2 < s) :
    16018/41991 < s ↔ 58009/100000 < g_of_s_real s := by
  unfold g_of_s_real
  rw [lt_div_iff₀ (by linarith : 0 < 2+s)]
  constructor <;> intro h <;> linarith

theorem unrestricted_threshold_false :
    ¬ (∀ s : ℝ, 16018/41991 < s ↔ 58009/100000 < g_of_s_real s) := by
  intro h
  have hh := h (-3)
  norm_num [g_of_s_real] at hh

end OneExponent.V2LowerWitness
