import OneExponent.WordPressure

/-! Appendix C. Separated balances, Bernoulli moments, the counting-law slack
and the algebra of the selected group at a finite horizon. -/
noncomputable section
namespace OneExponent
open Real Finset

theorem separated_block_identity (d x : ℝ) (hd : d = 1 ∨ d = -1) :
    2 * max (d*x) 0 = |x| + d*x := by
  rcases hd with rfl | rfl <;> rcases le_total x 0 with h | h
  · rw [one_mul, max_eq_right h, abs_of_nonpos h]; ring
  · rw [one_mul, max_eq_left h, abs_of_nonneg h]; ring
  · rw [neg_one_mul, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
  · rw [neg_one_mul, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring

theorem separated_increment (d x y : ℝ) (hd : d = 1 ∨ d = -1) :
    2 * (max (d*y) 0 - max (d*x) 0) = |y| - |x| + d*(y-x) := by
  rw [mul_sub, separated_block_identity d y hd, separated_block_identity d x hd]
  ring

theorem near_charge (x y : ℝ) :
    let d : ℝ := if x ≤ y then 1 else -1
    0 ≤ max (d*y) 0 - max (d*x) 0 := by
  dsimp only
  apply sub_nonneg.mpr
  apply max_le_max _ le_rfl
  split <;> linarith

def bernoulliCumulant (p : ℝ) := p*(1-p)*(1-6*p*(1-p))

theorem bernoulli_fourth_cumulant (p : ℝ) :
    p*(1-p)^4 + (1-p)*(-p)^4 - 3*(p*(1-p))^2 = bernoulliCumulant p := by
  unfold bernoulliCumulant
  ring

theorem bernoulli_variance {p : ℝ} (hl : 1/4 ≤ p) (hu : p ≤ 3/4) :
    3/16 ≤ p*(1-p) ∧ p*(1-p) ≤ 1/4 := by
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (p-1/2)]

theorem bernoulli_fourth_cumulant_nonpos {p : ℝ} (hl : 1/4 ≤ p) (hu : p ≤ 3/4) :
    bernoulliCumulant p ≤ 0 := by
  have h := (bernoulli_variance hl hu).1
  unfold bernoulliCumulant
  apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
  nlinarith

theorem tight_constant_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/8) :
    1/96 < 1/6 - sqrt x / 2 + x / 6 := by
  have hs : sqrt x ≤ 3536/10000 := (sqrt_le_left (by norm_num)).mpr (by linarith)
  have hq := sq_sqrt hx
  nlinarith [sq_nonneg (sqrt x - 3536/10000)]

theorem block_gain {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    m / 96 ≤ max (m*x/12) (m*(1/6 - sqrt x/2 + x/6)) := by
  rcases le_total x (1/8) with h | h
  · exact le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_left (tight_constant_bound hx h).le hm])
  · exact le_max_of_le_left (by nlinarith)

theorem separated_constant {m ξ count : ℝ} :
    ξ/2 * (m/96/2) * count = ξ*m*count/384 := by ring

theorem counting_law_margin {z n s : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (hz : n ^ s < z) :
    0 < (log z - s * log n) / (2+s) := by
  have h := log_lt_log (rpow_pos_of_pos hn s) hz
  rw [log_rpow hn] at h
  exact div_pos (sub_pos.mpr h) (by linarith)

theorem counting_law_identity {z n s b : ℝ} (hs : 0 ≤ s) :
    let H := log z + (1+s/2)*b
    log n + H - b/2 - g_of_s_real s * (2*log n + H) = (log z - s*log n)/(2+s) := by
  have hp : 0 < 2+s := by linarith
  dsimp only [g_of_s_real]
  field_simp
  ring

theorem witness_slack {n : ℕ} {w : Word n} {s b : ℝ} (hn : 2 ≤ n) (hs : 0 ≤ s)
    (hb : 0 ≤ b) (hw : (n:ℝ) ^ s < Z s w) :
    let H := log (Z s w) + (1+s/2)*b
    ∃ e : ℝ, 0 < e ∧ 0 < 2*log n + H - e ∧
      g_of_s_real s < (log n + H - b/2 - 2*e)/(2*log n + H - e) := by
  let H := log (Z s w) + (1+s/2)*b
  have hp : (0:ℝ) < n := by positivity
  have hz := counting_law_margin hp hs hw
  rw [← counting_law_identity (b := b) hs] at hz
  have hlog := alphabet_log_pos hn
  have h₁ : 1 ≤ Z s w := (one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hs).trans hw.le
  have hh : 0 ≤ H := add_nonneg (log_nonneg h₁) (mul_nonneg (by linarith) hb)
  have hg : 0 ≤ g_of_s_real s := by unfold g_of_s_real; positivity
  let gap := log n + H - b/2 - g_of_s_real s * (2*log n + H)
  have hgap : 0 < gap := hz
  obtain ⟨e, he, hel⟩ := exists_between (lt_min hlog (div_pos hgap (by norm_num : (0:ℝ) < 2)))
  have he₁ := lt_of_lt_of_le hel (min_le_left _ _)
  have he₂ := lt_of_lt_of_le hel (min_le_right _ _)
  have hden : 0 < 2*log n + H - e := by linarith
  refine ⟨e, he, hden, (lt_div_iff₀ hden).mpr ?_⟩
  change g_of_s_real s * (2*log n + H - e) < log n + H - b/2 - 2*e
  unfold gap at he₂
  nlinarith

theorem exponent_identity {n P b s : ℝ} (hn : 0 < n) (hp : 0 < P) (hb : 0 < b) (hs : 0 ≤ s) :
    let R := n ^ s / (P/b) ^ (1+s/2)
    n^2 * (P/b) * R^2 = (n^2 * R) ^ (2 * g_of_s_real s) := by
  let R := n ^ s / (P/b) ^ (1+s/2)
  have hr : 0 < R := by unfold R; positivity
  have hv := div_pos hp hb
  have hl : log R = s*log n - (1+s/2)*log (P/b) := by
    unfold R
    rw [log_div (by positivity) (by positivity), log_rpow hn, log_rpow hv]
  have hd : 0 < 2+s := by linarith
  change n^2 * (P/b) * R^2 = (n^2 * R) ^ (2 * g_of_s_real s)
  refine log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
  rw [log_rpow (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) hv.ne', log_mul (by positivity) hr.ne', log_pow, log_pow, hl]
  norm_num [g_of_s_real]
  field_simp
  ring

theorem skip_capacity : (7:ℚ)^4 * ((8:ℚ)/1024)^2 < 1 := by norm_num

theorem skip_horizon {n R T : ℝ} (hu : n^2*R ≤ 8 * sqrt T / 1024)
    (hr : 0 ≤ R) (ht : 0 ≤ T) : (7*n)^4 * R^2 ≤ T := by
  have h := pow_le_pow_left₀ (mul_nonneg (sq_nonneg n) hr) hu 2
  have he : (7*n)^4 * R^2 ≤ (7:ℝ)^4 * (8 * sqrt T / 1024)^2 := by
    nlinarith
  apply he.trans
  rw [div_pow, mul_pow, sq_sqrt ht]
  linarith
end OneExponent
