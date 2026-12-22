import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Unconditional Stationary-Walk Universal Wall (`> 0.605432 > 3/5`)

Proves unconditionally for all real `k > 0`, `β > 0` with `q := β - 1 / (2 * k)`:
1. If `β * (2 * u)^(k * β) * (2 * (1 - u))^(k * (1 - β)) ≤ 2 * u` at `u = 70273 / 100000`,
   then `q < 1000000 / 605432 - 1`.
2. When `q ≥ 0` (equivalently `2 * k * β ≥ 1`), inverting gives
   `1 / (1 + q) > 605432 / 1000000 > 3 / 5`.
3. In the complementary regime `β ≤ 1 / 2` (with `2 * k * β ≥ 1`), one directly gets
   `1 / (1 + q) > 2 / 3 > 605432 / 1000000 > 3 / 5`.

Zero external certificates, zero `sorry`, zero custom axioms.
-/

namespace OneExponent.UniversalWall0605

noncomputable section

/-- Rational probe point `u = 0.70273` from the cross-length obstruction. -/
def uProbe : ℝ := 70273 / 100000

/-- Certified universal wall threshold `g = 0.605432 > 3 / 5`. -/
def gWall : ℝ := 605432 / 1000000

/-- Corresponding exponent threshold `q_0 = 1 / gWall - 1 = 49321 / 75679`. -/
def qWall : ℝ := 1 / gWall - 1

/-- Tangent anchor point `k_0 = 3.97382`. -/
def kAnchor : ℝ := 397382 / 100000

/-- The Noarov / stationary-walk cross-length admissibility inequality at `(k, β, u)`. -/
def StationaryWalkAdmissible (k β u : ℝ) : Prop :=
  β * (2 * u) ^ (k * β) * (2 * (1 - u)) ^ (k * (1 - β)) ≤ 2 * u

theorem qWall_eq : qWall = 49321 / 75679 := by
  norm_num [qWall, gWall]

theorem gWall_gt_three_fifths : (3 : ℝ) / 5 < gWall := by
  norm_num [gWall]

/-- Elementary algebraic tangent lower bound for `k ↦ log (q₀ + 1 / (2 * k))` on `k > 0`.
Uses only `Real.log_le_sub_one_of_pos`, avoiding any second-derivative machinery. -/
theorem log_tangent_lower {q₀ k₀ k : ℝ} (hq : 0 < q₀) (hk₀ : 0 < k₀) (hk : 0 < k) :
    Real.log (q₀ + 1 / (2 * k₀)) - (k - k₀) / (k₀ * (2 * q₀ * k₀ + 1)) ≤
      Real.log (q₀ + 1 / (2 * k)) := by
  have hb₀ : 0 < q₀ + 1 / (2 * k₀) := by positivity
  have hb : 0 < q₀ + 1 / (2 * k) := by positivity
  have hden₀ : 0 < 2 * q₀ * k₀ + 1 := by positivity
  have hden : 0 < 2 * q₀ * k + 1 := by positivity
  have hratio_pos : 0 < (q₀ + 1 / (2 * k₀)) / (q₀ + 1 / (2 * k)) := div_pos hb₀ hb
  have hlog : Real.log ((q₀ + 1 / (2 * k₀)) / (q₀ + 1 / (2 * k))) ≤
      (q₀ + 1 / (2 * k₀)) / (q₀ + 1 / (2 * k)) - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  rw [Real.log_div hb₀.ne' hb.ne'] at hlog
  have hident : (q₀ + 1 / (2 * k₀)) / (q₀ + 1 / (2 * k)) - 1 =
      (k - k₀) / (k₀ * (2 * q₀ * k + 1)) := by
    field_simp [hk₀.ne', hk.ne', hb.ne', hden.ne']
    ring
  rw [hident] at hlog
  have hdiff : (k - k₀) / (k₀ * (2 * q₀ * k₀ + 1)) - (k - k₀) / (k₀ * (2 * q₀ * k + 1)) =
      2 * q₀ * (k - k₀) ^ 2 / (k₀ * (2 * q₀ * k₀ + 1) * (2 * q₀ * k + 1)) := by
    field_simp [hk₀.ne', hden₀.ne', hden.ne']
    ring
  have hnonneg : 0 ≤ 2 * q₀ * (k - k₀) ^ 2 / (k₀ * (2 * q₀ * k₀ + 1) * (2 * q₀ * k + 1)) := by
    positivity
  linarith

/-- Helper: derive `L ≤ Real.log y` from `Real.exp_bound` when `|L| ≤ 1` and `y > 0`. -/
private theorem log_ge_of_exp_bound {y L : ℝ} {n : ℕ} (hy : 0 < y) (hL : |L| ≤ 1) (hn : 0 < n)
    (hsum : (∑ m ∈ Finset.range n, L ^ m / (m.factorial : ℝ)) +
      |L| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) ≤ y) :
    L ≤ Real.log y := by
  have hb := Real.exp_bound hL hn
  have hexp : Real.exp L ≤ y := by
    have h1 := (abs_sub_le_iff.mp hb).1
    linarith
  exact (Real.le_log_iff_exp_le hy).mpr hexp

/-- Helper: derive `Real.log y ≤ U` from `Real.exp_bound` when `|U| ≤ 1` and `y > 0`. -/
private theorem log_le_of_exp_bound {y U : ℝ} {n : ℕ} (hy : 0 < y) (hU : |U| ≤ 1) (hn : 0 < n)
    (hsum : y ≤ (∑ m ∈ Finset.range n, U ^ m / (m.factorial : ℝ)) -
      |U| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n))) :
    Real.log y ≤ U := by
  have hb := Real.exp_bound hU hn
  have hexp : y ≤ Real.exp U := by
    have h2 := (abs_sub_le_iff.mp hb).2
    linarith
  exact (Real.log_le_iff_le_exp hy).mpr hexp

private theorem log_2u_ge : (3403646513 : ℝ) / 10000000000 ≤ Real.log (2 * uProbe) := by
  apply log_ge_of_exp_bound (n := 11)
  · norm_num [uProbe]
  · rw [abs_of_nonneg (by norm_num)]; norm_num
  · decide
  · simp [Finset.sum_range_succ, Nat.factorial, uProbe]
    rw [abs_of_nonneg (by norm_num)]; norm_num

private theorem log_2mu_ge : -(5199672817 : ℝ) / 10000000000 ≤ Real.log (2 * (1 - uProbe)) := by
  apply log_ge_of_exp_bound (n := 12)
  · norm_num [uProbe]
  · rw [abs_of_nonpos (by norm_num)]; norm_num
  · decide
  · simp [Finset.sum_range_succ, Nat.factorial, uProbe]
    rw [abs_of_nonpos (by norm_num)]; norm_num

private theorem log_b0_ge :
    -(1258122349 : ℝ) / 5000000000 ≤ Real.log (qWall + 1 / (2 * kAnchor)) := by
  apply log_ge_of_exp_bound (n := 10)
  · norm_num [qWall, gWall, kAnchor]
  · rw [abs_of_nonpos (by norm_num)]; norm_num
  · decide
  · simp [Finset.sum_range_succ, Nat.factorial, qWall, gWall, kAnchor]
    rw [abs_of_nonpos (by norm_num)]; norm_num

private theorem log_4umu_le :
    Real.log (4 * uProbe * (1 - uProbe)) ≤ -(1796026303 : ℝ) / 10000000000 := by
  apply log_le_of_exp_bound (n := 10)
  · norm_num [uProbe]
  · rw [abs_of_nonpos (by norm_num)]; norm_num
  · decide
  · simp [Finset.sum_range_succ, Nat.factorial, uProbe]
    rw [abs_of_nonpos (by norm_num)]; norm_num

/-- Strict positivity of the barrier function `D(k)` at `q = qWall` for all real `k > 0`. -/
theorem barrier_pos {k : ℝ} (hk : 0 < k) :
    0 < k * (qWall * Real.log (2 * uProbe) + (1 - qWall) * Real.log (2 * (1 - uProbe))) +
      Real.log (qWall + 1 / (2 * k)) - (1 / 2) * Real.log (4 * uProbe * (1 - uProbe)) := by
  have hq : 0 < qWall := by norm_num [qWall, gWall]
  have h1q : 0 < 1 - qWall := by norm_num [qWall, gWall]
  have hk₀ : 0 < kAnchor := by norm_num [kAnchor]
  have htan := log_tangent_lower hq hk₀ hk
  have hA : qWall * ((3403646513 : ℝ) / 10000000000) +
      (1 - qWall) * (-(5199672817 : ℝ) / 10000000000) ≤
      qWall * Real.log (2 * uProbe) + (1 - qWall) * Real.log (2 * (1 - uProbe)) := by
    nlinarith [log_2u_ge, log_2mu_ge]
  have hslope : 0 ≤ qWall * ((3403646513 : ℝ) / 10000000000) +
      (1 - qWall) * (-(5199672817 : ℝ) / 10000000000) -
      1 / (kAnchor * (2 * qWall * kAnchor + 1)) := by
    norm_num [qWall, gWall, kAnchor]
  have hintercept : 0 < -(1258122349 : ℝ) / 5000000000 -
      (1 / 2) * (-(1796026303 : ℝ) / 10000000000) +
      1 / (2 * qWall * kAnchor + 1) := by
    norm_num [qWall, gWall, kAnchor]
  have hlin : (k - kAnchor) / (kAnchor * (2 * qWall * kAnchor + 1)) =
      k * (1 / (kAnchor * (2 * qWall * kAnchor + 1))) - 1 / (2 * qWall * kAnchor + 1) := by
    have hk0ne : kAnchor ≠ 0 := hk₀.ne'
    have hdenne : 2 * qWall * kAnchor + 1 ≠ 0 := by positivity
    field_simp [hk0ne, hdenne]
    ring
  have hmul : k * (1 / (kAnchor * (2 * qWall * kAnchor + 1))) ≤
      k * (qWall * Real.log (2 * uProbe) + (1 - qWall) * Real.log (2 * (1 - uProbe))) := by
    nlinarith
  linarith [log_b0_ge, log_4umu_le]

/-- Unconditional upper bound on `q = β - 1 / (2 * k)` under stationary-walk admissibility
at `u = 70273 / 100000`. -/
theorem q_lt_qWall_of_admissible {k β : ℝ} (hk : 0 < k) (hβ : 0 < β)
    (hadm : StationaryWalkAdmissible k β uProbe) :
    β - 1 / (2 * k) < 1000000 / 605432 - 1 := by
  suffices h : β - 1 / (2 * k) < qWall by
    have hqeq : qWall = (1000000 : ℝ) / 605432 - 1 := by norm_num [qWall, gWall]
    linarith
  by_contra hge
  push_neg at hge
  have h2u_pos : 0 < 2 * uProbe := by norm_num [uProbe]
  have h2mu_pos : 0 < 2 * (1 - uProbe) := by norm_num [uProbe]
  have hlog_ad : Real.log (β * (2 * uProbe) ^ (k * β) * (2 * (1 - uProbe)) ^ (k * (1 - β))) ≤
      Real.log (2 * uProbe) := by
    apply Real.log_le_log
    · positivity
    · exact hadm
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hβ.ne' (by positivity),
      Real.log_rpow h2u_pos, Real.log_rpow h2mu_pos] at hlog_ad
  have hβ_ge : qWall + 1 / (2 * k) ≤ β := by linarith
  have hlog_β : Real.log (qWall + 1 / (2 * k)) ≤ Real.log β :=
    Real.log_le_log (by norm_num [qWall, gWall]; positivity) hβ_ge
  have hlog_diff_pos : 0 < Real.log (2 * uProbe) - Real.log (2 * (1 - uProbe)) := by
    have : 2 * (1 - uProbe) < 2 * uProbe := by norm_num [uProbe]
    linarith [Real.log_lt_log h2mu_pos this]
  have hmono : k * (qWall + 1 / (2 * k)) * Real.log (2 * uProbe) +
      k * (1 - (qWall + 1 / (2 * k))) * Real.log (2 * (1 - uProbe)) ≤
      k * β * Real.log (2 * uProbe) + k * (1 - β) * Real.log (2 * (1 - uProbe)) := by
    have hsub : (k * β * Real.log (2 * uProbe) + k * (1 - β) * Real.log (2 * (1 - uProbe))) -
        (k * (qWall + 1 / (2 * k)) * Real.log (2 * uProbe) +
          k * (1 - (qWall + 1 / (2 * k))) * Real.log (2 * (1 - uProbe))) =
        k * (β - (qWall + 1 / (2 * k))) *
          (Real.log (2 * uProbe) - Real.log (2 * (1 - uProbe))) := by ring
    nlinarith [mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hβ_ge)) hlog_diff_pos.le]
  have h4umu : Real.log (4 * uProbe * (1 - uProbe)) =
      Real.log (2 * uProbe) + Real.log (2 * (1 - uProbe)) := by
    rw [show 4 * uProbe * (1 - uProbe) = (2 * uProbe) * (2 * (1 - uProbe)) by ring,
        Real.log_mul h2u_pos.ne' h2mu_pos.ne']
  have hcancel : k * (qWall + 1 / (2 * k)) * Real.log (2 * uProbe) +
      k * (1 - (qWall + 1 / (2 * k))) * Real.log (2 * (1 - uProbe)) - Real.log (2 * uProbe) =
      k * (qWall * Real.log (2 * uProbe) + (1 - qWall) * Real.log (2 * (1 - uProbe))) -
      (1 / 2) * (Real.log (2 * uProbe) + Real.log (2 * (1 - uProbe))) := by
    field_simp [hk.ne']
    ring
  have hbar := barrier_pos hk
  linarith

/-- Inverted universal wall for `q ≥ 0` (i.e. `2 * k * β ≥ 1`):
`1 / (1 + q) > 605432 / 1000000`. -/
theorem universal_wall_gt_0605432 {k β : ℝ} (hk : 0 < k) (hβ : 0 < β)
    (hq_nonneg : 1 ≤ 2 * k * β) (hadm : StationaryWalkAdmissible k β uProbe) :
    (605432 : ℝ) / 1000000 < 1 / (1 + (β - 1 / (2 * k))) := by
  have hq_lt := q_lt_qWall_of_admissible hk hβ hadm
  have hq0 : 0 ≤ β - 1 / (2 * k) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * k)]
    linarith
  have hden_pos : 0 < 1 + (β - 1 / (2 * k)) := by linarith
  rw [lt_div_iff₀ hden_pos]
  linarith

/-- Strict separation from `3 / 5` under stationary-walk admissibility when `2 * k * β ≥ 1`. -/
theorem universal_wall_gt_three_fifths {k β : ℝ} (hk : 0 < k) (hβ : 0 < β)
    (hq_nonneg : 1 ≤ 2 * k * β) (hadm : StationaryWalkAdmissible k β uProbe) :
    (3 : ℝ) / 5 < 1 / (1 + (β - 1 / (2 * k))) :=
  lt_trans (by norm_num) (universal_wall_gt_0605432 hk hβ hq_nonneg hadm)

/-- Complementary `β ≤ 1 / 2` regime (no admissibility inequality needed):
when `2 * k * β ≥ 1`, `1 / (1 + q) > 2 / 3 > 605432 / 1000000 > 3 / 5`. -/
theorem universal_wall_beta_le_half {k β : ℝ} (hk : 0 < k) (hβ_le : β ≤ 1 / 2)
    (hq_nonneg : 1 ≤ 2 * k * β) :
    (2 : ℝ) / 3 < 1 / (1 + (β - 1 / (2 * k))) := by
  have hinv_pos : 0 < 1 / (2 * k) := by positivity
  have hq0 : 0 ≤ β - 1 / (2 * k) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * k)]
    linarith
  have hden_pos : 0 < 1 + (β - 1 / (2 * k)) := by linarith
  rw [lt_div_iff₀ hden_pos]
  linarith

/-- Full domain-complete universal wall combining `β ≤ 1 / 2` and `β > 1 / 2` admissibility. -/
theorem universal_wall_complete {k β : ℝ} (hk : 0 < k) (hβ : 0 < β)
    (hq_nonneg : 1 ≤ 2 * k * β)
    (hcase : β ≤ 1 / 2 ∨ StationaryWalkAdmissible k β uProbe) :
    (605432 : ℝ) / 1000000 < 1 / (1 + (β - 1 / (2 * k))) := by
  rcases hcase with hle | hadm
  · exact lt_trans (by norm_num) (universal_wall_beta_le_half hk hle hq_nonneg)
  · exact universal_wall_gt_0605432 hk hβ hq_nonneg hadm

end
end OneExponent.UniversalWall0605
