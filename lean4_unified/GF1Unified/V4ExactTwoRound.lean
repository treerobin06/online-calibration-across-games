import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

namespace GF1Unified
namespace V4ExactTwoRound

/-! Exact two-round calibration separation theorems (v4_f4 binary and v4_f5
Theorem 4 multiclass for all k ≥ 3, plus the fractional upper witness for all
k ≥ 4 from §7.4 of PROOFS.md). -/

/-- Exact binary two-round fractional calibration value F_2(2) = 13 / 18. -/
def F2_val : ℚ := 13 / 18

/-- Exact binary two-round Bayes / oblivious point value B_2(2) = 3 / 4. -/
def B2_val : ℚ := 3 / 4

theorem binary_two_round_strict : F2_val < B2_val := by
  unfold F2_val B2_val
  norm_num

theorem binary_two_round_ratio : B2_val / F2_val = 27 / 26 := by
  unfold F2_val B2_val
  norm_num

theorem binary_two_round_gap : B2_val - F2_val = 1 / 36 := by
  unfold F2_val B2_val
  norm_num

/-- Exact multiclass two-round oblivious / Bayes value O_k(2) = B_k(2) = 4(k-1)/(k+1). -/
def Ok2 (k : ℚ) : ℚ := 4 * (k - 1) / (k + 1)

/-- Exact multiclass two-round adaptive value V_k(2) = 4(k^2-1)/(k(k+2)). -/
def Vk2 (k : ℚ) : ℚ := 4 * (k ^ 2 - 1) / (k * (k + 2))

/-- Exact closed-form gap V_k(2) - O_k(2) = 4(k-1)/(k(k+1)(k+2)) for all k ≥ 3. -/
theorem multiclass_two_round_gap (k : ℕ) (hk : 3 ≤ k) :
    Vk2 (k : ℚ) - Ok2 (k : ℚ) =
      4 * ((k : ℚ) - 1) / ((k : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
  have hk_q : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk0 : (k : ℚ) ≠ 0 := by linarith
  have hk1 : (k : ℚ) + 1 ≠ 0 := by linarith
  have hk2 : (k : ℚ) + 2 ≠ 0 := by linarith
  unfold Vk2 Ok2
  field_simp [hk0, hk1, hk2]
  ring

/-- Strict separation O_k(2) < V_k(2) for all k ≥ 3. -/
theorem multiclass_two_round_strict (k : ℕ) (hk : 3 ≤ k) :
    Ok2 (k : ℚ) < Vk2 (k : ℚ) := by
  have hk_q : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hgap := multiclass_two_round_gap k hk
  have hpos :
      0 < 4 * ((k : ℚ) - 1) / ((k : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
    have h0 : (0 : ℚ) < (k : ℚ) := by linarith
    have h1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
    have h2 : (0 : ℚ) < (k : ℚ) + 1 := by linarith
    have h3 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
    positivity
  linarith

theorem multiclass_k3_Ok2 : Ok2 3 = 2 := by
  unfold Ok2
  norm_num

theorem multiclass_k3_Vk2 : Vk2 3 = 32 / 15 := by
  unfold Vk2
  norm_num

theorem multiclass_k3_gap : Vk2 3 - Ok2 3 = 2 / 15 := by
  unfold Vk2 Ok2
  norm_num

/-! ### Exact fractional upper witness for all k ≥ 4 (v4_f5 §7.4)

We mix the two symmetric edge-midpoint policies from §7.1 (off-edge repetition
rates λ = 0 and λ = 1) with the genuinely fractional table from §7.4 using the
explicit convex weights
  w0 = 1 / (k - 2),
  w1 = (k - 1)(k - 4) / (k(k - 2)),
  wFrac = 2 / k.
For every k ≥ 4 these weights are nonnegative, sum to 1, equalize the equal- and
unequal-string payoffs to Fk2_ub(k) = (4k^2 - 8k + 6) / k^2, and satisfy
Fk2_ub(k) < Ok2(k) < Vk2(k). -/

/-- Edge policy (λ = 0) equal-string payoff. -/
def E0 : ℚ := 2

/-- Edge policy (λ = 0) unequal-string payoff. -/
def U0 (k : ℚ) : ℚ := 4 * (k - 2) / (k - 1)

/-- Edge policy (λ = 1) equal-string payoff. -/
def E1 (k : ℚ) : ℚ := 4 * (k - 1) / k

/-- Edge policy (λ = 1) unequal-string payoff. -/
def U1 (k : ℚ) : ℚ := 4 * (k - 2) / k

/-- Genuinely fractional table (§7.4) equal-string payoff E = 3 - 1/k. -/
def EFrac (k : ℚ) : ℚ := 3 - 1 / k

/-- Genuinely fractional table (§7.4) unequal-string payoff U = (4k - 11 + 5/k)/(k - 1). -/
def UFrac (k : ℚ) : ℚ := (4 * k - 11 + 5 / k) / (k - 1)

/-- Convex mixture weight on the λ = 0 edge policy. -/
def w0 (k : ℚ) : ℚ := 1 / (k - 2)

/-- Convex mixture weight on the λ = 1 edge policy. -/
def w1 (k : ℚ) : ℚ := (k - 1) * (k - 4) / (k * (k - 2))

/-- Convex mixture weight on the §7.4 fractional table. -/
def wFrac (k : ℚ) : ℚ := 2 / k

/-- Exact rational upper witness for F_k(2) valid for all k ≥ 4. -/
def Fk2_ub (k : ℚ) : ℚ := (4 * k ^ 2 - 8 * k + 6) / k ^ 2

theorem frac_table_weighted_avg (k : ℕ) (hk : 4 ≤ k) :
    (2 * EFrac (k : ℚ) + ((k : ℚ) - 1) * UFrac (k : ℚ)) / ((k : ℚ) + 1) =
      Ok2 (k : ℚ) - ((k : ℚ) - 3) / ((k : ℚ) * ((k : ℚ) + 1)) := by
  have hk_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk0 : (k : ℚ) ≠ 0 := by linarith
  have hk1 : (k : ℚ) + 1 ≠ 0 := by linarith
  have hkm1 : (k : ℚ) - 1 ≠ 0 := by linarith
  unfold EFrac UFrac Ok2
  field_simp [hk0, hk1, hkm1]
  ring

theorem Fk2_weights_nonneg (k : ℕ) (hk : 4 ≤ k) :
    0 ≤ w0 (k : ℚ) ∧ 0 ≤ w1 (k : ℚ) ∧ 0 ≤ wFrac (k : ℚ) := by
  have hk_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  unfold w0 w1 wFrac
  refine ⟨?_, ?_, ?_⟩
  · have h : (0 : ℚ) < (k : ℚ) - 2 := by linarith
    positivity
  · have h1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by linarith
    have h4 : (0 : ℚ) ≤ (k : ℚ) - 4 := by linarith
    have h2 : (0 : ℚ) < (k : ℚ) - 2 := by linarith
    have h0 : (0 : ℚ) < (k : ℚ) := by linarith
    positivity
  · have h0 : (0 : ℚ) < (k : ℚ) := by linarith
    positivity

theorem Fk2_weights_sum_one (k : ℕ) (hk : 4 ≤ k) :
    w0 (k : ℚ) + w1 (k : ℚ) + wFrac (k : ℚ) = 1 := by
  have hk_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk0 : (k : ℚ) ≠ 0 := by linarith
  have hkm2 : (k : ℚ) - 2 ≠ 0 := by linarith
  unfold w0 w1 wFrac
  field_simp [hk0, hkm2]
  ring

theorem Fk2_mix_equal_exact (k : ℕ) (hk : 4 ≤ k) :
    w0 (k : ℚ) * E0 + w1 (k : ℚ) * E1 (k : ℚ) + wFrac (k : ℚ) * EFrac (k : ℚ) =
      Fk2_ub (k : ℚ) := by
  have hk_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk0 : (k : ℚ) ≠ 0 := by linarith
  have hkm2 : (k : ℚ) - 2 ≠ 0 := by linarith
  unfold w0 w1 wFrac E0 E1 EFrac Fk2_ub
  field_simp [hk0, hkm2]
  ring

theorem Fk2_mix_unequal_exact (k : ℕ) (hk : 4 ≤ k) :
    w0 (k : ℚ) * U0 (k : ℚ) + w1 (k : ℚ) * U1 (k : ℚ) + wFrac (k : ℚ) * UFrac (k : ℚ) =
      Fk2_ub (k : ℚ) := by
  have hk_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk0 : (k : ℚ) ≠ 0 := by linarith
  have hkm1 : (k : ℚ) - 1 ≠ 0 := by linarith
  have hkm2 : (k : ℚ) - 2 ≠ 0 := by linarith
  unfold w0 w1 wFrac U0 U1 UFrac Fk2_ub
  field_simp [hk0, hkm1, hkm2]
  ring

/-- Exact gap O_k(2) - Fk2_ub(k) = 2(k-3)/(k^2(k+1)) for all k ≥ 4. -/
theorem Fk2_ub_gap (k : ℕ) (hk : 4 ≤ k) :
    Ok2 (k : ℚ) - Fk2_ub (k : ℚ) =
      2 * ((k : ℚ) - 3) / ((k : ℚ) ^ 2 * ((k : ℚ) + 1)) := by
  have hk_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk0 : (k : ℚ) ≠ 0 := by linarith
  have hk1 : (k : ℚ) + 1 ≠ 0 := by linarith
  unfold Ok2 Fk2_ub
  field_simp [hk0, hk1]
  ring

/-- Strict fractional separation Fk2_ub(k) < O_k(2) for all k ≥ 4. -/
theorem Fk2_ub_lt_Ok2 (k : ℕ) (hk : 4 ≤ k) :
    Fk2_ub (k : ℚ) < Ok2 (k : ℚ) := by
  have hk_q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hgap := Fk2_ub_gap k hk
  have hpos :
      0 < 2 * ((k : ℚ) - 3) / ((k : ℚ) ^ 2 * ((k : ℚ) + 1)) := by
    have h3 : (0 : ℚ) < (k : ℚ) - 3 := by linarith
    have h0 : (0 : ℚ) < (k : ℚ) := by linarith
    have h1 : (0 : ℚ) < (k : ℚ) + 1 := by linarith
    positivity
  linarith

/-- Full three-way strict separation Fk2_ub(k) < O_k(2) < V_k(2) for all k ≥ 4. -/
theorem multiclass_three_way_separation (k : ℕ) (hk : 4 ≤ k) :
    Fk2_ub (k : ℚ) < Ok2 (k : ℚ) ∧ Ok2 (k : ℚ) < Vk2 (k : ℚ) :=
  ⟨Fk2_ub_lt_Ok2 k hk, multiclass_two_round_strict k (by omega)⟩

theorem multiclass_k4_concrete :
    Fk2_ub 4 = 19 / 8 ∧ Ok2 4 = 12 / 5 ∧ Vk2 4 = 5 / 2 := by
  unfold Fk2_ub Ok2 Vk2
  norm_num

end V4ExactTwoRound
end GF1Unified
