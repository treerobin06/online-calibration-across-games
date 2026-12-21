import OneExponent.LowerTransfer
import OneExponent.MainEquivalence
import OneExponent.FourGames
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace OneExponent.Multiclass
open Finset Filter Real Topology Asymptotics

def Simplex3 := {p : Fin 3 → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
def TernarySeq (T : ℕ) := Fin T → Fin 3
instance (T : ℕ) : Fintype (TernarySeq T) := inferInstanceAs (Fintype (Fin T → Fin 3))
instance (T : ℕ) : Nonempty (TernarySeq T) := ⟨fun _ => 0⟩

def TernaryHistory (T : ℕ) := Σ n : Fin T, Fin n.val → Fin 3

def ternaryEntry {T : ℕ} (y : TernarySeq T) (t : Fin T) : TernaryHistory T :=
  ⟨t, fun s => y ⟨s.val, s.isLt.trans t.isLt⟩⟩

structure TernaryFractional (T : ℕ) where
  support : Finset Simplex3
  mass : TernaryHistory T → Simplex3 → ℝ
  nonneg : ∀ x p, 0 ≤ mass x p
  total : ∀ x, ∑ p ∈ support, mass x p = 1
  off : ∀ x p, p ∉ support → mass x p = 0

def simplexVertex : Simplex3 := ⟨fun i => if i = 0 then 1 else 0, by
  constructor
  · intro i; dsimp only; split <;> norm_num
  · simp⟩

instance (T : ℕ) : Nonempty (TernaryFractional T) := by
  classical
  exact ⟨⟨{simplexVertex}, fun _ p => if p = simplexVertex then 1 else 0, by
    intro x p; dsimp only; split <;> norm_num, by simp, by
    intro x p hp; simp only [mem_singleton] at hp; simp [hp]⟩⟩

def ternaryBucket {T : ℕ} (z : TernaryFractional T) (y : TernarySeq T)
    (p : Simplex3) (k : Fin 3) : ℝ :=
  ∑ t, z.mass (ternaryEntry y t) p * ((if y t = k then 1 else 0) - p.val k)

def ternaryCalibrationError {T : ℕ} (z : TernaryFractional T) (y : TernarySeq T) : ℝ :=
  ∑ p ∈ z.support, ∑ k : Fin 3, |ternaryBucket z y p k|

def F3 (T : ℕ) : ℝ := ⨅ z : TernaryFractional T, ⨆ y : TernarySeq T, ternaryCalibrationError z y

theorem ternary_fractional_law_lower {T : ℕ} (μ : Law (TernarySeq T)) {c : ℝ}
    (h : ∀ z : TernaryFractional T, c ≤ μ.ev (ternaryCalibrationError z)) : c ≤ F3 T := by
  unfold F3
  apply le_ciInf
  intro z
  refine (h z).trans ((ev_mono μ ?_).trans_eq (ev_const μ _))
  intro y
  exact le_ciSup (Finite.bddAbove_range _) y

theorem first_coordinate_identity (B B' d : ℝ) (hd : d = 1 ∨ d = -1) :
    (max (d * B') 0 - max (d * B) 0) - (|B'| - |B|) / 2 = d * (B' - B) / 2 := by
  linarith [separated_increment d B B' hd]

def g_coord (K : ℕ) : ℝ :=
  let w := (3999 / 4000 : ℝ) * (1 - (14531 / 64531 : ℝ) ^ (K - 2))
  (1 + w) / (2 + w)

theorem g_coord_lt_cap (K : ℕ) (_hK : 3 ≤ K) : g_coord K < 7999 / 11999 := by
  let q : ℝ := 14531 / 64531
  have hp : 0 < q ^ (K - 2) := pow_pos (by norm_num [q]) _
  have hb : q ^ (K - 2) ≤ 1 := pow_le_one₀ (by norm_num [q]) (by norm_num [q])
  unfold g_coord
  change (1 + (3999 / 4000) * (1 - q ^ (K - 2))) /
    (2 + (3999 / 4000) * (1 - q ^ (K - 2))) < 7999 / 11999
  apply (div_lt_iff₀ (by linarith)).2
  linarith

theorem g_coord_lt_two_thirds (K : ℕ) (hK : 3 ≤ K) : g_coord K < 2 / 3 :=
  (g_coord_lt_cap K hK).trans (by norm_num)

def vertexParameter (K : ℕ) : ℝ :=
  let j := Nat.log 2 (K - 1)
  (j : ℝ) + (((K - 1 : ℕ) : ℝ) - ((2 ^ j : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ)

def g_vertex (K : ℕ) : ℝ := (vertexParameter K + 12) / (vertexParameter K + 26)

private theorem parameter_bounds {K : ℕ} (hK : 3 ≤ K) :
    (Nat.log 2 (K - 1) : ℝ) ≤ vertexParameter K ∧
      vertexParameter K < (Nat.log 2 (K - 1) : ℝ) + 1 := by
  have h0 : K - 1 ≠ 0 := by omega
  have hlo : (2 : ℕ) ^ Nat.log 2 (K - 1) ≤ K - 1 := Nat.pow_log_le_self 2 h0
  have hhi : K - 1 < (2 : ℕ) ^ (Nat.log 2 (K - 1)).succ :=
    Nat.lt_pow_succ_log_self (by decide) _
  rw [Nat.succ_eq_add_one, pow_succ] at hhi
  let u : ℝ := ((2 ^ Nat.log 2 (K - 1) : ℕ) : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have A : u ≤ ((K - 1 : ℕ) : ℝ) := by unfold u; exact_mod_cast hlo
  have B : ((K - 1 : ℕ) : ℝ) < u * 2 := by unfold u; exact_mod_cast hhi
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr A) hu.le)
  · apply add_lt_add_left
    exact (div_lt_iff₀ hu).2 (by linarith)

private theorem vertex_le_iff {K : ℕ} (hK : 3 ≤ K) :
    g_vertex K ≤ 2 / 3 ↔ vertexParameter K ≤ 16 := by
  have h := (parameter_bounds hK).1
  have hn : 0 ≤ (Nat.log 2 (K - 1) : ℝ) := by positivity
  unfold g_vertex
  rw [div_le_iff₀ (by linarith : 0 < vertexParameter K + 26)]
  constructor <;> intro hh <;> linarith

theorem g_vertex_lt_two_thirds_small (K : ℕ) (hK1 : 3 ≤ K) (hK2 : K ≤ 65536) :
    g_vertex K ≤ 2 / 3 := by
  apply (vertex_le_iff hK1).2
  have hj : Nat.log 2 (K - 1) < 16 := by
    apply (Nat.lt_pow_iff_log_lt (by decide) (by omega)).1
    change K - 1 < 65536
    omega
  have hh : (Nat.log 2 (K - 1) : ℝ) ≤ 15 := by exact_mod_cast (show Nat.log 2 (K - 1) ≤ 15 by omega)
  linarith [(parameter_bounds hK1).2]

theorem g_vertex_boundary : g_vertex 65537 = 2 / 3 := by
  have hl : 16 ≤ Nat.log 2 65536 := Nat.le_log_of_pow_le (by decide) (by norm_num)
  have hu : Nat.log 2 65536 < 17 := (Nat.lt_pow_iff_log_lt (by decide) (by decide)).1 (by norm_num)
  have h : Nat.log 2 65536 = 16 := by omega
  norm_num [g_vertex, vertexParameter, h]

theorem g_vertex_gt_two_thirds_large (K : ℕ) (hK : 65538 ≤ K) :
    2 / 3 < g_vertex K := by
  have hk : 3 ≤ K := by omega
  apply lt_of_not_ge
  intro hn
  have hle := (vertex_le_iff hk).1 hn
  have hl : 16 ≤ Nat.log 2 (K - 1) :=
    Nat.le_log_of_pow_le (by decide) (by change 65536 ≤ K - 1; omega)
  rcases eq_or_lt_of_le hl with he | he
  · have hh : (65536 : ℝ) < ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 65536 < K - 1 by omega)
    unfold vertexParameter at hle
    simp only [← he] at hle
    norm_num at hle
    linarith
  · have hreal : (16 : ℝ) < (Nat.log 2 (K - 1) : ℝ) := by exact_mod_cast he
    linarith [(parameter_bounds hk).1]

theorem g_vertex_tendsto_one : Tendsto g_vertex atTop (𝓝 1) := by
  have ht : Tendsto (fun K => vertexParameter K + 26) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop (2 ^ n + 3 : ℕ)] with K hK
    have hk : 3 ≤ K := (Nat.le_add_left 3 (2 ^ n)).trans hK
    have hlo : n ≤ Nat.log 2 (K - 1) := Nat.le_log_of_pow_le (by decide) (by omega)
    have hcast : (n : ℝ) ≤ (Nat.log 2 (K - 1) : ℝ) := by exact_mod_cast hlo
    linarith [(parameter_bounds hk).1]
  have hinv := tendsto_inv_atTop_zero.comp ht
  have hlim : Tendsto (fun K : ℕ => (1 : ℝ) - 14 * (vertexParameter K + 26)⁻¹)
      atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv :
      Tendsto (fun K : ℕ => 14 * (vertexParameter K + 26)⁻¹) atTop (𝓝 (14 * 0)))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with K hK
  have h := (parameter_bounds hK).1
  have hn : 0 ≤ (Nat.log 2 (K - 1) : ℝ) := by positivity
  have hne : vertexParameter K + 26 ≠ 0 := by linarith
  unfold g_vertex
  field_simp
  ring

def squareSide (T : ℕ) : ℕ := ⌊(T : ℝ) ^ ((1 : ℝ) / 8)⌋₊

theorem active_length_le_T (T : ℕ) : squareSide T ^ 2 * squareSide T ^ 6 ≤ T := by
  have hz : 0 ≤ (T : ℝ) ^ ((1 : ℝ) / 8) := by positivity
  have hf : (squareSide T : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 8) := Nat.floor_le hz
  have hp := pow_le_pow_left₀ (show 0 ≤ (squareSide T : ℝ) by positivity) hf 8
  rw [← Real.rpow_natCast ((T : ℝ) ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ T)] at hp
  norm_num at hp
  rw [← pow_add]
  exact_mod_cast hp

theorem b_ge_half_T_eighth (T : ℕ) (hT : 1 ≤ T) :
    (T : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (squareSide T : ℝ) := by
  have hp : 1 ≤ (T : ℝ) ^ ((1 : ℝ) / 8) :=
    Real.one_le_rpow (by exact_mod_cast hT) (by norm_num)
  have hf : 1 ≤ squareSide T := Nat.le_floor (by simpa using hp)
  have hc : (1 : ℝ) ≤ (squareSide T : ℝ) := by exact_mod_cast hf
  have hh := Nat.lt_floor_add_one ((T : ℝ) ^ ((1 : ℝ) / 8))
  change (T : ℝ) ^ ((1 : ℝ) / 8) < (squareSide T : ℝ) + 1 at hh
  linarith

def expectedVisited (b : ℕ) : ℝ := ((b : ℝ) * (1 - (1 - 1 / (b : ℝ)) ^ b)) ^ 2

theorem stop_probability_lower (b : ℕ) (hb : 1 ≤ b) :
    1 / 2 ≤ 1 - (1 - 1 / (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0 : ℝ) < b := by linarith
  let x : ℝ := 1 / (b : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  have hmul : (b : ℝ) * x = 1 := by dsimp [x]; field_simp
  have hBern := one_add_mul_le_pow (show -2 ≤ x by linarith) b
  rw [hmul] at hBern
  have hab : 0 ≤ 1 - x := by linarith
  have hprod : (1 - x) * (1 + x) ≤ 1 := by nlinarith
  have hpower := pow_le_pow_left₀ (mul_nonneg hab (by linarith : 0 ≤ 1 + x)) hprod b
  rw [mul_pow, one_pow] at hpower
  have hh := mul_le_mul_of_nonneg_left hBern (pow_nonneg hab b)
  change 1 / 2 ≤ 1 - (1 - x) ^ b
  linarith

theorem expected_visited_cells_ge (b : ℕ) (hb : 1 ≤ b) :
    ((b ^ 2 : ℕ) : ℝ) / 4 ≤ expectedVisited b := by
  have h := mul_le_mul_of_nonneg_left (stop_probability_lower b hb) (show (0 : ℝ) ≤ b by positivity)
  have hs := pow_le_pow_left₀ (show (0 : ℝ) ≤ b * (1/2) by positivity) h 2
  unfold expectedVisited
  push_cast
  nlinarith

theorem g_vertex_claimed_strict_boundary_false : ¬ (2 / 3 < g_vertex 65537) := by
  rw [g_vertex_boundary]
  exact lt_irrefl _


/-- The current stake is chosen from the already revealed fair-sign history. -/
def FairStake := List Bool → ℝ

def fairBranch (A : FairStake) (s : Bool) : FairStake := fun h => A (s :: h)

def fairMoment (k : ℕ) : ℕ → FairStake → ℝ → ℝ
  | 0, _, x => x ^ k
  | n + 1, A, x =>
    (fairMoment k n (fairBranch A true) (x + A [] / 2) +
      fairMoment k n (fairBranch A false) (x - A [] / 2)) / 2

def fairSquareBudget : ℕ → FairStake → ℝ
  | 0, _ => 0
  | n + 1, A => (A []) ^ 2 +
    (fairSquareBudget n (fairBranch A true) + fairSquareBudget n (fairBranch A false)) / 2

theorem fair_second_exact (n : ℕ) (A : FairStake) (x : ℝ) :
    fairMoment 2 n A x = x ^ 2 + fairSquareBudget n A / 4 := by
  induction n generalizing A x with
  | zero => simp [fairMoment, fairSquareBudget]
  | succ n ih => simp only [fairMoment, fairSquareBudget, ih]; ring

theorem fair_fourth_bound_aux (n : ℕ) (A : FairStake) (x : ℝ)
    (hA : ∀ h, 0 ≤ A h ∧ A h ≤ 1) :
    fairMoment 4 n A x ≤ x ^ 4 + 3 * (n : ℝ) * x ^ 2 / 2 +
      (3 * (n : ℝ) ^ 2 - 2 * n) / 16 := by
  induction n generalizing A x with
  | zero => simp [fairMoment]
  | succ n ih =>
    have h₁ := ih (fairBranch A true) (x + A [] / 2) (fun h => hA (true :: h))
    have h₂ := ih (fairBranch A false) (x - A [] / 2) (fun h => hA (false :: h))
    have hn : (0 : ℝ) ≤ n := by positivity
    have hsq : (A []) ^ 2 ≤ 1 := by nlinarith [(hA []).1, (hA []).2]
    have hfour : (A []) ^ 4 ≤ 1 := by nlinarith [mul_le_mul hsq hsq (sq_nonneg (A [])) (by norm_num : (0:ℝ) ≤ 1)]
    have hx : (A []) ^ 2 * x ^ 2 ≤ x ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hsq (sq_nonneg x)
    have hnx : (n : ℝ) * (A []) ^ 2 ≤ n := by
      simpa using mul_le_mul_of_nonneg_left hsq hn
    simp only [fairMoment, Nat.cast_succ]
    nlinarith only [h₁, h₂, hfour, hx, hnx]

theorem fair_fourth_from_zero (n : ℕ) (A : FairStake)
    (hA : ∀ h, 0 ≤ A h ∧ A h ≤ 1) :
    fairMoment 4 n A 0 ≤ (3 * (n : ℝ) ^ 2 - 2 * n) / 16 := by
  simpa using fair_fourth_bound_aux n A 0 hA


theorem finite_weighted_cauchy {Y : Type} [Fintype Y] (μ : Law Y) (f g : Y → ℝ) :
    (μ.ev (fun y => f y * g y)) ^ 2 ≤
      μ.ev (fun y => f y ^ 2) * μ.ev (fun y => g y ^ 2) := by
  have hf (y : Y) : (√(μ.prob y) * f y) ^ 2 = μ.prob y * f y ^ 2 := by
    rw [mul_pow, sq_sqrt (μ.nonneg y)]
  have hg (y : Y) : (√(μ.prob y) * g y) ^ 2 = μ.prob y * g y ^ 2 := by
    rw [mul_pow, sq_sqrt (μ.nonneg y)]
  have hfg (y : Y) : (√(μ.prob y) * f y) * (√(μ.prob y) * g y) =
      μ.prob y * (f y * g y) := by
    rw [show (√(μ.prob y) * f y) * (√(μ.prob y) * g y) =
      (√(μ.prob y)) ^ 2 * (f y * g y) by ring, sq_sqrt (μ.nonneg y)]
  simpa only [Law.ev, hf, hg, hfg] using sum_mul_sq_le_sq_mul_sq univ
    (fun y => √(μ.prob y) * f y) (fun y => √(μ.prob y) * g y)

theorem finite_moment_interpolation {Y : Type} [Fintype Y] (μ : Law Y) (X : Y → ℝ) :
    (μ.ev (fun y => |X y|)) ^ 2 * μ.ev (fun y => X y ^ 4) ≥
      (μ.ev (fun y => X y ^ 2)) ^ 3 := by
  let x := fun y => |X y|
  have hx (y : Y) : 0 ≤ x y := abs_nonneg _
  have hf (y : Y) : √(x y) * (x y * √(x y)) = X y ^ 2 := by
    rw [show √(x y) * (x y * √(x y)) = x y * (√(x y)) ^ 2 by ring,
      sq_sqrt (hx y), ← pow_two]
    exact sq_abs (X y)
  have hg (y : Y) : (x y * √(x y)) ^ 2 = x y ^ 3 := by
    rw [mul_pow, sq_sqrt (hx y)]; ring
  have he (y : Y) : x y * x y ^ 2 = x y ^ 3 := by ring
  have hs (y : Y) : x y ^ 2 = X y ^ 2 := by exact sq_abs (X y)
  have ht (y : Y) : (x y ^ 2) ^ 2 = X y ^ 4 := by rw [hs]; ring
  have h1 := finite_weighted_cauchy μ (fun y => √(x y)) (fun y => x y * √(x y))
  simp only [hf, hg, sq_sqrt (hx _)] at h1
  have h2 := finite_weighted_cauchy μ x (fun y => x y ^ 2)
  rw [show (fun y => x y * x y ^ 2) = (fun y => x y ^ 3) from funext he,
    show (fun y => (x y ^ 2) ^ 2) = (fun y => X y ^ 4) from funext ht,
    show (fun y => x y ^ 2) = (fun y => X y ^ 2) from funext hs] at h2
  let a := μ.ev x
  let b := μ.ev (fun y => X y ^ 2)
  let c := μ.ev (fun y => x y ^ 3)
  let d := μ.ev (fun y => X y ^ 4)
  change b ^ 2 ≤ a * c at h1
  change c ^ 2 ≤ b * d at h2
  change b ^ 3 ≤ a ^ 2 * d
  have ha : 0 ≤ a := sum_nonneg (fun y _ => mul_nonneg (μ.nonneg y) (hx y))
  have hb : 0 ≤ b := sum_nonneg (fun y _ => mul_nonneg (μ.nonneg y) (sq_nonneg _))
  have hd : 0 ≤ d := sum_nonneg (fun y _ => mul_nonneg (μ.nonneg y) (by positivity))
  rcases hb.eq_or_lt with hb0 | hbpos
  · simpa [← hb0] using mul_nonneg (sq_nonneg a) hd
  · have h3 := pow_le_pow_left₀ (sq_nonneg b) h1 2
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
    have hh : b ^ 3 * b ≤ a ^ 2 * d * b := by
      calc
        b ^ 3 * b = (b ^ 2) ^ 2 := by ring
        _ ≤ (a * c) ^ 2 := h3
        _ = a ^ 2 * c ^ 2 := by ring
        _ ≤ a ^ 2 * (b * d) := h4
        _ = a ^ 2 * d * b := by ring
    exact le_of_mul_le_mul_right hh hbpos

/-- The analytic domination step; the supplied event does not assert the missing sweep proof. -/
theorem binary_vs_ternary_separation_of_power_lower
    (upper : UpperBound sStar) (hcap : g_of_s_real sStar ≤ 605391 / 1000000)
    (lower : ∀ᶠ T : ℕ in atTop,
      (2 : ℝ) ^ (-(19 : ℤ)) * (T : ℝ) ^ ((5 : ℝ) / 8) ≤ F3 T) :
    (fun T => V T) =o[atTop] (fun T => F3 T) := by
  obtain ⟨C, hC, hU⟩ := upper_scale upper
  let g := g_of_s_real sStar
  have he : g < 5 / 8 := by dsimp [g]; linarith
  have hpos : ∀ᶠ T : ℕ in atTop, 0 < scale C g (2-g) 0 T := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact scale_pos hC _ _ _ hT
  have hsmall := rate_littleO hpos (log_scale_limit hC g (2-g) 0) he
  apply IsLittleO.of_bound
  intro c hc
  let c0 : ℝ := (2 : ℝ) ^ (-(19 : ℤ))
  have c0pos : 0 < c0 := by dsimp [c0]; positivity
  filter_upwards [hsmall.bound (mul_pos hc c0pos), hU, lower, V_eventually_positive,
    hpos, eventually_ge_atTop 1] with T hs hu hl hv hp hT
  have hpow : 0 ≤ (T : ℝ) ^ ((5 : ℝ) / 8) := by positivity
  have hF : 0 ≤ F3 T := (mul_nonneg c0pos.le hpow).trans hl
  rw [Real.norm_of_nonneg hv.le, Real.norm_of_nonneg hF]
  rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hpow] at hs
  calc
    V T ≤ scale C g (2-g) 0 T := hu
    _ ≤ (c * c0) * (T : ℝ) ^ ((5 : ℝ) / 8) := hs
    _ = c * (c0 * (T : ℝ) ^ ((5 : ℝ) / 8)) := by ring
    _ ≤ c * F3 T := mul_le_mul_of_nonneg_left hl hc.le


def cellMean (n : ℕ) (j : Fin n) : ℝ :=
  1 / 8 + (2 * (j.val : ℝ) + 1) / (8 * (n : ℝ))

theorem cellMean_bounds {n : ℕ} (j : Fin n) :
    1 / 8 < cellMean n j ∧ cellMean n j < 3 / 8 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  have hnum : 0 < 2 * (j.val : ℝ) + 1 := by positivity
  unfold cellMean
  constructor
  · exact lt_add_of_pos_right _ (div_pos hnum (by positivity))
  · have hh : (2 * (j.val : ℝ) + 1) / (8 * (n : ℝ)) < 1 / 4 :=
      (div_lt_iff₀ (by positivity)).2 (by linarith)
    linarith

theorem cell_neighborhood_disjoint {n : ℕ} {i j : Fin n} (hne : i ≠ j) (p : ℝ) :
    ¬ (|p - cellMean n i| < 1 / (16 * n) ∧ |p - cellMean n j| < 1 / (16 * n)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hgap {u v : Fin n} (h : u.val < v.val) :
      2 * (1 / (16 * (n : ℝ))) ≤ cellMean n v - cellMean n u := by
    have huv : (u.val : ℝ) + 1 ≤ v.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    have he : cellMean n v - cellMean n u =
        ((v.val : ℝ) - u.val) / (4 * (n : ℝ)) := by
      unfold cellMean
      ring
    rw [he, show (2 : ℝ) * (1 / (16 * (n : ℝ))) = (1/2 : ℝ) / (4 * (n : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rintro ⟨hi, hj⟩
  have hi' := abs_lt.mp hi
  have hj' := abs_lt.mp hj
  have huv : i.val ≠ j.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne huv with h | h <;> linarith [hgap h]

private def mixProbability (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) {α : Type}
    (left right : Lottery α) : Lottery α := Lottery.mix ⟨p, h0, h1⟩ left right

private def coinHalf {α : Type} (left right : Lottery α) : Lottery α :=
  mixProbability (1 / 2) (by norm_num) (by norm_num) left right

private def lotteryBind {α β : Type} (Q : Lottery α) (f : α → Lottery β) : Lottery β :=
  match Q with
  | .pure x => f x
  | .mix w a b => .mix w (lotteryBind a f) (lotteryBind b f)

private def lotteryTraverse {α β : Type} (f : α → Lottery β) : List α → Lottery (List β)
  | [] => .pure []
  | x :: xs => lotteryBind (f x) (fun v => (lotteryTraverse f xs).map (v :: ·))

def cellTrial {n : ℕ} (j : Fin n) : Lottery (Fin 3) :=
  let q := cellMean n j
  coinHalf (mixProbability (2 * q) (by have := (cellMean_bounds j).1; dsimp [q]; linarith)
    (by have := (cellMean_bounds j).2; dsimp [q]; linarith) (.pure 1) (.pure 0)) (.pure 2)

def noiseTrial : Lottery (Fin 3) :=
  coinHalf (coinHalf (.pure 1) (.pure 0)) (.pure 2)

def rowCells (b : ℕ) (r : Fin b) : List (Fin (b*b)) :=
  (List.finRange b).reverse.map fun j => ⟨r.val * b + j.val, by
    calc
      r.val * b + j.val < r.val * b + b := Nat.add_lt_add_left j.isLt _
      _ = (r.val + 1) * b := by rw [Nat.add_mul, one_mul]
      _ ≤ b * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt r.isLt)⟩

private def stoppingPrefix {α : Type} (p : Price) : List α → Lottery (List α)
  | [] => .pure []
  | x :: xs => .mix p ((stoppingPrefix p xs).map (x :: ·)) (.pure [x])

def squareSchedule (b : ℕ) (hb : 1 ≤ b) : Lottery (List (Fin (b*b))) :=
  let p : Price := ⟨1 / (b : ℝ), by
    have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩⟩
  lotteryBind (stoppingPrefix p (List.finRange b)) fun rows =>
    (lotteryTraverse (fun r => stoppingPrefix p (rowCells b r)) rows).map List.flatten

inductive SweepPadding where
  | driftPlus | driftMinus | noise

def sweepPadding : Lottery SweepPadding :=
  coinHalf (coinHalf (.pure .driftPlus) (.pure .driftMinus)) (.pure .noise)

def squareSweepLottery (T : ℕ) (hT : 1 ≤ T) : Lottery (TernarySeq T) :=
  let b := squareSide T
  have hb : 1 ≤ b := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hT : (1:ℝ) ≤ T) (by norm_num : (0:ℝ) ≤ 1 / 8))
  lotteryBind (squareSchedule b hb) fun cells =>
    lotteryBind sweepPadding fun pad =>
      let active := cells.flatMap (List.replicate (b ^ 6))
      let rounds := List.finRange T
      ((lotteryTraverse (fun t : Fin T =>
        match active[t.val]? with
        | some j => cellTrial j
        | none => match pad with
          | .driftPlus => .pure 0
          | .driftMinus => .pure 1
          | .noise => noiseTrial) rounds).map fun ys => fun t => ys[t.val]?.getD 2)

def lawOfLottery {Y : Type} [Fintype Y] (Q : Lottery Y) : Law Y := by
  classical
  refine ⟨fun y => Q.avg (fun x => if y = x then 1 else 0), ?_, ?_⟩
  · intro y
    apply le_avg
    intro x
    split <;> norm_num
  · rw [← avg_finset]
    simp [avg_const]

def squareSweepLaw (T : ℕ) (hT : 1 ≤ T) : Law (TernarySeq T) :=
  lawOfLottery (squareSweepLottery T hT)


private theorem avg_bind {α β : Type} (Q : Lottery α) (f : α → Lottery β) (g : β → ℝ) :
    (lotteryBind Q f).avg g = Q.avg (fun x => (f x).avg g) := by
  induction Q with
  | pure => rfl
  | mix w a b ha hb => simp only [lotteryBind, Lottery.avg, ha, hb]

private theorem avg_add {α : Type} (Q : Lottery α) (f g : α → ℝ) :
    Q.avg (fun x => f x + g x) = Q.avg f + Q.avg g := by
  induction Q with
  | pure => rfl
  | mix w a b ha hb =>
    simp only [Lottery.avg, ha, hb]
    ring

private theorem avg_stop_count_mul {α : Type} (p : Price) (xs : List α) :
    p.val * (stoppingPrefix p xs).avg (fun ys => (ys.length : ℝ)) =
      1 - (1 - p.val) ^ xs.length := by
  induction xs with
  | nil => simp [stoppingPrefix, Lottery.avg]
  | cons x xs ih =>
    simp only [stoppingPrefix, Lottery.avg, avg_map, List.length_cons, Nat.cast_succ, Nat.cast_one]
    rw [avg_add, avg_const, pow_succ]
    simp only [List.length_nil, Nat.cast_zero, zero_add]
    linear_combination (1 - p.val) * ih

private theorem avg_traverse_flatten {α β : Type} (f : α → Lottery (List β))
    (xs : List α) :
    (lotteryTraverse f xs).avg (fun ys => ((ys.flatten.length : ℕ) : ℝ)) =
      (xs.map (fun x => (f x).avg (fun ys => (ys.length : ℝ)))).sum := by
  induction xs with
  | nil => simp [lotteryTraverse, Lottery.avg]
  | cons x xs ih =>
    simp only [lotteryTraverse, avg_bind, avg_map, List.flatten_cons, List.length_append,
      Nat.cast_add, avg_add, avg_const, ih, List.map_cons, List.sum_cons]

theorem square_schedule_expected_visited (b : ℕ) (hb : 1 ≤ b) :
    (squareSchedule b hb).avg (fun ys => (ys.length : ℝ)) = expectedVisited b := by
  let p : Price := ⟨1 / (b : ℝ), by
    have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩⟩
  let m : ℝ := (b : ℝ) * (1 - (1 - 1 / (b : ℝ)) ^ b)
  have hbp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hstop {α : Type} (xs : List α) (hs : xs.length = b) :
      (stoppingPrefix p xs).avg (fun ys => (ys.length : ℝ)) = m := by
    have hh := avg_stop_count_mul p xs
    rw [hs] at hh
    change 1 / (b : ℝ) * (stoppingPrefix p xs).avg (fun ys => (ys.length : ℝ)) =
      1 - (1 - 1 / (b : ℝ)) ^ b at hh
    calc
      _ = (b : ℝ) * (1 / (b : ℝ) * (stoppingPrefix p xs).avg (fun ys => (ys.length : ℝ))) := by
        field_simp [hbp.ne']
      _ = m := by rw [hh]
  have hx (r : Fin b) : (stoppingPrefix p (rowCells b r)).avg
      (fun ys => (ys.length : ℝ)) = m := hstop _ (by simp [rowCells])
  change (lotteryBind (stoppingPrefix p (List.finRange b)) fun rows =>
    (lotteryTraverse (fun r => stoppingPrefix p (rowCells b r)) rows).map List.flatten).avg
      (fun ys => (ys.length : ℝ)) = m ^ 2
  rw [avg_bind]
  simp only [avg_map, avg_traverse_flatten, hx, List.map_const, List.sum_replicate, nsmul_eq_mul]
  have hm (ys : List (Fin b)) : (ys.map (fun _ => m)).sum = m * (ys.length : ℝ) := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_succ]; ring
  simp only [hm]
  rw [avg_mul, hstop _ (by simp)]
  ring

theorem square_schedule_expected_visited_lower (b : ℕ) (hb : 1 ≤ b) :
    ((b ^ 2 : ℕ) : ℝ) / 4 ≤ (squareSchedule b hb).avg (fun ys => (ys.length : ℝ)) := by
  rw [square_schedule_expected_visited b hb]
  exact expected_visited_cells_ge b hb


def fairLinearBudget : ℕ → FairStake → ℝ
  | 0, _ => 0
  | n + 1, A => A [] +
    (fairLinearBudget n (fairBranch A true) + fairLinearBudget n (fairBranch A false)) / 2

theorem fair_budget_cauchy (n : ℕ) (A : FairStake) :
    (fairLinearBudget n A) ^ 2 ≤ (n : ℝ) * fairSquareBudget n A := by
  induction n generalizing A with
  | zero => simp [fairLinearBudget, fairSquareBudget]
  | succ n ih =>
    let a := A []
    let u := (fairLinearBudget n (fairBranch A true) +
      fairLinearBudget n (fairBranch A false)) / 2
    let q := (fairSquareBudget n (fairBranch A true) +
      fairSquareBudget n (fairBranch A false)) / 2
    have hu : u ^ 2 ≤ (n : ℝ) * q := by
      dsimp [u, q]
      nlinarith only [sq_nonneg (fairLinearBudget n (fairBranch A true) -
        fairLinearBudget n (fairBranch A false)), ih (fairBranch A true), ih (fairBranch A false)]
    simp only [fairLinearBudget, fairSquareBudget, Nat.cast_succ]
    change (a + u) ^ 2 ≤ ((n : ℝ) + 1) * (a ^ 2 + q)
    by_cases hn : n = 0
    · subst n; simp [u, q, fairLinearBudget, fairSquareBudget]
    · have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [sq_nonneg ((n : ℝ) * a - u),
        mul_le_mul_of_nonneg_left hu (show 0 ≤ (n : ℝ) + 1 by positivity)]

theorem fair_second_lower (n : ℕ) (A : FairStake) (hn : 0 < n) :
    (fairLinearBudget n A) ^ 2 / (4 * (n : ℝ)) ≤ fairMoment 2 n A 0 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [fair_second_exact]
  norm_num
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [fair_budget_cauchy n A]

theorem separated_ledger_telescope (n : ℕ) (B d : ℕ → ℝ)
    (hd : ∀ k, d k = 1 ∨ d k = -1) :
    (∑ k ∈ range n, (max (d k * B (k + 1)) 0 - max (d k * B k) 0)) =
      (|B n| - |B 0|) / 2 + (∑ k ∈ range n, d k * (B (k + 1) - B k)) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, ih]
    linarith [first_coordinate_identity (B n) (B (n + 1)) (d n) (hd n)]


theorem square_five_eighths_constant (T : ℕ) (hT : 1 ≤ T) :
    (2 : ℝ) ^ (-(19 : ℤ)) * (T : ℝ) ^ ((5 : ℝ) / 8) ≤
      (squareSide T : ℝ) ^ 5 / 16384 := by
  have hn : (0 : ℝ) ≤ T := by positivity
  have hr : ((T : ℝ) ^ ((1 : ℝ) / 8)) ^ (5 : ℕ) = (T : ℝ) ^ ((5 : ℝ) / 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
    congr 1
    norm_num
  have hp := pow_le_pow_left₀ (show 0 ≤ (T : ℝ) ^ ((1 : ℝ) / 8) / 2 by positivity)
    (b_ge_half_T_eighth T hT) 5
  rw [div_pow, hr] at hp
  norm_num at hp ⊢
  linarith

theorem cellTrial_weights {n : ℕ} (j : Fin n) :
    (cellTrial j).avg (fun y => if y = 0 then 1 else 0) = cellMean n j ∧
    (cellTrial j).avg (fun y => if y = 1 then 1 else 0) = 1 / 2 - cellMean n j ∧
    (cellTrial j).avg (fun y => if y = 2 then 1 else 0) = 1 / 2 := by
  unfold cellTrial coinHalf mixProbability
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [Lottery.avg, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide] <;> ring

/-- Endpoint expectation bound, to be applied only after identifying the
continuation laws and their means for a specific predictable process. -/
theorem endpoint_increment_jensen (a b : ℝ) (Q R : Lottery ℝ)
    (ha : Q.avg id = a) (hb : R.avg id = b) :
    |b - a| ≤ Q.avg abs + R.avg abs := by
  have hq := avg_abs Q id
  have hr := avg_abs R id
  rw [ha] at hq
  rw [hb] at hr
  simpa [add_comm, id] using (abs_sub b a).trans (add_le_add hr hq)


theorem g_vertex_strict_crossover (K : ℕ) (hK : 3 ≤ K) :
    2 / 3 < g_vertex K ↔ 65538 ≤ K := by
  refine ⟨?_, g_vertex_gt_two_thirds_large K⟩
  intro h
  by_contra hn
  have hk : K ≤ 65537 := by omega
  rcases eq_or_lt_of_le hk with hEq | hlt
  · subst K
    exact g_vertex_claimed_strict_boundary_false h
  · exact (not_lt_of_ge (g_vertex_lt_two_thirds_small K hK (by omega))) h

theorem triangle_selector {α : Type} (Q : Lottery α) (x : α → ℝ) :
    max (Q.avg x) 0 ≤ Q.avg (fun y => max (x y) 0) :=
  max_le (avg_mono Q (fun _ => le_max_left _ _))
    (le_avg Q (fun _ => le_max_right _ _))

/-- Nonnegative signed conditional drift suffices for nonnegative conditional
positive-part drift; the conditional law itself must still be constructed. -/
theorem positive_part_protection {α : Type} (Q : Lottery α) (x : α → ℝ)
    (a : ℝ) (h : a ≤ Q.avg x) :
    max a 0 ≤ Q.avg (fun y => max (x y) 0) :=
  (max_le_max h le_rfl).trans (triangle_selector Q x)

theorem independent_guard_selection {α : Type} (Q : Lottery α) (p : Price) (U : α → ℝ) :
    (lotteryBind Q (fun x => .mix p (.pure (0 : ℝ)) (coinHalf (.pure 0) (.pure (U x))))).avg id =
      p.val / 2 * Q.avg U := by
  rw [avg_bind, ← avg_mul]
  congr 1
  funext x
  simp [coinHalf, mixProbability, Lottery.avg]
  ring

def ternaryLastAlt (T : ℕ) : TernarySeq (T+1) :=
  fun i => if i = Fin.last T then 1 else 0

theorem ternary_last_same_history {T : ℕ} (t : Fin (T+1)) :
    ternaryEntry (ternaryLastAlt T) t =
      ternaryEntry (fun _ : Fin (T+1) => 0) t := by
  unfold ternaryEntry
  congr 1
  funext j
  have hn : (⟨j.val, j.isLt.trans t.isLt⟩ : Fin (T+1)) ≠ Fin.last T := by
    intro h
    have : j.val = T := congrArg Fin.val h
    omega
  simp [ternaryLastAlt, hn]

theorem ternary_last_round_cost {T : ℕ} (z : TernaryFractional (T+1)) :
    2 ≤ ternaryCalibrationError z (ternaryLastAlt T) +
      ternaryCalibrationError z (fun _ => 0) := by
  classical
  unfold ternaryCalibrationError
  rw [← sum_add_distrib, ← mul_one (2 : ℝ), ← z.total (ternaryEntry (fun _ => 0) (Fin.last T)), mul_sum]
  apply sum_le_sum
  intro p _
  rw [← sum_add_distrib]
  let w := z.mass (ternaryEntry (fun _ => 0) (Fin.last T)) p
  have hw : 0 ≤ w := z.nonneg _ _
  have hx (k : Fin 3) :
      ternaryBucket z (ternaryLastAlt T) p k - ternaryBucket z (fun _ => 0) p k =
        w * ((if (1 : Fin 3) = k then 1 else 0) - (if (0 : Fin 3) = k then 1 else 0)) := by
    unfold ternaryBucket
    simp only [ternary_last_same_history]
    rw [← sum_sub_distrib, Fin.sum_univ_castSucc]
    have hzero (i : Fin T) : (Fin.castSucc i : Fin (T+1)) ≠ Fin.last T := by
      intro e
      have : i.val = T := congrArg Fin.val e
      omega
    simp [ternaryLastAlt, hzero, w]
    ring
  calc
    _ = ∑ k : Fin 3,
        |ternaryBucket z (ternaryLastAlt T) p k - ternaryBucket z (fun _ => 0) p k| := by
      simp only [hx, Fin.sum_univ_three]
      norm_num [show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
        show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide,
        abs_of_nonneg hw]
      ring
    _ ≤ _ := sum_le_sum (fun k _ => abs_sub _ _)

/-- An unconditional unit lower bound using the last outcome, not a growth bound. -/
theorem ternary_one_lower {T : ℕ} (hT : 1 ≤ T) : 1 ≤ F3 T := by
  cases T with
  | zero => omega
  | succ T =>
    unfold F3
    apply le_ciInf
    intro z
    have h0 := le_ciSup (Finite.bddAbove_range (ternaryCalibrationError z)) (fun _ => 0)
    have h1 := le_ciSup (Finite.bddAbove_range (ternaryCalibrationError z)) (ternaryLastAlt T)
    linarith [ternary_last_round_cost z]

/-- The final visited item retains its coin, even when it is at a forced boundary. -/
private def stopTrace {α : Type} (p : Price) : List α → Lottery (List (α × Bool))
  | [] => .pure []
  | x :: xs => .mix p ((stopTrace p xs).map ((x, false) :: ·)) (.pure [(x, true)])

private theorem stopTrace_projection {α : Type} (p : Price) (xs : List α) (f : List α → ℝ) :
    (stopTrace p xs).avg (fun l => f (l.map Prod.fst)) = (stoppingPrefix p xs).avg f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [stopTrace, stoppingPrefix, Lottery.avg, avg_map, List.map_cons, Prod.fst, List.map_nil]
    rw [ih (fun l => f (x :: l))]

private theorem traverse_projection {α β γ : Type} (f : α → Lottery β) (g : α → Lottery γ)
    (proj : β → γ) (h : ∀ a k, (f a).avg (fun x => k (proj x)) = (g a).avg k)
    (xs : List α) (k : List γ → ℝ) :
    (lotteryTraverse f xs).avg (fun l => k (l.map proj)) = (lotteryTraverse g xs).avg k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [lotteryTraverse, avg_bind, avg_map, List.map_cons]
    calc
      _ = (f x).avg (fun y => (lotteryTraverse g xs).avg (fun l => k (proj y :: l))) := by
        congr 1
        funext y
        exact ih (fun l => k (proj y :: l))
      _ = _ := h x (fun y => (lotteryTraverse g xs).avg (fun l => k (y :: l)))

private theorem traverse_head_projection {α β γ : Type} (f : β → Lottery γ)
    (proj : α → β) (xs : List α) :
    lotteryTraverse (fun x => f (proj x)) xs = lotteryTraverse f (xs.map proj) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, lotteryTraverse, ih]

structure VisitedRow (b : ℕ) where
  row : Fin b
  outerStop : Bool
  cells : List (Fin (b*b) × Bool)

def scheduleProjection {b : ℕ} (rs : List (VisitedRow b)) : List (Fin (b*b)) :=
  (rs.map (fun r => r.cells.map Prod.fst)).flatten

private def visitProbability (b : ℕ) (hb : 1 ≤ b) : Price :=
  ⟨1 / (b : ℝ), by
    have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩⟩

def squareLatentSchedule (b : ℕ) (hb : 1 ≤ b) : Lottery (List (VisitedRow b)) :=
  let p := visitProbability b hb
  lotteryBind (stopTrace p (List.finRange b)) fun rows =>
    lotteryTraverse (fun r =>
      (stopTrace p (rowCells b r.1)).map (fun cells => ⟨r.1, r.2, cells⟩)) rows

theorem square_latent_schedule_projection (b : ℕ) (hb : 1 ≤ b) (f : List (Fin (b*b)) → ℝ) :
    (squareLatentSchedule b hb).avg (fun rows => f (scheduleProjection rows)) =
      (squareSchedule b hb).avg f := by
  let p := visitProbability b hb
  change (lotteryBind (stopTrace p (List.finRange b)) fun rows =>
    lotteryTraverse (fun r => (stopTrace p (rowCells b r.1)).map
      (fun cells => (⟨r.1, r.2, cells⟩ : VisitedRow b))) rows).avg _ =
    (lotteryBind (stoppingPrefix p (List.finRange b)) fun rows =>
      (lotteryTraverse (fun r => stoppingPrefix p (rowCells b r)) rows).map List.flatten).avg _
  rw [avg_bind, avg_bind]
  simp only [avg_map, scheduleProjection]
  have h (r : Fin b × Bool) (k : List (Fin (b*b)) → ℝ) :
      ((stopTrace p (rowCells b r.1)).map (fun cells => (⟨r.1,r.2,cells⟩ : VisitedRow b))).avg
        (fun x => k (x.cells.map Prod.fst)) =
      (stoppingPrefix p (rowCells b r.1)).avg k := by
    rw [avg_map]
    exact stopTrace_projection p _ _
  let G := fun r : Fin b => stoppingPrefix p (rowCells b r)
  let F := fun r : Fin b × Bool => (stopTrace p (rowCells b r.1)).map
    (fun cells => (⟨r.1,r.2,cells⟩ : VisitedRow b))
  let proj := fun r : VisitedRow b => r.cells.map Prod.fst
  calc
    _ = (stopTrace p (List.finRange b)).avg (fun rows =>
        (lotteryTraverse G (rows.map Prod.fst)).avg (fun l => f l.flatten)) := by
      congr 1
      funext rows
      exact (traverse_projection F (fun r => G r.1) proj h rows (fun l => f l.flatten)).trans
        (congrArg (fun z => Lottery.avg z (fun l => f l.flatten))
          (traverse_head_projection G Prod.fst rows))
    _ = _ := stopTrace_projection p (List.finRange b)
      (fun rows => (lotteryTraverse G rows).avg (fun l => f l.flatten))

def sweepTrials (T b : ℕ) (cells : List (Fin (b*b))) (pad : SweepPadding) :
    Lottery (TernarySeq T) :=
  let active := cells.flatMap (List.replicate (b ^ 6))
  ((lotteryTraverse (fun t : Fin T =>
    match active[t.val]? with
    | some j => cellTrial j
    | none => match pad with
      | .driftPlus => .pure 0
      | .driftMinus => .pure 1
      | .noise => noiseTrial) (List.finRange T)).map fun ys => fun t => ys[t.val]?.getD 2)

def squareSweepJoint (T : ℕ) (hT : 1 ≤ T) :
    Lottery (List (VisitedRow (squareSide T)) × SweepPadding × TernarySeq T) :=
  let b := squareSide T
  have hb : 1 ≤ b := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hT : (1:ℝ) ≤ T) (by norm_num : (0:ℝ) ≤ 1 / 8))
  lotteryBind (squareLatentSchedule b hb) fun rows =>
    lotteryBind sweepPadding fun pad =>
      (sweepTrials T b (scheduleProjection rows) pad).map fun y => (rows, pad, y)

theorem square_joint_projection (T : ℕ) (hT : 1 ≤ T) (f : TernarySeq T → ℝ) :
    (squareSweepJoint T hT).avg (fun q => f q.2.2) = (squareSweepLottery T hT).avg f := by
  unfold squareSweepJoint squareSweepLottery
  simp only [avg_bind, avg_map]
  have hb : 1 ≤ squareSide T := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hT : (1:ℝ) ≤ T) (by norm_num : (0:ℝ) ≤ 1 / 8))
  simpa only [sweepTrials, avg_map] using square_latent_schedule_projection (squareSide T) hb
    (fun c => sweepPadding.avg (fun p => (sweepTrials T (squareSide T) c p).avg f))

/-- The summand may depend on every previous visited item and the current
item, but not on the current coin or subsequent items. -/
private def traceScore {α : Type} (U : List α → α → ℝ) (use : Bool → ℝ) :
    List (α × Bool) → ℝ
  | [] => 0
  | (x,m) :: xs => use m * U [] x + traceScore (fun h y => U (x :: h) y) use xs

private theorem stopTrace_predictable_selection {α : Type} (p : Price) (xs : List α)
    (U : List α → α → ℝ) :
    (stopTrace p xs).avg (traceScore U (fun m => if m then 1 else 0)) =
      p.val * (stopTrace p xs).avg (traceScore U (fun _ => 1)) := by
  induction xs generalizing U with
  | nil => simp [stopTrace, traceScore, Lottery.avg]
  | cons x xs ih =>
    simp only [stopTrace, Lottery.avg, avg_map, traceScore, if_true, if_false,
      Bool.false_eq_true, zero_mul, one_mul, add_zero, zero_add]
    rw [ih, avg_add, avg_const]
    ring

theorem padding_weights :
    sweepPadding.avg (fun p => match p with | .driftPlus => 1 | _ => 0) = 1/4 ∧
    sweepPadding.avg (fun p => match p with | .driftMinus => 1 | _ => 0) = 1/4 ∧
    sweepPadding.avg (fun p => match p with | .noise => 1 | _ => 0) = 1/2 := by
  norm_num [sweepPadding, coinHalf, mixProbability, Lottery.avg]

theorem noiseTrial_weights :
    noiseTrial.avg (fun y => if y = 0 then 1 else 0) = 1/4 ∧
    noiseTrial.avg (fun y => if y = 1 then 1 else 0) = 1/4 ∧
    noiseTrial.avg (fun y => if y = 2 then 1 else 0) = 1/2 := by
  norm_num [noiseTrial, coinHalf, mixProbability, Lottery.avg,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide]

theorem lawOfLottery_ev {Y : Type} [Fintype Y] (Q : Lottery Y) (f : Y → ℝ) :
    (lawOfLottery Q).ev f = Q.avg f := by
  classical
  change (∑ y, Q.avg (fun x => if y = x then 1 else 0) * f y) = _
  calc
    _ = ∑ y, Q.avg (fun x => f y * (if y = x then 1 else 0)) := by
      apply sum_congr rfl
      intro y _
      rw [avg_mul, mul_comm]
    _ = Q.avg (fun x => ∑ y, f y * (if y = x then 1 else 0)) := by rw [avg_finset]
    _ = _ := by
      congr 1
      funext x
      simp [mul_ite, Fintype.sum_ite_eq']

theorem square_joint_law_projection (T : ℕ) (hT : 1 ≤ T) (f : TernarySeq T → ℝ) :
    (squareSweepJoint T hT).avg (fun q => f q.2.2) = (squareSweepLaw T hT).ev f := by
  rw [square_joint_projection, squareSweepLaw, lawOfLottery_ev]

private theorem traverse_take_average {α β : Type} (F : α → Lottery β)
    (n : ℕ) (xs : List α) (g : List β → ℝ) :
    (lotteryTraverse F xs).avg (fun ys => g (ys.take n)) =
    (lotteryTraverse F (xs.take n)).avg g := by
  induction n generalizing xs g with
  | zero => simp [lotteryTraverse, Lottery.avg, avg_const]
  | succ n ih =>
    cases xs with
    | nil => simp [lotteryTraverse, Lottery.avg]
    | cons x xs =>
      simp only [List.take_succ_cons, lotteryTraverse, avg_bind, avg_map]
      congr 1
      funext y
      exact ih xs (fun l => g (y :: l))

private theorem traverse_average_congr {α β : Type} (F G : α → Lottery β) (xs : List α)
    (h : ∀ x ∈ xs, F x = G x) (g : List β → ℝ) :
    (lotteryTraverse F xs).avg g = (lotteryTraverse G xs).avg g := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [lotteryTraverse, avg_bind, avg_map]
    rw [h x (by simp)]
    congr 1
    funext y
    exact ih (fun z hz => h z (List.mem_cons.mpr (.inr hz))) (fun l => g (y :: l))

def roundTrial {T b : ℕ} (cells : List (Fin (b*b))) (pad : SweepPadding) (t : Fin T) :
    Lottery (Fin 3) :=
  match (cells.flatMap (List.replicate (b ^ 6)))[t.val]? with
  | some j => cellTrial j
  | none => match pad with
    | .driftPlus => .pure 0
    | .driftMinus => .pure 1
    | .noise => noiseTrial

theorem active_prefix_padding_independent (T b : ℕ) (cells : List (Fin (b*b)))
    (p q : SweepPadding) (n : ℕ)
    (h : ∀ t ∈ (List.finRange T).take n,
      t.val < (cells.flatMap (List.replicate (b ^ 6))).length)
    (g : List (Fin 3) → ℝ) :
    (lotteryTraverse (roundTrial cells p) (List.finRange T)).avg (fun ys => g (ys.take n)) =
    (lotteryTraverse (roundTrial cells q) (List.finRange T)).avg (fun ys => g (ys.take n)) := by
  rw [traverse_take_average, traverse_take_average]
  apply traverse_average_congr
  intro t ht
  have hlen := h t ht
  unfold roundTrial
  rw [List.getElem?_eq_getElem hlen]

def predictableSum {β : Type} (A : List β → ℝ) (X : β → ℝ) : List β → ℝ
  | [] => 0
  | y :: ys => A [] * X y + predictableSum (fun h => A (y :: h)) X ys

private theorem traverse_centered_predictable {α β : Type}
    (F : α → Lottery β) (X : β → ℝ) (xs : List α) (A : List β → ℝ)
    (h : ∀ x ∈ xs, (F x).avg X = 0) :
    (lotteryTraverse F xs).avg (predictableSum A X) = 0 := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih =>
    simp only [lotteryTraverse, avg_bind, avg_map, predictableSum]
    have hc : ∀ z ∈ xs, (F z).avg X = 0 := fun z hz => h z (List.mem_cons.mpr (.inr hz))
    simp only [avg_add, avg_const, ih _ hc, add_zero]
    rw [avg_mul, h x (by simp), mul_zero]

def transverseSign (y : Fin 3) : ℝ := (if y = 2 then 1 else 0) - 1/2

private theorem cell_transverse_centered {n : ℕ} (j : Fin n) :
    (cellTrial j).avg transverseSign = 0 := by
  have h := (cellTrial_weights j).2.2
  unfold transverseSign
  rw [show (fun y : Fin 3 => (if y = 2 then (1:ℝ) else 0) - 1/2) =
      (fun y : Fin 3 => (if y = 2 then (1:ℝ) else 0) + (-1/2)) by funext y; ring,
      avg_add, avg_const, h]
  norm_num

private theorem noise_transverse_centered : noiseTrial.avg transverseSign = 0 := by
  norm_num [noiseTrial, coinHalf, mixProbability, transverseSign, Lottery.avg,
    show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide]

theorem conditional_noise_centered (T b : ℕ) (cells : List (Fin (b*b))) (t : Fin T) :
    (roundTrial cells .noise t).avg transverseSign = 0 := by
  unfold roundTrial
  split
  · exact cell_transverse_centered _
  · exact noise_transverse_centered

/-- At a fixed schedule, every future suffix sampled in noise mode has
zero expected accumulated transverse increment for any prefix-dependent stake. -/
theorem conditional_noise_suffix_centered (T b : ℕ) (cells : List (Fin (b*b)))
    (rounds : List (Fin T)) (hist : List (Fin 3)) (A : List (Fin 3) → ℝ) :
    (lotteryTraverse (roundTrial cells .noise) rounds).avg
      (predictableSum (fun tail => A (hist ++ tail)) transverseSign) = 0 := by
  apply traverse_centered_predictable
  intro t _
  exact conditional_noise_centered T b cells t

private def allLeaves {α : Type} (P : α → Prop) : Lottery α → Prop
  | .pure x => P x
  | .mix _ a b => allLeaves P a ∧ allLeaves P b

private theorem allLeaves_map {α β : Type} (P : β → Prop) (f : α → β) (Q : Lottery α) :
    allLeaves P (Q.map f) ↔ allLeaves (fun x => P (f x)) Q := by
  induction Q with
  | pure => rfl
  | mix w a b ha hb => simp [Lottery.map, allLeaves, ha, hb]

private theorem allLeaves_mono {α : Type} {P R : α → Prop} (h : ∀ x, P x → R x)
    (Q : Lottery α) : allLeaves P Q → allLeaves R Q := by
  induction Q with
  | pure x => exact h x
  | mix w a b ha hb => exact fun hn => ⟨ha hn.1, hb hn.2⟩

inductive TraceSpec {α : Type} : List α → List (α × Bool) → Prop
  | nil : TraceSpec [] []
  | keep {x xs ys} : TraceSpec xs ys → TraceSpec (x :: xs) ((x,false) :: ys)
  | stop (x : α) (xs : List α) : TraceSpec (x :: xs) [(x,true)]

private theorem stopTrace_spec {α : Type} (p : Price) (xs : List α) :
    allLeaves (TraceSpec xs) (stopTrace p xs) := by
  induction xs with
  | nil => exact TraceSpec.nil
  | cons x xs ih =>
    refine ⟨?_, TraceSpec.stop x xs⟩
    rw [allLeaves_map]
    exact allLeaves_mono (fun _ hy => TraceSpec.keep hy) _ ih

theorem TraceSpec.stopped_only_last {α : Type} {xs : List α} {tr : List (α × Bool)}
    (hh : TraceSpec xs tr) (l r : List (α × Bool)) (x : α)
    (hs : tr = l ++ (x,true) :: r) : r = [] := by
  induction hh generalizing l with
  | nil => simp at hs
  | keep h ih =>
    cases l with
    | nil => simp at hs
    | cons u l => exact ih l (by simpa only [List.cons_append, List.cons.injEq] using (List.cons.inj hs).2)
  | stop z zs =>
    cases l with
    | nil => exact ((List.cons.inj hs).2).symm
    | cons u l => have e := (List.cons.inj hs).2; simp at e

theorem cross_row_order (b : ℕ) {r s i j : ℕ} (hrow : r < s) (hi : i < b) :
    r*b+i < s*b+j := by
  calc
    _ < r*b+b := Nat.add_lt_add_left hi _
    _ = (r+1)*b := by rw [Nat.add_mul, one_mul]
    _ ≤ s*b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hrow)
    _ ≤ _ := Nat.le_add_right _ _

theorem within_row_order (b r : ℕ) {i j : ℕ} (h : i < j) :
    r*b+i < r*b+j := Nat.add_lt_add_left h _

private theorem traverse_append_average {α β : Type} (F : α → Lottery β)
    (xs zs : List α) (g : List β → ℝ) :
    (lotteryTraverse F (xs ++ zs)).avg g =
      (lotteryTraverse F xs).avg (fun ys =>
        (lotteryTraverse F zs).avg (fun ws => g (ys ++ ws))) := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, lotteryTraverse, avg_bind, avg_map]
    congr 1
    funext x
    exact ih (fun l => g (x :: l))

private theorem predictableSum_append {β : Type} (A : List β → ℝ) (X : β → ℝ)
    (xs ys : List β) :
    predictableSum A X (xs ++ ys) =
      predictableSum A X xs + predictableSum (fun hist => A (xs ++ hist)) X ys := by
  induction xs generalizing A with
  | nil => simp [predictableSum]
  | cons x xs ih =>
    simp only [List.cons_append, predictableSum, ih, add_assoc]

theorem fixed_noise_prefix_mean (T b : ℕ) (cells : List (Fin (b*b))) (trail : List (Fin T))
    (hist : List (Fin 3)) (A : List (Fin 3) → ℝ) :
    (lotteryTraverse (roundTrial cells .noise) trail).avg
      (fun ys => predictableSum A transverseSign (hist ++ ys)) =
      predictableSum A transverseSign hist := by
  simp only [predictableSum_append, avg_add, avg_const, conditional_noise_suffix_centered, add_zero]

theorem fixed_noise_endpoint_Jensen (T b : ℕ) (cells : List (Fin (b*b)))
    (lead trail : List (Fin T)) (A : List (Fin 3) → ℝ) :
    (lotteryTraverse (roundTrial cells .noise) lead).avg
      (fun ys => |predictableSum A transverseSign ys|) ≤
    (lotteryTraverse (roundTrial cells .noise) (lead ++ trail)).avg
      (fun ys => |predictableSum A transverseSign ys|) := by
  rw [traverse_append_average]
  apply avg_mono
  intro ys
  have h := avg_abs (lotteryTraverse (roundTrial cells .noise) trail)
    (fun ws => predictableSum A transverseSign (ys ++ ws))
  rw [fixed_noise_prefix_mean T b cells trail ys A] at h
  exact h

/-- The I.b first inequality for one arbitrary block at a fixed schedule.
The input process uses the actual noise-mode ternary round kernels. -/
theorem fixed_noise_block_jump (T b : ℕ) (cells : List (Fin (b*b)))
    (lead block trail : List (Fin T)) (A : List (Fin 3) → ℝ) :
    (lotteryTraverse (roundTrial cells .noise) ((lead ++ block) ++ trail)).avg
      (fun ys => |predictableSum A transverseSign (ys.take (lead.length + block.length)) -
        predictableSum A transverseSign (ys.take lead.length)|) ≤
    2 * (lotteryTraverse (roundTrial cells .noise) ((lead ++ block) ++ trail)).avg
      (fun ys => |predictableSum A transverseSign ys|) := by
  let F : Fin T → Lottery (Fin 3) := roundTrial cells .noise
  let E := lotteryTraverse F ((lead ++ block) ++ trail)
  let W : List (Fin 3) → ℝ := fun ys => |predictableSum A transverseSign ys|
  have h1 : E.avg (fun ys => W (ys.take (lead.length + block.length))) ≤ E.avg W := by
    dsimp [E]
    rw [traverse_take_average, ← List.length_append, List.take_left]
    exact fixed_noise_endpoint_Jensen T b cells (lead ++ block) trail A
  have h2 : E.avg (fun ys => W (ys.take lead.length)) ≤ E.avg W := by
    dsimp [E]
    rw [traverse_take_average, List.append_assoc, List.take_left]
    exact fixed_noise_endpoint_Jensen T b cells lead (block ++ trail) A
  change E.avg _ ≤ 2 * E.avg W
  refine (avg_mono E (fun ys => abs_sub _ _)).trans ?_
  rw [avg_add]
  linarith

private theorem allLeaves_bind {α β : Type} (P : β → Prop) (Q : Lottery α)
    (f : α → Lottery β) :
    allLeaves P (lotteryBind Q f) ↔ allLeaves (fun x => allLeaves P (f x)) Q := by
  induction Q with
  | pure => rfl
  | mix w a b ha hb => simp [lotteryBind, allLeaves, ha, hb]

private theorem traverse_length_leaves {α β : Type} (F : α → Lottery β) (xs : List α) :
    allLeaves (fun ys => ys.length = xs.length) (lotteryTraverse F xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [lotteryTraverse, allLeaves_bind, allLeaves_map, List.length_cons, Nat.succ.injEq]
    induction F x with
    | pure y => exact ih
    | mix w a b ha hb => exact ⟨ha,hb⟩

private theorem avg_congr_leaves {α : Type} (Q : Lottery α) {f g : α → ℝ}
    (h : allLeaves (fun x => f x = g x) Q) : Q.avg f = Q.avg g := by
  induction Q with
  | pure x => exact h
  | mix w a b ha hb => simp only [Lottery.avg, ha h.1, hb h.2]

def massOnHistory {T : ℕ} (z : TernaryFractional T) (p : Simplex3) (hist : List (Fin 3)) : ℝ :=
  if h : hist.length < T then
    z.mass ⟨⟨hist.length,h⟩, fun k => hist[k.val]⟩ p
  else 0

def listToTernary (T : ℕ) (ys : List (Fin 3)) : TernarySeq T :=
  fun t => ys[t.val]?.getD 2

theorem massOnHistory_take {T : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (ys : List (Fin 3)) (h : ys.length = T) (t : Fin T) :
    massOnHistory z p (ys.take t.val) = z.mass (ternaryEntry (listToTernary T ys) t) p := by
  subst T
  have hl : (ys.take t.val).length = t.val := List.length_take_of_le t.isLt.le
  unfold massOnHistory
  rw [dif_pos (by rw [hl]; exact t.isLt)]
  congr 2
  · exact Fin.ext hl
  · apply (Fin.heq_fun_iff hl).2
    intro i
    have hi : i.val < t.val := by have ht := i.isLt; omega
    unfold listToTernary
    rw [List.getElem?_eq_getElem (hi.trans t.isLt)]
    simp

theorem predictableSum_indexed {β : Type} [Inhabited β] (A : List β → ℝ) (X : β → ℝ) (ys : List β) :
    predictableSum A X ys = ∑ t : Fin ys.length, A (ys.take t.val) * X (ys[t.val]?.getD default) := by
  induction ys generalizing A with
  | nil => simp [predictableSum]
  | cons y ys ih =>
    change _ = ∑ t : Fin (ys.length + 1),
      A ((y::ys).take t.val) * X ((y::ys)[t.val]?.getD default)
    rw [Fin.sum_univ_succ]
    simp [predictableSum, ih, List.take_succ_cons]

theorem list_bucket_representation {T : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (ys : List (Fin 3)) (h : ys.length = T) (k : Fin 3) :
    ternaryBucket z (listToTernary T ys) p k =
    predictableSum (massOnHistory z p) (fun y => (if y = k then 1 else 0) - p.val k) ys := by
  subst T
  rw [predictableSum_indexed]
  unfold ternaryBucket
  apply sum_congr rfl
  intro t _
  rw [massOnHistory_take z p ys rfl t]
  simp [listToTernary, List.getElem?_eq_getElem t.isLt]

theorem predictableSum_add_signal {β : Type} (A : List β → ℝ) (X Y : β → ℝ)
    (ys : List β) :
    predictableSum A (fun y => X y + Y y) ys = predictableSum A X ys + predictableSum A Y ys := by
  induction ys generalizing A with
  | nil => simp [predictableSum]
  | cons y ys ih => simp only [predictableSum, ih]; ring

theorem predictableSum_const_signal {β : Type} (A : List β → ℝ) (c : ℝ) (ys : List β) :
    predictableSum A (fun _ => c) ys = c * predictableSum A (fun _ => 1) ys := by
  induction ys generalizing A with
  | nil => simp [predictableSum]
  | cons y ys ih => simp only [predictableSum, ih]; ring

theorem third_bucket_split {T : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (ys : List (Fin 3)) (h : ys.length = T) :
    ternaryBucket z (listToTernary T ys) p 2 =
      predictableSum (massOnHistory z p) transverseSign ys +
        (1/2 - p.val 2) * predictableSum (massOnHistory z p) (fun _ => 1) ys := by
  rw [list_bucket_representation _ _ _ h]
  rw [show (fun y : Fin 3 => (if y = 2 then 1 else 0) - p.val 2) =
    (fun y => transverseSign y + (1/2 - p.val 2)) by funext y; unfold transverseSign; ring]
  rw [predictableSum_add_signal, predictableSum_const_signal]

private theorem traverse_drift_predictable {α β : Type}
    (F : α → Lottery β) (X : β → ℝ) (xs : List α) (A : List β → ℝ)
    (h : ∀ x ∈ xs, 0 ≤ (F x).avg X) (hA : ∀ hist, 0 ≤ A hist) :
    0 ≤ (lotteryTraverse F xs).avg (predictableSum A X) := by
  induction xs generalizing A with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [lotteryTraverse, avg_bind, avg_map, predictableSum]
    have hc : ∀ z ∈ xs, 0 ≤ (F z).avg X := fun z hz => h z (List.mem_cons.mpr (.inr hz))
    simp only [avg_add, avg_const]
    rw [avg_mul]
    exact add_nonneg (mul_nonneg (hA []) (h x (by simp)))
      (le_avg _ (fun y => ih _ hc (fun hist => hA (y :: hist))))

def firstSignal (p d : ℝ) (y : Fin 3) : ℝ := d * ((if y = 0 then 1 else 0) - p)

theorem active_first_signal_mean {n : ℕ} (j : Fin n) (p d : ℝ) :
    (cellTrial j).avg (firstSignal p d) = d * (cellMean n j - p) := by
  unfold firstSignal
  rw [avg_mul]
  rw [show (fun y : Fin 3 => (if y = 0 then (1:ℝ) else 0) - p) =
      (fun y : Fin 3 => (if y = 0 then (1:ℝ) else 0) + -p) by funext y; ring]
  rw [avg_add, avg_const, (cellTrial_weights j).1]
  ring

theorem drift_padding_first_positive (p : Simplex3) :
    0 ≤ (Lottery.pure (0 : Fin 3)).avg (firstSignal (p.val 0) 1) ∧
    0 ≤ (Lottery.pure (1 : Fin 3)).avg (firstSignal (p.val 0) (-1)) := by
  have hp0 := p.property.1 0
  have hsum := p.property.2
  have hp1 := p.property.1 1
  have hp2 := p.property.1 2
  rw [Fin.sum_univ_three] at hsum
  constructor
  · simp [Lottery.avg, firstSignal]; linarith
  · simpa [Lottery.avg, firstSignal, show (1 : Fin 3) ≠ 0 by decide] using hp0

/-- At a fixed suffix with all active means on the sign-compatible side,
nonnegative predictable mass cannot decrease the expected positive part. -/
theorem protected_drift_suffix (T b : ℕ) (cells : List (Fin (b*b))) (plus : Bool)
    (rounds : List (Fin T)) (p : Simplex3) (B : ℝ) (A : List (Fin 3) → ℝ)
    (hA : ∀ hist, 0 ≤ A hist)
    (hs : ∀ t ∈ rounds, ∀ j,
      (cells.flatMap (List.replicate (b ^ 6)))[t.val]? = some j →
      0 ≤ (if plus then 1 else -1) * (cellMean (b*b) j - p.val 0)) :
    max B 0 ≤ (lotteryTraverse
      (roundTrial cells (if plus then .driftPlus else .driftMinus)) rounds).avg
      (fun ys => max (B + predictableSum A (firstSignal (p.val 0) (if plus then 1 else -1)) ys) 0) := by
  let K : Fin T → Lottery (Fin 3) := roundTrial cells (if plus then .driftPlus else .driftMinus)
  let X := firstSignal (p.val 0) (if plus then 1 else -1)
  have hm (t : Fin T) (ht : t ∈ rounds) : 0 ≤ (K t).avg X := by
    unfold K roundTrial
    split
    · rename_i j hj
      rw [active_first_signal_mean]
      exact hs t ht j hj
    · cases plus <;> simp only [Bool.false_eq_true, if_false, if_true, X]
      · exact (drift_padding_first_positive p).2
      · exact (drift_padding_first_positive p).1
  apply positive_part_protection
  rw [avg_add, avg_const]
  exact le_add_of_nonneg_right (traverse_drift_predictable K X rounds A hm hA)

private theorem avg_mono_leaves {α : Type} (Q : Lottery α) {f g : α → ℝ}
    (h : allLeaves (fun x => f x ≤ g x) Q) : Q.avg f ≤ Q.avg g := by
  induction Q with
  | pure x => exact h
  | mix w a b ha hb =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ha h.1) (sub_nonneg.mpr w.property.2))
      (mul_le_mul_of_nonneg_left (hb h.2) w.property.1)

theorem massOnHistory_nonnegative {T : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (hist : List (Fin 3)) : 0 ≤ massOnHistory z p hist := by
  unfold massOnHistory
  split
  · exact z.nonneg _ _
  · exact le_rfl

private theorem predictable_exposure_nonnegative {β : Type} (A : List β → ℝ)
    (ys : List β) (hA : ∀ hist, 0 ≤ A hist) :
    0 ≤ predictableSum A (fun _ => 1) ys := by
  induction ys generalizing A with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [predictableSum, mul_one]
    exact add_nonneg (hA []) (ih _ (fun hs => hA (y::hs)))

def bucketTransverse {T : ℕ} (z : TernaryFractional T) (p : Simplex3) (ys : List (Fin 3)) : ℝ :=
  predictableSum (massOnHistory z p) transverseSign ys

def noiseList (T b : ℕ) (cells : List (Fin (b*b))) : Lottery (List (Fin 3)) :=
  lotteryTraverse (roundTrial cells .noise) (List.finRange T)

theorem noise_bucket_transverse_bound {T b : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (cells : List (Fin (b*b))) :
    (noiseList T b cells).avg (fun ys => |bucketTransverse z p ys|) ≤
    2 * (noiseList T b cells).avg (fun ys => |ternaryBucket z (listToTernary T ys) p 2|) := by
  let Q := noiseList T b cells
  let M : List (Fin 3) → ℝ := bucketTransverse z p
  let B := fun ys => ternaryBucket z (listToTernary T ys) p 2
  let exposure := predictableSum (massOnHistory z p) (fun _ => 1)
  let c : ℝ := 1/2 - p.val 2
  have hn (ys : List (Fin 3)) : 0 ≤ exposure ys :=
    predictable_exposure_nonnegative _ _ (massOnHistory_nonnegative z p)
  have hN : 0 ≤ Q.avg exposure := le_avg _ hn
  have hlen : allLeaves (fun ys => ys.length = T) Q := by
    simpa [Q, noiseList] using traverse_length_leaves (roundTrial cells .noise) (List.finRange T)
  have hledger : allLeaves (fun ys => B ys = M ys + c * exposure ys) Q :=
    allLeaves_mono (fun ys h => third_bucket_split z p ys h) _ hlen
  have hM : Q.avg M = 0 := by
    simpa only [Q, M, noiseList, bucketTransverse, List.nil_append] using
      conditional_noise_suffix_centered T b cells (List.finRange T) [] (massOnHistory z p)
  have hB : Q.avg B = c * Q.avg exposure := by
    rw [avg_congr_leaves Q hledger, avg_add, avg_mul, hM, zero_add]
  have hD : Q.avg (fun ys => |c * exposure ys|) = |Q.avg B| := by
    simp_rw [abs_mul, abs_of_nonneg (hn _)]
    rw [avg_mul, hB, abs_mul, abs_of_nonneg hN]
  have hpoint : allLeaves (fun ys => |M ys| ≤ |B ys| + |c * exposure ys|) Q := by
    apply allLeaves_mono _ _ hledger
    intro ys hs
    have hh : M ys = B ys - c * exposure ys := by linarith
    rw [hh]
    exact abs_sub _ _
  change Q.avg (fun ys => |M ys|) ≤ 2 * Q.avg (fun ys => |B ys|)
  refine (avg_mono_leaves Q hpoint).trans ?_
  rw [avg_add, hD]
  linarith [avg_abs Q B]

def cellPrices {T b : ℕ} (z : TernaryFractional T) (j : Fin (b*b)) : Finset Simplex3 := by
  classical
  exact z.support.filter (fun p => |p.val 0 - cellMean (b*b) j| < 1/(16 * (b*b : ℕ)))

theorem cellPrices_disjoint {T b : ℕ} (z : TernaryFractional T)
    {i j : Fin (b*b)} (h : i ≠ j) : Disjoint (cellPrices z i) (cellPrices z j) := by
  classical
  rw [Finset.disjoint_left]
  intro p hi hj
  exact cell_neighborhood_disjoint h (p.val 0) ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩

def cellStake {T b : ℕ} (z : TernaryFractional T) (j : Fin (b*b))
    (hist : List (Fin 3)) : ℝ :=
  ∑ p ∈ cellPrices z j, massOnHistory z p hist

private theorem predictable_sum_stakes {α β : Type} (S : Finset α)
    (A : α → List β → ℝ) (X : β → ℝ) (ys : List β) :
    predictableSum (fun hist => ∑ p ∈ S, A p hist) X ys =
      ∑ p ∈ S, predictableSum (A p) X ys := by
  induction ys generalizing A with
  | nil => simp [predictableSum]
  | cons y ys ih =>
    simp only [predictableSum, ih, sum_add_distrib, sum_mul]

def cellTransverse {T b : ℕ} (z : TernaryFractional T) (j : Fin (b*b)) (ys : List (Fin 3)) : ℝ :=
  predictableSum (cellStake z j) transverseSign ys

theorem fixed_noise_cell_terminal_bound {T b : ℕ} (z : TernaryFractional T)
    (cells : List (Fin (b*b))) :
    (∑ j : Fin (b*b), (noiseList T b cells).avg (fun ys => |cellTransverse z j ys|)) ≤
    2 * (noiseList T b cells).avg (fun ys => ternaryCalibrationError z (listToTernary T ys)) := by
  classical
  let Q := noiseList T b cells
  let B := fun p => Q.avg (fun ys => |ternaryBucket z (listToTernary T ys) p 2|)
  have hcell (j : Fin (b*b)) :
      Q.avg (fun ys => |cellTransverse z j ys|) ≤ 2 * ∑ p ∈ cellPrices z j, B p := by
    calc
      _ ≤ Q.avg (fun ys => ∑ p ∈ cellPrices z j, |bucketTransverse z p ys|) := by
        apply avg_mono
        intro ys
        unfold cellTransverse cellStake
        rw [predictable_sum_stakes]
        exact abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ cellPrices z j, Q.avg (fun ys => |bucketTransverse z p ys|) :=
        avg_finset _ _ _
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum (fun p _ => noise_bucket_transverse_bound z p cells)
  have hdis : ((univ : Finset (Fin (b*b))) : Set (Fin (b*b))).PairwiseDisjoint (cellPrices z) := by
    intro i _ j _ h
    exact cellPrices_disjoint z h
  have hsub : (univ.biUnion (cellPrices (b := b) z)) ⊆ z.support := by
    intro p hp
    obtain ⟨j, _, hp'⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hp').1
  have hpos (p : Simplex3) : 0 ≤ B p := le_avg _ (fun _ => abs_nonneg _)
  change (∑ j : Fin (b*b), Q.avg (fun ys => |cellTransverse z j ys|)) ≤ 2 * Q.avg _
  calc
    _ ≤ ∑ j : Fin (b*b), 2 * ∑ p ∈ cellPrices z j, B p := sum_le_sum (fun j _ => hcell j)
    _ = 2 * ∑ p ∈ univ.biUnion (cellPrices (b := b) z), B p := by rw [← mul_sum, sum_biUnion hdis]
    _ ≤ 2 * ∑ p ∈ z.support, B p := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hpos p)) (by norm_num)
    _ ≤ _ := by
      dsimp [B]
      rw [← avg_finset]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply avg_mono
      intro ys
      exact sum_le_sum (fun p _ => single_le_sum (f := fun k : Fin 3 => |ternaryBucket z (listToTernary T ys) p k|) (fun k _ => abs_nonneg _) (mem_univ (2 : Fin 3)))

theorem fixed_noise_all_cell_jumps_bound {T b : ℕ} (z : TernaryFractional T)
    (cells : List (Fin (b*b)))
    (lead block trail : Fin (b*b) → List (Fin T))
    (splitRounds : ∀ j, (lead j ++ block j) ++ trail j = List.finRange T) :
    (∑ j : Fin (b*b), (noiseList T b cells).avg (fun ys =>
      |cellTransverse z j (ys.take ((lead j).length + (block j).length)) -
       cellTransverse z j (ys.take (lead j).length)|)) ≤
    4 * (noiseList T b cells).avg (fun ys => ternaryCalibrationError z (listToTernary T ys)) := by
  let Q := noiseList T b cells
  have h (j : Fin (b*b)) :
      Q.avg (fun ys => |cellTransverse z j (ys.take ((lead j).length + (block j).length)) -
       cellTransverse z j (ys.take (lead j).length)|) ≤ 2 * Q.avg (fun ys => |cellTransverse z j ys|) := by
    simpa only [splitRounds j, Q, noiseList, cellTransverse] using
      fixed_noise_block_jump T b cells (lead j) (block j) (trail j) (cellStake z j)
  calc
    _ ≤ ∑ j : Fin (b*b), 2 * Q.avg (fun ys => |cellTransverse z j ys|) :=
      sum_le_sum (fun j _ => h j)
    _ = 2 * ∑ j : Fin (b*b), Q.avg (fun ys => |cellTransverse z j ys|) := by rw [mul_sum]
    _ ≤ _ := by linarith [fixed_noise_cell_terminal_bound z cells]

theorem noise_sign_law (T b : ℕ) (cells : List (Fin (b*b))) (t : Fin T)
    (f : ℝ → ℝ) :
    (roundTrial cells .noise t).avg (fun y => f (transverseSign y)) =
      (f (-(1/2)) + f (1/2))/2 := by
  unfold roundTrial
  split
  · norm_num [cellTrial, coinHalf, mixProbability, Lottery.avg, transverseSign,
      show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide]
    ring
  · norm_num [noiseTrial, coinHalf, mixProbability, Lottery.avg, transverseSign,
      show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide]
    ring

theorem noise_ternary_fourth_at_fixed_schedule (T b : ℕ)
    (cells : List (Fin (b*b))) (rounds : List (Fin T)) (A : List (Fin 3) → ℝ)
    (x : ℝ) (hA : ∀ hist, 0 ≤ A hist ∧ A hist ≤ 1) :
    (lotteryTraverse (roundTrial cells .noise) rounds).avg
      (fun ys => (x + predictableSum A transverseSign ys)^4) ≤
    x^4 + 3 * (rounds.length : ℝ) * x^2/2 +
      (3 * (rounds.length : ℝ)^2 - 2 * rounds.length)/16 := by
  induction rounds generalizing A x with
  | nil => simp [lotteryTraverse, Lottery.avg, predictableSum]
  | cons t ts ih =>
    let n : ℝ := ts.length
    let a := A []
    let W := fun s : ℝ => s^4 + 3*n*s^2/2 + (3*n^2-2*n)/16
    let F := roundTrial (T := T) cells .noise
    let u := fun y => x + a * transverseSign y
    have hbound : (lotteryTraverse F (t::ts)).avg
      (fun ys => (x + predictableSum A transverseSign ys)^4) ≤ (F t).avg (fun y => W (u y)) := by
      simp only [lotteryTraverse, avg_bind, avg_map, predictableSum, ← add_assoc]
      apply avg_mono
      intro y
      exact ih (fun hs => A (y :: hs)) (u y) (fun hs => hA (y :: hs))
    refine hbound.trans ?_
    dsimp [F,u]
    rw [noise_sign_law T b cells t (fun y => W (x + a * y))]
    have hn : 0 ≤ n := by dsimp [n]; positivity
    have hs : a^2 ≤ 1 := by dsimp [a]; nlinarith [(hA []).1,(hA []).2]
    have hfour : a^4 ≤ 1 := by
      nlinarith [mul_le_mul hs hs (sq_nonneg a) (by norm_num : (0:ℝ) ≤ 1)]
    have hx : a^2*x^2 ≤ x^2 := by simpa using mul_le_mul_of_nonneg_right hs (sq_nonneg x)
    have hnx : n*a^2 ≤ n := by simpa using mul_le_mul_of_nonneg_left hs hn
    push_cast
    change (W (x + a * (-(1/2))) + W (x + a * (1/2)))/2 ≤
      x^4 + 3*(n+1)*x^2/2 + (3*(n+1)^2-2*(n+1))/16
    dsimp [W]
    nlinarith only [hfour,hx,hnx]

def noiseEnergy (A : List (Fin 3) → ℝ) (ys : List (Fin 3)) : ℝ :=
  predictableSum (fun h => (A h)^2) (fun _ => 1) ys

theorem noise_ternary_second_at_fixed_schedule (T b : ℕ)
    (cells : List (Fin (b*b))) (rounds : List (Fin T)) (A : List (Fin 3) → ℝ) (x : ℝ) :
    (lotteryTraverse (roundTrial cells .noise) rounds).avg
      (fun ys => (x + predictableSum A transverseSign ys)^2) =
    x^2 + (lotteryTraverse (roundTrial cells .noise) rounds).avg (noiseEnergy A) / 4 := by
  induction rounds generalizing A x with
  | nil => simp [lotteryTraverse, Lottery.avg, predictableSum, noiseEnergy]
  | cons t ts ih =>
    let F := roundTrial (T := T) cells .noise
    let Q := lotteryTraverse F ts
    let a := A []
    let amp := fun y hist => A (y :: hist)
    change (lotteryTraverse F (t::ts)).avg _ = _
    have he :
        (F t).avg (fun y => Q.avg (fun ys =>
          ((x + a * transverseSign y) + predictableSum (amp y) transverseSign ys)^2)) =
        (F t).avg (fun y => (x + a * transverseSign y)^2 + Q.avg (noiseEnergy (amp y))/4) := by
      congr 1
      funext y
      exact ih (amp y) (x+a*transverseSign y)
    have hExp :
        (lotteryTraverse F (t::ts)).avg (noiseEnergy A) =
          a^2 + (F t).avg (fun y => Q.avg (noiseEnergy (amp y))) := by
      simp only [lotteryTraverse, avg_bind, avg_map, noiseEnergy, predictableSum,
        mul_one, avg_add, avg_const, Q, amp, a]
      rfl
    have hleft : (lotteryTraverse F (t::ts)).avg
        (fun ys => (x + predictableSum A transverseSign ys)^2) =
        (F t).avg (fun y => Q.avg (fun ys =>
          ((x + a * transverseSign y) + predictableSum (amp y) transverseSign ys)^2)) := by
      simp only [lotteryTraverse, avg_bind, avg_map, predictableSum, ← add_assoc]
      rfl
    rw [hleft, he, hExp, avg_add, noise_sign_law T b cells t (fun s => (x+a*s)^2)]
    have hDiv : (F t).avg (fun y => Q.avg (noiseEnergy (amp y)) / 4) =
        ((F t).avg (fun y => Q.avg (noiseEnergy (amp y)))) / 4 := by
      simpa only [div_eq_mul_inv, mul_comm _ (4:ℝ)⁻¹] using
        avg_mul (F t) (4:ℝ)⁻¹ (fun y => Q.avg (noiseEnergy (amp y)))
    rw [hDiv]
    ring

private theorem lottery_Jensen_square {α : Type} (Q : Lottery α) (f : α → ℝ) :
    (Q.avg f)^2 ≤ Q.avg (fun y => (f y)^2) := by
  induction Q with
  | pure y => exact le_rfl
  | mix w a b ha hb =>
    simp only [Lottery.avg]
    have h0 := w.property.1
    have h1 := w.property.2
    have h := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (a.avg f - b.avg f))
    nlinarith only [h, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left hb h0]

theorem predictable_mass_cauchy (A : List (Fin 3) → ℝ) (ys : List (Fin 3)) :
    (predictableSum A (fun _ => 1) ys)^2 ≤ (ys.length : ℝ) * noiseEnergy A ys := by
  unfold noiseEnergy
  rw [predictableSum_indexed, predictableSum_indexed]
  have h := sum_mul_sq_le_sq_mul_sq (R := ℝ) (univ : Finset (Fin ys.length))
    (fun t => A (ys.take t.val)) (fun _ => 1)
  simpa [mul_comm] using h

theorem noise_ternary_variance_from_mass (T b : ℕ)
    (cells : List (Fin (b*b))) (rounds : List (Fin T)) (A : List (Fin 3) → ℝ)
    (hL : 0 < rounds.length) :
    ((lotteryTraverse (roundTrial cells .noise) rounds).avg
      (predictableSum A (fun _ => 1)))^2 / (4 * (rounds.length : ℝ)) ≤
    (lotteryTraverse (roundTrial cells .noise) rounds).avg (fun ys => (predictableSum A transverseSign ys)^2) := by
  let Q := lotteryTraverse (roundTrial cells .noise) rounds
  have hcond : allLeaves (fun ys => ys.length = rounds.length) Q :=
    traverse_length_leaves _ _
  have hc : allLeaves (fun ys => (predictableSum A (fun _ => 1) ys)^2 ≤
      (rounds.length : ℝ) * noiseEnergy A ys) Q := by
    apply allLeaves_mono _ _ hcond
    intro ys h
    rw [← h]
    exact predictable_mass_cauchy A ys
  have h1 := (lottery_Jensen_square Q (predictableSum A (fun _ => 1))).trans (avg_mono_leaves Q hc)
  rw [avg_mul] at h1
  have h2 := noise_ternary_second_at_fixed_schedule T b cells rounds A 0
  simp only [zero_add, zero_pow (by decide : (2:ℕ) ≠ 0)] at h2
  change _ ≤ Q.avg _
  rw [h2]
  have hp : (0 : ℝ) < rounds.length := by exact_mod_cast hL
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [h1]

private theorem traverse_allLeaves_relation {α β : Type} (F : α → Lottery β)
    (R : α → β → Prop) (h : ∀ x, allLeaves (R x) (F x)) (xs : List α) :
    allLeaves (List.Forall₂ R xs) (lotteryTraverse F xs) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    rw [lotteryTraverse, allLeaves_bind]
    apply allLeaves_mono _ _ (h x)
    intro y hy
    rw [allLeaves_map]
    exact allLeaves_mono (fun _ hz => List.Forall₂.cons hy hz) _ ih

private theorem rowRelation_unpack {b : ℕ} {rs : List (Fin b × Bool)} {visits : List (VisitedRow b)}
    (h : List.Forall₂ (fun r v => (v.row, v.outerStop) = r ∧
        TraceSpec (rowCells b v.row) v.cells) rs visits) :
    visits.map (fun v => (v.row,v.outerStop)) = rs ∧
      ∀ v ∈ visits, TraceSpec (rowCells b v.row) v.cells := by
  induction h with
  | nil => simp
  | @cons a v as vs hr hus ih =>
    rcases ih with ⟨he, hs⟩
    constructor
    · rw [List.map_cons, hr.1, he]
    · intro y hy
      rcases List.mem_cons.mp hy with hEq | hh
      · simpa [hEq] using hr.2
      · exact hs y hh

theorem square_latent_schedule_valid (b : ℕ) (hb : 1 ≤ b) :
    allLeaves (fun rs =>
      TraceSpec (List.finRange b) (rs.map (fun v => (v.row,v.outerStop))) ∧
      ∀ v ∈ rs, TraceSpec (rowCells b v.row) v.cells) (squareLatentSchedule b hb) := by
  let p := visitProbability b hb
  let F := fun r : Fin b × Bool => (stopTrace p (rowCells b r.1)).map
    (fun cells => (⟨r.1,r.2,cells⟩ : VisitedRow b))
  let R := fun r : Fin b × Bool => fun v : VisitedRow b =>
    (v.row, v.outerStop) = r ∧ TraceSpec (rowCells b v.row) v.cells
  change allLeaves _ (lotteryBind (stopTrace p (List.finRange b)) (lotteryTraverse F))
  rw [allLeaves_bind]
  apply allLeaves_mono _ _ (stopTrace_spec p (List.finRange b))
  intro rows hrows
  have hF (r : Fin b × Bool) : allLeaves (R r) (F r) := by
    unfold F
    rw [allLeaves_map]
    exact allLeaves_mono (fun _ hh => ⟨by cases r; rfl, hh⟩) _ (stopTrace_spec p _)
  apply allLeaves_mono _ _ (traverse_allLeaves_relation F R hF rows)
  intro output hout
  obtain ⟨he, hm⟩ := rowRelation_unpack hout
  exact ⟨he ▸ hrows, hm⟩

theorem TraceSpec.prefix {α : Type} {xs : List α} {vs : List (α × Bool)}
    (h : TraceSpec xs vs) : vs.map Prod.fst <+: xs := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | stop x xs => exact ⟨xs, rfl⟩
  | keep _ ih =>
    obtain ⟨ys, he⟩ := ih
    exact ⟨ys, congrArg (fun l => _ :: l) he⟩

private theorem traceLength {α : Type} {xs : List α} {vs : List (α × Bool)}
    (h : TraceSpec xs vs) : vs.length ≤ xs.length := by
  have hp := h.prefix.length_le
  simpa using hp

theorem latent_active_cells_bound (b : ℕ) (hb : 1 ≤ b) :
    allLeaves (fun rs => (scheduleProjection rs).length ≤ b*b) (squareLatentSchedule b hb) := by
  apply allLeaves_mono _ _ (square_latent_schedule_valid b hb)
  intro rs h
  have hrows : rs.length ≤ b := by
    simpa using traceLength h.1
  have hcells (v : VisitedRow b) (hv : v ∈ rs) : v.cells.length ≤ b := by
    simpa [rowCells] using traceLength (h.2 v hv)
  have hp : (scheduleProjection rs).length ≤ rs.length*b := by
    clear hrows h
    induction rs with
    | nil => simp [scheduleProjection]
    | cons r rs ih =>
      have hu := hcells r (by simp)
      have hv := ih (fun v h => hcells v (List.mem_cons.mpr (.inr h)))
      simp only [scheduleProjection, List.map_cons, List.flatten_cons, List.length_append,
        List.length_map, List.length_cons, Nat.add_mul, one_mul] at *
      omega
  exact hp.trans (Nat.mul_le_mul_right b hrows)

private theorem finiteLotteryModel {α : Type} (Q : Lottery α) :
    ∃ (Y : Type) (_ : Fintype Y) (R : Lottery Y) (decode : Y → α),
      ∀ f : α → ℝ, Q.avg f = R.avg (fun y => f (decode y)) := by
  induction Q with
  | pure x => exact ⟨Unit, inferInstance, .pure (), fun _ => x, fun _ => rfl⟩
  | mix w a b ha hb =>
    obtain ⟨Y, hY, R, da, hRa⟩ := ha
    obtain ⟨Z, hZ, S, db, hSb⟩ := hb
    letI : Fintype Y := hY
    letI : Fintype Z := hZ
    refine ⟨Y ⊕ Z, inferInstance, .mix w (R.map Sum.inl) (S.map Sum.inr),
      Sum.elim da db, ?_⟩
    intro f
    simp only [Lottery.avg, avg_map, Sum.elim_inl, Sum.elim_inr, hRa, hSb]

theorem lottery_moment_interpolation {α : Type} (Q : Lottery α) (X : α → ℝ) :
    (Q.avg (fun y => |X y|))^2 * Q.avg (fun y => X y^4) ≥
      (Q.avg (fun y => X y^2))^3 := by
  obtain ⟨Y, hY, R, g, h⟩ := finiteLotteryModel Q
  letI : Fintype Y := hY
  simp_rw [h, ← lawOfLottery_ev]
  exact finite_moment_interpolation (lawOfLottery R) (fun y => X (g y))

theorem noise_block_abs_lower (T b : ℕ) (cells : List (Fin (b*b))) (rounds : List (Fin T))
    (A : List (Fin 3) → ℝ) (hA : ∀ hist, 0 ≤ A hist ∧ A hist ≤ 1)
    (hn : 0 < rounds.length) :
    ((lotteryTraverse (roundTrial cells .noise) rounds).avg
      (predictableSum A (fun _ => 1)))^3 /
      (2 * √3 * (rounds.length : ℝ)^2 * √(rounds.length : ℝ)) ≤
    (lotteryTraverse (roundTrial cells .noise) rounds).avg
      (fun ys => |predictableSum A transverseSign ys|) := by
  let Q := lotteryTraverse (roundTrial cells .noise) rounds
  let X := predictableSum A transverseSign
  let n : ℝ := rounds.length
  let m := Q.avg (predictableSum A (fun _ => 1))
  let e := Q.avg (fun ys => |X ys|)
  let v := Q.avg (fun ys => X ys^2)
  let k := Q.avg (fun ys => X ys^4)
  change m^3 / (2 * √3 * n^2 * √n) ≤ e
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  have he : 0 ≤ e := le_avg _ (fun _ => abs_nonneg _)
  have hm : 0 ≤ m := le_avg _ (fun ys => predictable_exposure_nonnegative _ ys (fun h => (hA h).1))
  have hv : m^2/(4*n) ≤ v := noise_ternary_variance_from_mass T b cells rounds A hn
  have hk0 := noise_ternary_fourth_at_fixed_schedule T b cells rounds A 0 hA
  simp only [zero_add, zero_pow (by decide : (4:ℕ) ≠ 0), zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero, zero_div] at hk0
  have hk : k ≤ 3*n^2/16 := by dsimp [k, X, Q, n] at *; linarith
  have hI : v^3 ≤ e^2*k := lottery_moment_interpolation Q X
  have h1 := (pow_le_pow_left₀ (show 0 ≤ m^2/(4*n) by positivity) hv 3).trans
    (hI.trans (mul_le_mul_of_nonneg_left hk (sq_nonneg e)))
  have h2 : m^6 / (64*n^3) ≤ e^2*(3*n^2/16) := by
    convert h1 using 1
    ring
  have h3 := (div_le_iff₀ (show 0 < 64*n^3 by positivity)).mp h2
  let d := 2 * √(3:ℝ) * n^2 * √n
  have hd : 0 < d := by dsimp [d]; positivity
  have hd2 : d^2 = 12*n^5 := by
    dsimp [d]
    simp only [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sq_sqrt hn'.le]
    ring
  have andSquare : (m^3)^2 ≤ (e*d)^2 := by
    rw [mul_pow, hd2]
    nlinarith only [h3]
  have hh : m^3 ≤ e*d := (sq_le_sq₀ (by positivity) (mul_nonneg he hd.le)).mp andSquare
  exact (div_le_iff₀ hd).mpr hh

private theorem rowCells_descending (b : ℕ) (r : Fin b) :
    List.Pairwise (· > ·) (rowCells b r) := by
  unfold rowCells
  rw [List.pairwise_map, List.pairwise_reverse]
  exact (List.pairwise_lt_finRange b).imp (fun h => within_row_order b r.val h)

private theorem cell_index_belongs_row {b : ℕ} {r : Fin b} {j : Fin (b*b)}
    (hj : j ∈ rowCells b r) : r.val*b ≤ j.val ∧ j.val < (r.val+1)*b := by
  unfold rowCells at hj
  obtain ⟨a,_,ha⟩ := List.mem_map.mp hj
  have he : j.val = r.val * b + a.val := (congrArg Fin.val ha).symm
  rw [he, Nat.add_mul, one_mul]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.isLt _⟩

private theorem valid_row_order {b : ℕ} {rs : List (VisitedRow b)}
    (h : TraceSpec (List.finRange b) (rs.map (fun v => (v.row,v.outerStop)))) :
    rs.Pairwise (fun x y => x.row < y.row) := by
  have hp := h.prefix.sublist
  rw [List.map_map] at hp
  rw [← List.pairwise_map (f := VisitedRow.row)]
  exact (List.pairwise_lt_finRange b).sublist hp

private theorem valid_cell_order {b : ℕ} {v : VisitedRow b}
    (h : TraceSpec (rowCells b v.row) v.cells) :
    v.cells.Pairwise (fun x y => x.1 > y.1) := by
  rw [← List.pairwise_map (f := Prod.fst)]
  exact (rowCells_descending b v.row).sublist h.prefix.sublist

theorem inner_guard_later_cells_larger {b : ℕ} {rs : List (VisitedRow b)}
    (hr : TraceSpec (List.finRange b) (rs.map (fun v => (v.row,v.outerStop))))
    (hc : ∀ v ∈ rs, TraceSpec (rowCells b v.row) v.cells)
    (lead tail : List (VisitedRow b)) (v : VisitedRow b)
    (u k : List (Fin (b*b) × Bool)) (j : Fin (b*b))
    (hRs : rs = lead ++ v :: tail) (hCs : v.cells = u ++ (j,true) :: k) :
    k = [] ∧ ∀ w ∈ tail, ∀ j' ∈ w.cells.map Prod.fst, j < j' := by
  have hv : v ∈ rs := by simp [hRs]
  have hv' := hc v hv
  refine ⟨hv'.stopped_only_last u k j hCs, ?_⟩
  intro w hw j' hj'
  have ho := valid_row_order hr
  rw [hRs, List.pairwise_append, List.pairwise_cons] at ho
  have hlt := ho.2.1.1 w hw
  have hj : j ∈ rowCells b v.row :=
    hv'.prefix.sublist.subset (by simp [hCs])
  have hj2 : j' ∈ rowCells b w.row :=
    (hc w (by simp [hRs,hw])).prefix.sublist.subset hj'
  have a := (cell_index_belongs_row hj).2
  have d := (cell_index_belongs_row hj2).1
  exact a.trans_le ((Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)).trans d)

theorem outer_guard_later_cells_smaller {b : ℕ} {rs : List (VisitedRow b)}
    (hr : TraceSpec (List.finRange b) (rs.map (fun v => (v.row,v.outerStop))))
    (hc : ∀ v ∈ rs, TraceSpec (rowCells b v.row) v.cells)
    (lead tail : List (VisitedRow b)) (v : VisitedRow b)
    (u k : List (Fin (b*b) × Bool)) (j : Fin (b*b)) (coin : Bool)
    (hRs : rs = lead ++ v :: tail) (ho : v.outerStop = true)
    (hCs : v.cells = u ++ (j,coin) :: k) :
    tail = [] ∧ ∀ j' ∈ k.map Prod.fst, j' < j := by
  have hslot : rs.map (fun v => (v.row,v.outerStop)) =
      (lead.map (fun v => (v.row,v.outerStop))) ++ (v.row,true) ::
        (tail.map (fun v => (v.row,v.outerStop))) := by simp [hRs,ho]
  have hnil := hr.stopped_only_last _ _ _ hslot
  have hv : v ∈ rs := by simp [hRs]
  refine ⟨List.map_eq_nil_iff.mp hnil, ?_⟩
  intro j' hj'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj'
  have hcells := valid_cell_order (hc v hv)
  rw [hCs, List.pairwise_append, List.pairwise_cons] at hcells
  exact hcells.2.1.1 a ha

theorem guarded_increment_sum_le_terminal (n : ℕ) (φ : ℕ → ℝ) (use : ℕ → Bool)
    (hφ : ∀ t, 0 ≤ φ t)
    (h : ∀ i j, i < j → j < n → use i = true → φ j ≤ φ (j+1)) :
    (∑ j ∈ range n, if use j then φ (j+1) - φ j else 0) ≤ φ n := by
  induction n with
  | zero => simpa using hφ 0
  | succ n ih =>
    have ih' := ih (fun i j hij hj => h i j hij (Nat.lt_succ_of_lt hj))
    rw [sum_range_succ]
    by_cases hn : use n = true
    · rw [if_pos hn]
      linarith
    · rw [if_neg hn,add_zero]
      by_cases hex : ∃ i, i < n ∧ use i = true
      · obtain ⟨i, hi, hi'⟩ := hex
        exact ih'.trans (h i n hi (Nat.lt_succ_self n) hi')
      · have hz : ∑ j ∈ range n, (if use j then φ (j+1) - φ j else 0) = 0 := by
          apply sum_eq_zero
          intro j hj
          exact if_neg (fun e => hex ⟨j,mem_range.mp hj,e⟩)
        rw [hz]
        exact hφ _

theorem cellStake_bounds {T b : ℕ} (z : TernaryFractional T) (j : Fin (b*b))
    (hist : List (Fin 3)) : 0 ≤ cellStake z j hist ∧ cellStake z j hist ≤ 1 := by
  classical
  unfold cellStake
  constructor
  · exact sum_nonneg (fun p _ => massOnHistory_nonnegative z p hist)
  · unfold massOnHistory
    by_cases h : hist.length < T
    · simp only [dif_pos h]
      calc
        _ ≤ ∑ p ∈ z.support, z.mass ⟨⟨hist.length,h⟩, fun k => hist[k.val]⟩ p := by
          exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).1)
            (fun p _ _ => z.nonneg _ p)
        _ = 1 := z.total _
    · simp [h]

private theorem lottery_Jensen_cube {α : Type} (Q : Lottery α) (f : α → ℝ)
    (hf : ∀ y, 0 ≤ f y) : (Q.avg f)^3 ≤ Q.avg (fun y => (f y)^3) := by
  induction Q with
  | pure y => exact le_rfl
  | mix w a b ha hb =>
    simp only [Lottery.avg]
    have h0 := w.property.1
    have h1 := w.property.2
    have hp : 0 ≤ (2-w.val)*a.avg f + (1+w.val)*b.avg f := by
      exact add_nonneg (mul_nonneg (by linarith) (le_avg _ hf))
        (mul_nonneg (by linarith) (le_avg _ hf))
    have h := mul_nonneg (mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))
      (sq_nonneg (a.avg f - b.avg f))) hp
    nlinarith only [h, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left hb h0]

def conditionalBlockMass (T b : ℕ) (cells : List (Fin (b*b))) (lead block : List (Fin T))
    (A : List (Fin 3) → ℝ) : ℝ :=
  (lotteryTraverse (roundTrial cells .noise) lead).avg (fun hist =>
    (lotteryTraverse (roundTrial cells .noise) block).avg
      (predictableSum (fun short => A (hist ++ short)) (fun _ => 1)))

def conditionalBlockJumpAbs (T b : ℕ) (cells : List (Fin (b*b))) (lead block : List (Fin T))
    (A : List (Fin 3) → ℝ) : ℝ :=
  (lotteryTraverse (roundTrial cells .noise) lead).avg (fun hist =>
    (lotteryTraverse (roundTrial cells .noise) block).avg (fun ys =>
      |predictableSum (fun short => A (hist ++ short)) transverseSign ys|))

theorem fixed_noise_block_mass_to_jump (T b : ℕ) (cells : List (Fin (b*b)))
    (lead block : List (Fin T)) (A : List (Fin 3) → ℝ)
    (hA : ∀ hist, 0 ≤ A hist ∧ A hist ≤ 1) (hL : 0 < block.length) :
    (conditionalBlockMass T b cells lead block A)^3 /
      (2 * √3 * (block.length : ℝ)^2 * √(block.length : ℝ)) ≤
    conditionalBlockJumpAbs T b cells lead block A := by
  let F := roundTrial (T:=T) cells .noise
  let R := lotteryTraverse F lead
  let Q := lotteryTraverse F block
  let M := fun hist => Q.avg (predictableSum (fun short => A (hist ++ short)) (fun _ => 1))
  let J := fun hist => Q.avg (fun ys => |predictableSum (fun short => A (hist ++ short)) transverseSign ys|)
  let d := 2 * √(3:ℝ) * (block.length : ℝ)^2 * √(block.length : ℝ)
  have hB : (0 : ℝ) < block.length := by exact_mod_cast hL
  have hd : 0 < d := by dsimp [d]; positivity
  have hM (hist : List (Fin 3)) : 0 ≤ M hist :=
    le_avg _ (fun ys => predictable_exposure_nonnegative _ ys (fun short => (hA (hist ++ short)).1))
  change (R.avg M)^3/d ≤ R.avg J
  calc
    _ ≤ (R.avg (fun h => (M h)^3))/d :=
      div_le_div_of_nonneg_right (lottery_Jensen_cube R M hM) hd.le
    _ = R.avg (fun h => (M h)^3/d) := by
      simp_rw [div_eq_mul_inv, mul_comm _ d⁻¹]
      rw [avg_mul]
    _ ≤ _ := avg_mono R (fun hist => noise_block_abs_lower T b cells block
      (fun short => A (hist ++ short)) (fun short => hA (hist ++ short)) hL)

private def observeStop {α β : Type} (p : Price) (F : α → Lottery β) :
    List α → Lottery (List (β × Bool))
  | [] => .pure []
  | x :: xs => lotteryBind (F x) fun y =>
    .mix p ((observeStop p F xs).map ((y,false)::·)) (.pure [(y,true)])

private theorem randomized_guard_selection {α β : Type} (p : Price) (F : α → Lottery β)
    (xs : List α) (U : List β → β → ℝ) :
    (observeStop p F xs).avg (traceScore U (fun m => if m then 1 else 0)) =
      p.val * (observeStop p F xs).avg (traceScore U (fun _ => 1)) := by
  induction xs generalizing U with
  | nil => simp [observeStop, traceScore, Lottery.avg]
  | cons x xs ih =>
    simp only [observeStop, avg_bind]
    rw [← avg_mul]
    congr 1
    funext y
    simp only [Lottery.avg, avg_map, traceScore, Bool.false_eq_true, if_false, if_true,
      zero_mul, one_mul, zero_add, add_zero]
    rw [ih, avg_add, avg_const]
    ring

private theorem avg_commute {α β : Type} (Q : Lottery α) (R : Lottery β) (f : α → β → ℝ) :
    Q.avg (fun x => R.avg (f x)) = R.avg (fun y => Q.avg (fun x => f x y)) := by
  induction Q with
  | pure => rfl
  | mix w a b ha hb =>
    simp only [Lottery.avg, ha, hb]
    rw [avg_add, avg_mul, avg_mul]

private theorem observeStop_reorder {α β : Type} (p : Price) (F : α → Lottery β)
    (xs : List α) (g : List (β × Bool) → ℝ) :
    (observeStop p F xs).avg g =
      (stopTrace p xs).avg (fun ts =>
        (lotteryTraverse (fun r => (F r.1).map (fun y => (y,r.2))) ts).avg g) := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    simp only [observeStop, stopTrace, avg_bind, avg_map, Lottery.avg]
    rw [avg_add, avg_mul, avg_mul]
    simp only [lotteryTraverse, avg_bind, avg_map, Prod.fst, Prod.snd, Lottery.avg]
    congr 2
    simp_rw [ih]
    exact avg_commute _ _ _

/-- The same guard selection identity when the observation blocks are drawn
after all stop marks; the predictable summand sees only sampled blocks. -/
theorem presampled_guard_selection {α β : Type} (p : Price) (F : α → Lottery β)
    (xs : List α) (U : List β → β → ℝ) :
    (stopTrace p xs).avg (fun ts =>
      (lotteryTraverse (fun r => (F r.1).map (fun y => (y,r.2))) ts).avg
        (traceScore U (fun m => if m then 1 else 0))) =
    p.val * (stopTrace p xs).avg (fun ts =>
      (lotteryTraverse (fun r => (F r.1).map (fun y => (y,r.2))) ts).avg
        (traceScore U (fun _ => 1))) := by
  rw [← observeStop_reorder, ← observeStop_reorder]
  exact randomized_guard_selection p F xs U

theorem ternary_five_eighths_lower_bounded (T : ℕ) (hT : 1 ≤ T)
    (hsmall : T ≤ 2^30) :
    (2 : ℝ) ^ (-(19 : ℤ)) * (T : ℝ) ^ ((5 : ℝ) / 8) ≤ F3 T := by
  have hm : (T : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by exact_mod_cast hsmall
  have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ T by positivity) hm (by norm_num : (0:ℝ) ≤ 5/8)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hh : (2 : ℝ) ^ ((30 : ℝ) * (5 / 8)) ≤ (2 : ℝ) ^ (19 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  apply le_trans _ (ternary_one_lower hT)
  calc
    _ ≤ (2 : ℝ) ^ (-(19 : ℤ)) * (2 : ℝ) ^ (19 : ℝ) :=
      mul_le_mul_of_nonneg_left (h.trans hh) (by positivity)
    _ = 1 := by norm_num

theorem conditionalBlockJumpAbs_eq_endpoints (T b : ℕ) (cells : List (Fin (b*b)))
    (lead block trail : List (Fin T)) (A : List (Fin 3) → ℝ) :
    conditionalBlockJumpAbs T b cells lead block A =
      (lotteryTraverse (roundTrial cells .noise) ((lead++block)++trail)).avg
        (fun ys => |predictableSum A transverseSign (ys.take (lead.length+block.length)) -
          predictableSum A transverseSign (ys.take lead.length)|) := by
  unfold conditionalBlockJumpAbs
  rw [List.append_assoc, traverse_append_average]
  apply avg_congr_leaves
  apply allLeaves_mono _ _ (traverse_length_leaves _ lead)
  intro hist hhist
  rw [traverse_append_average]
  apply avg_congr_leaves
  apply allLeaves_mono _ _ (traverse_length_leaves _ block)
  intro ys hys
  have he (zs : List (Fin 3)) : (hist ++ (ys ++ zs)).take (lead.length + block.length) = hist ++ ys := by
    rw [← hhist, ← hys, ← List.length_append, ← List.append_assoc, List.take_left]
  simp_rw [he]
  rw [← hhist]
  simp only [List.take_left, predictableSum_append, add_sub_cancel_left, avg_const]
def cellLead (T b : ℕ) (cells : List (Fin (b*b))) (j : Fin (b*b)) : List (Fin T) :=
  (List.finRange T).take (cells.idxOf j * b^6)

def cellBlock (T b : ℕ) (cells : List (Fin (b*b))) (j : Fin (b*b)) : List (Fin T) :=
  ((List.finRange T).drop (cells.idxOf j * b^6)).take (if j ∈ cells then b^6 else 0)

def cellTrail (T b : ℕ) (cells : List (Fin (b*b))) (j : Fin (b*b)) : List (Fin T) :=
  ((List.finRange T).drop (cells.idxOf j * b^6)).drop (if j ∈ cells then b^6 else 0)

theorem concrete_cell_rounds_split (T b : ℕ) (cells : List (Fin (b*b))) (j : Fin (b*b)) :
    (cellLead T b cells j ++ cellBlock T b cells j) ++ cellTrail T b cells j = List.finRange T := by
  unfold cellLead cellBlock cellTrail
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem concrete_cell_block_length (T b : ℕ) (cells : List (Fin (b*b))) (j : Fin (b*b))
    (hcap : cells.length * b^6 ≤ T) :
    (cellBlock T b cells j).length = if j ∈ cells then b^6 else 0 := by
  unfold cellBlock
  by_cases hj : j ∈ cells
  · simp only [if_pos hj]
    apply List.length_take_of_le
    rw [List.length_drop, List.length_finRange]
    have hi : cells.idxOf j + 1 ≤ cells.length := List.idxOf_lt_length_iff.mpr hj
    have he := (Nat.mul_le_mul_right (b^6) hi).trans hcap
    rw [Nat.add_mul, one_mul] at he
    omega
  · simp [hj]

def squareNoiseCellMass {T b : ℕ} (z : TernaryFractional T) (cells : List (Fin (b*b)))
    (j : Fin (b*b)) : ℝ :=
  conditionalBlockMass T b cells (cellLead T b cells j) (cellBlock T b cells j) (cellStake z j)

def blockNormalizer (b : ℕ) : ℝ :=
  2 * √(3:ℝ) * ((b^6 : ℕ) : ℝ)^2 * √((b^6 : ℕ) : ℝ)

theorem fixed_schedule_noise_mass_cubes {T b : ℕ} (hb : 1 ≤ b)
    (z : TernaryFractional T) (cells : List (Fin (b*b))) (hcap : cells.length * b^6 ≤ T) :
    (∑ j : Fin (b*b), (squareNoiseCellMass z cells j)^3 / blockNormalizer b) ≤
      4 * (noiseList T b cells).avg (fun ys => ternaryCalibrationError z (listToTernary T ys)) := by
  have hlength := concrete_cell_block_length T b cells
  have hL : 0 < b^6 := Nat.pow_pos (Nat.succ_le_iff.mp hb)
  let Q := noiseList T b cells
  let lead := cellLead T b cells
  let B := cellBlock T b cells
  let trail := cellTrail T b cells
  let jumps := fun j => Q.avg (fun ys =>
    |cellTransverse z j (ys.take ((lead j).length + (B j).length)) -
      cellTransverse z j (ys.take (lead j).length)|)
  have hpoint (j : Fin (b*b)) : (squareNoiseCellMass z cells j)^3 / blockNormalizer b ≤ jumps j := by
    unfold squareNoiseCellMass
    have hJ : conditionalBlockJumpAbs T b cells (lead j) (B j) (cellStake z j) = jumps j := by
      rw [conditionalBlockJumpAbs_eq_endpoints T b cells (lead j) (B j) (trail j),
        concrete_cell_rounds_split]
      rfl
    rw [← hJ]
    by_cases hj : j ∈ cells
    · have hlen : (B j).length = b^6 := by simpa [B,hj] using hlength j hcap
      have hpos : 0 < (B j).length := hlen ▸ hL
      have hm := fixed_noise_block_mass_to_jump T b cells (lead j) (B j) (cellStake z j)
        (cellStake_bounds z j) hpos
      rw [hlen] at hm
      exact hm
    · have hl : B j = [] := List.length_eq_zero_iff.mp (by simpa [B,hj] using hlength j hcap)
      simp [lead, show cellBlock T b cells j = [] from hl, hl, conditionalBlockMass,
        conditionalBlockJumpAbs, lotteryTraverse, Lottery.avg, predictableSum, avg_const]
  exact (sum_le_sum (fun j _ => hpoint j)).trans
    (fixed_noise_all_cell_jumps_bound z cells lead B trail (concrete_cell_rounds_split T b cells))

theorem squareNoiseCellMass_nonneg {T b : ℕ} (z : TernaryFractional T)
    (cells : List (Fin (b*b))) (j : Fin (b*b)) : 0 ≤ squareNoiseCellMass z cells j := by
  unfold squareNoiseCellMass conditionalBlockMass
  refine le_avg _ (fun hist => le_avg _ (fun ys => ?_))
  exact predictable_exposure_nonnegative _ _ (fun h => (cellStake_bounds z j (hist++h)).1)

def averagedNoiseMass {T : ℕ} (b : ℕ) (hb : 1 ≤ b)
    (z : TernaryFractional T) (j : Fin (b*b)) : ℝ :=
  (squareLatentSchedule b hb).avg (fun rows => squareNoiseCellMass z (scheduleProjection rows) j)

def averagedNoiseCost {T : ℕ} (b : ℕ) (hb : 1 ≤ b) (z : TernaryFractional T) : ℝ :=
  (squareLatentSchedule b hb).avg (fun rows =>
    (noiseList T b (scheduleProjection rows)).avg
      (fun ys => ternaryCalibrationError z (listToTernary T ys)))

theorem square_noise_mass_cubes {T : ℕ} (b : ℕ) (hb : 1 ≤ b)
    (hcap : b*b*b^6 ≤ T) (z : TernaryFractional T) :
    (∑ j : Fin (b*b), (averagedNoiseMass b hb z j)^3 / blockNormalizer b) ≤
      4 * averagedNoiseCost b hb z := by
  let Q := squareLatentSchedule b hb
  let d := blockNormalizer b
  have hL : (0 : ℝ) < ((b^6 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (Nat.succ_le_iff.mp hb)
  have hd : 0 < d := by dsimp [d,blockNormalizer]; positivity
  let M := fun (j : Fin (b*b)) rows => squareNoiseCellMass z (scheduleProjection rows) j
  have hpoint (j : Fin (b*b)) : (Q.avg (M j))^3 / d ≤ Q.avg (fun rows => (M j rows)^3 / d) := by
    calc
      _ ≤ (Q.avg (fun rows => (M j rows)^3)) / d :=
        div_le_div_of_nonneg_right (lottery_Jensen_cube Q (M j)
          (fun rows => squareNoiseCellMass_nonneg z (scheduleProjection rows) j)) hd.le
      _ = _ := by
        simp_rw [div_eq_mul_inv, mul_comm _ d⁻¹]
        rw [avg_mul]
  change (∑ j : Fin (b*b), (Q.avg (M j))^3/d) ≤ 4 * averagedNoiseCost b hb z
  calc
    _ ≤ (∑ j : Fin (b*b), Q.avg (fun rows => (M j rows)^3/d)) := sum_le_sum (fun j _ => hpoint j)
    _ = Q.avg (fun rows => ∑ j : Fin (b*b), (M j rows)^3/d) := (avg_finset _ _ _).symm
    _ ≤ _ := by
      unfold averagedNoiseCost
      rw [← avg_mul]
      apply avg_mono_leaves
      apply allLeaves_mono _ _ (latent_active_cells_bound b hb)
      intro rows hr
      exact fixed_schedule_noise_mass_cubes hb z (scheduleProjection rows)
        ((Nat.mul_le_mul_right (b^6) hr).trans hcap)

private theorem finite_sum_cube_lower {I : Type} [Fintype I] [Nonempty I]
    (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) :
    (∑ i, m i)^3 ≤ (Fintype.card I : ℝ)^2 * ∑ i, (m i)^3 := by
  let N := (Fintype.card I : ℝ)
  let A := ∑ i, m i
  let mean := A / N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hA : 0 ≤ A := sum_nonneg (fun i _ => hm i)
  have hμ : 0 ≤ mean := div_nonneg hA hN.le
  have he : N*mean = A := by dsimp [mean]; field_simp
  have hs (i : I) : mean^3 + 3*mean^2*(m i-mean) ≤ (m i)^3 := by
    have h := mul_nonneg (sq_nonneg (m i - mean)) (show 0 ≤ m i + 2*mean by linarith [hm i])
    nlinarith only [h]
  have hSum := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) => hs i)
  have hCalc : (∑ i,  (mean^3 + 3*mean^2*(m i-mean))) = N*mean^3 := by
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const]
    simp only [card_univ, nsmul_eq_mul]
    change N*mean^3 + 3*mean^2*(A-N*mean) = N*mean^3
    rw [he, sub_self,mul_zero,add_zero]
  rw [hCalc] at hSum
  change A^3 ≤ N^2 * ∑ i, (m i)^3
  rw [← he]
  calc
    _ = N^2 * (N*mean^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (sq_nonneg N)

theorem square_noise_case_gain {T : ℕ} (b : ℕ) (hb : 1 ≤ b)
    (hcap : b*b*b^6 ≤ T) (z : TernaryFractional T)
    (hMass : (b : ℝ)^8 / 8 ≤ ∑ j : Fin (b*b), averagedNoiseMass b hb z j) :
    (b : ℝ)^5 / 8192 ≤ averagedNoiseCost b hb z := by
  let x := (b : ℝ)
  let C := averagedNoiseCost b hb z
  let M := averagedNoiseMass b hb z
  let d := blockNormalizer b
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (Nat.succ_le_iff.mp hb)
  have hL : (0 : ℝ) < ((b^6 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (Nat.succ_le_iff.mp hb)
  have hd : 0 < d := by dsimp [d,blockNormalizer]; positivity
  have hC : 0 ≤ C := le_avg _ (fun _ => le_avg _ (fun _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))))
  have hn : 0 < b*b := Nat.mul_pos (Nat.succ_le_iff.mp hb) (Nat.succ_le_iff.mp hb)
  letI : Nonempty (Fin (b*b)) := ⟨⟨0,hn⟩⟩
  have hJ := finite_sum_cube_lower M (fun j => le_avg _ (fun rows =>
    squareNoiseCellMass_nonneg z (scheduleProjection rows) j))
  rw [Fintype.card_fin, Nat.cast_mul] at hJ
  have h3 := (pow_le_pow_left₀ (show 0 ≤ x^8/8 by positivity) hMass 3).trans hJ
  have hh := square_noise_mass_cubes b hb hcap z
  simp only [← sum_div] at hh
  have hS : (∑ j : Fin (b*b), (M j)^3) ≤ 4*C*d := (div_le_iff₀ hd).mp hh
  have hdB : d ≤ 4*x^15 := by
    dsimp [d,blockNormalizer,x]
    rw [Nat.cast_pow, show (b:ℝ)^(6:ℕ) = ((b:ℝ)^3)^2 by ring, Real.sqrt_sq (by positivity)]
    have hs : √(3:ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    calc
      _ = 2 * √(3:ℝ) * (b:ℝ)^15 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hm := h3.trans (mul_le_mul_of_nonneg_left hS (sq_nonneg ((b:ℝ)*b)))
  have hu := mul_le_mul_of_nonneg_left hdB (show 0 ≤ ((b:ℝ)*b)^2 * (4*C) by positivity)
  have hfinal : (x^5/8192) * (16*x^19) ≤ C*(16*x^19) := by
    calc
      _ = (x^8/8)^3 := by ring
      _ ≤ ((b:ℝ)*b)^2 * (4*C*d) := hm
      _ = (((b:ℝ)*b)^2 * (4*C))*d := by ring
      _ ≤ (((b:ℝ)*b)^2 * (4*C))*(4*x^15) := hu
      _ = _ := by dsimp [x]; ring
  exact le_of_mul_le_mul_right hfinal (by positivity)

private theorem ternary_error_nonnegative {T : ℕ} (z : TernaryFractional T) (y : TernarySeq T) :
    0 ≤ ternaryCalibrationError z y := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))

private theorem sweep_noise_identification {T b : ℕ} (z : TernaryFractional T)
    (cells : List (Fin (b*b))) :
    (sweepTrials T b cells .noise).avg (ternaryCalibrationError z) =
      (noiseList T b cells).avg (fun ys => ternaryCalibrationError z (listToTernary T ys)) := by
  unfold sweepTrials noiseList
  rw [avg_map]
  rfl

theorem square_law_dominates_noise {T : ℕ} (hT : 1 ≤ T) (z : TernaryFractional T)
    (hb : 1 ≤ squareSide T) :
    averagedNoiseCost (squareSide T) hb z / 2 ≤
      (squareSweepLaw T hT).ev (ternaryCalibrationError z) := by
  rw [← square_joint_law_projection]
  unfold averagedNoiseCost squareSweepJoint
  simp only [avg_bind, avg_map]
  rw [div_eq_mul_inv, mul_comm _ (2:ℝ)⁻¹, ← avg_mul]
  apply avg_mono
  intro rows
  rw [← sweep_noise_identification]
  let f := fun p => (sweepTrials T (squareSide T) (scheduleProjection rows) p).avg
    (ternaryCalibrationError z)
  change (2:ℝ)⁻¹ * f .noise ≤ sweepPadding.avg f
  have hp : 0 ≤ f .driftPlus := le_avg _ (ternary_error_nonnegative z)
  have hm : 0 ≤ f .driftMinus := le_avg _ (ternary_error_nonnegative z)
  simp only [sweepPadding, coinHalf, mixProbability, Lottery.avg]
  linarith

theorem square_law_noise_case {T : ℕ} (hT : 1 ≤ T) (z : TernaryFractional T)
    (hb : 1 ≤ squareSide T)
    (hMass : (squareSide T : ℝ)^8 / 8 ≤
      ∑ j : Fin (squareSide T * squareSide T), averagedNoiseMass (squareSide T) hb z j) :
    (2 : ℝ) ^ (-(19 : ℤ)) * (T : ℝ) ^ ((5 : ℝ) / 8) ≤
      (squareSweepLaw T hT).ev (ternaryCalibrationError z) := by
  have hcap : squareSide T * squareSide T * squareSide T ^ 6 ≤ T := by
    simpa [pow_two] using active_length_le_T T
  have h := square_noise_case_gain (squareSide T) hb hcap z hMass
  have hh := square_law_dominates_noise hT z hb
  exact (square_five_eighths_constant T hT).trans (by linarith)

private theorem repeat_cells_length {α : Type} (L : ℕ) (xs : List α) :
    (xs.flatMap (List.replicate L)).length = xs.length * L := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem active_label_at_cell_round {T b : ℕ}
    (cells : List (Fin (b*b))) (j : Fin (b*b)) (t : Fin T)
    (ht : t ∈ cellBlock T b cells j) :
    (cells.flatMap (List.replicate (b^6)))[t.val]? = some j := by
  classical
  have hj : j ∈ cells := by
    by_contra hn
    simp [cellBlock, hn] at ht
  let idx := cells.idxOf j
  let L := b^6
  let start := idx*L
  have hidx : idx < cells.length := List.idxOf_lt_length_iff.mpr hj
  have htake : (cells.take idx).length = idx := List.length_take_of_le hidx.le
  have hd : cells.drop idx = j :: cells.drop (idx+1) := by
    rw [List.drop_eq_getElem_cons hidx]
    have he : cells[idx] = j := List.getElem_idxOf hidx
    rw [he]
  have hl : ((cells.take idx).flatMap (List.replicate L)).length = start := by
    rw [repeat_cells_length, htake]
  have hlabels : cells.flatMap (List.replicate L) =
      (cells.take idx).flatMap (List.replicate L) ++ List.replicate L j ++
        (cells.drop (idx+1)).flatMap (List.replicate L) := by
    calc
      _ = ((cells.take idx) ++ cells.drop idx).flatMap (List.replicate L) :=
        congrArg (List.flatMap (List.replicate L)) (List.take_append_drop idx cells).symm
      _ = _ := by rw [hd]; simp [List.append_assoc]
  change t ∈ (((List.finRange T).drop start).take (if j ∈ cells then L else 0)) at ht
  rw [if_pos hj] at ht
  obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.mp ht
  have hiL : i < L := by
    rw [List.length_take] at hi
    exact hi.trans_le (min_le_left _ _)
  have hval : t.val = start+i := by
    rw [← hti]
    simp [List.getElem_take,List.getElem_drop]
  change (cells.flatMap (List.replicate L))[t.val]? = _
  rw [hlabels, List.append_assoc, List.getElem?_append_right (by omega), hl, hval]
  rw [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa)]
  have hir : i < (List.replicate L j).length := by simpa using hiL
  rw [List.getElem?_eq_getElem hir]
  simp

theorem actual_cell_block_trial {T b : ℕ} (cells : List (Fin (b*b))) (j : Fin (b*b))
    (t : Fin T) (h : t ∈ cellBlock T b cells j) (pad : SweepPadding) :
    roundTrial cells pad t = cellTrial j := by
  unfold roundTrial
  rw [active_label_at_cell_round cells j t h]

theorem cellMean_strictMono {n : ℕ} : StrictMono (@cellMean n) := by
  intro i j hij
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have he : (i.val : ℝ) < j.val := by exact_mod_cast hij
  unfold cellMean
  apply add_lt_add_left
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private theorem traverse_flatMap_average {α β γ : Type} (F : β → Lottery γ)
    (g : α → List β) (xs : List α) (k : List γ → ℝ) :
    (lotteryTraverse F (xs.flatMap g)).avg k =
      (lotteryTraverse (fun x => lotteryTraverse F (g x)) xs).avg (fun l => k l.flatten) := by
  induction xs generalizing k with
  | nil => simp [lotteryTraverse,Lottery.avg]
  | cons x xs ih =>
    simp only [List.flatMap_cons, traverse_append_average, lotteryTraverse, avg_bind, avg_map,
      List.flatten_cons]
    congr 1
    funext ys
    exact ih (fun ws => k (ys++ws))

def cellBlockObservation {b : ℕ} (j : Fin (b*b)) : Lottery (Fin (b*b) × List (Fin 3)) :=
  (lotteryTraverse (fun _ : Unit => cellTrial j) (List.replicate (b^6) ())).map (fun ys => (j,ys))

def rowBlockObservation (b : ℕ) (p : Price) (r : Fin b) :
    Lottery (Fin b × List ((Fin (b*b) × List (Fin 3)) × Bool)) :=
  (observeStop p cellBlockObservation (rowCells b r)).map (fun row => (r,row))

def onlineBlockDeck (b : ℕ) (hb : 1 ≤ b) :
    Lottery (List ((Fin b × List ((Fin (b*b) × List (Fin 3)) × Bool)) × Bool)) :=
  observeStop (visitProbability b hb) (rowBlockObservation b (visitProbability b hb)) (List.finRange b)

private theorem predictableSum_scale_signal {β : Type} (A : List β → ℝ) (X : β → ℝ)
    (c : ℝ) (ys : List β) :
    predictableSum A (fun y => c * X y) ys = c * predictableSum A X ys := by
  induction ys generalizing A with
  | nil => simp [predictableSum]
  | cons y ys ih => simp only [predictableSum, ih]; ring

def signedBalance {T : ℕ} (z : TernaryFractional T) (p : Simplex3) (d : ℝ) (ys : List (Fin 3)) : ℝ :=
  predictableSum (massOnHistory z p) (firstSignal (p.val 0) d) ys

theorem signed_balance_terminal_eq {T : ℕ} (z : TernaryFractional T) (p : Simplex3) (d : ℝ)
    (ys : List (Fin 3)) (hy : ys.length = T) :
    signedBalance z p d ys = d * ternaryBucket z (listToTernary T ys) p 0 := by
  rw [list_bucket_representation z p ys hy]
  exact predictableSum_scale_signal (massOnHistory z p) _ d ys

def driftKernel {T b : ℕ} (cells : List (Fin (b*b))) (plus : Bool) (t : Fin T) : Lottery (Fin 3) :=
  roundTrial cells (if plus then .driftPlus else .driftMinus) t

def driftEndpoint {T b : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (cells : List (Fin (b*b))) (plus : Bool) (rounds : List (Fin T)) : ℝ :=
  (lotteryTraverse (driftKernel cells plus) rounds).avg (fun ys =>
    max (signedBalance z p (if plus then 1 else -1) ys) 0)

theorem drift_endpoint_monotone_suffix {T b : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (cells : List (Fin (b*b))) (plus : Bool) (lead trail : List (Fin T))
    (hs : ∀ t ∈ trail, ∀ j,
      (cells.flatMap (List.replicate (b ^ 6)))[t.val]? = some j →
      0 ≤ (if plus then 1 else -1) * (cellMean (b*b) j - p.val 0)) :
    driftEndpoint z p cells plus lead ≤ driftEndpoint z p cells plus (lead ++ trail) := by
  unfold driftEndpoint
  rw [traverse_append_average]
  apply avg_mono
  intro hist
  have h := protected_drift_suffix T b cells plus trail p
    (signedBalance z p (if plus then 1 else -1) hist)
    (fun more => massOnHistory z p (hist++more))
    (fun more => massOnHistory_nonnegative z p _) hs
  simpa only [signedBalance, predictableSum_append, driftKernel] using h

theorem drift_endpoint_at_terminal_bound {T b : ℕ} (z : TernaryFractional T)
    (cells : List (Fin (b*b))) (plus : Bool) :
    (∑ p ∈ z.support, driftEndpoint z p cells plus (List.finRange T)) ≤
      (sweepTrials T b cells (if plus then .driftPlus else .driftMinus)).avg
        (ternaryCalibrationError z) := by
  let Q := lotteryTraverse (driftKernel (T:=T) cells plus) (List.finRange T)
  have hlen : allLeaves (fun ys => ys.length = T) Q := by
    simpa [Q] using traverse_length_leaves (driftKernel (T:=T) cells plus) (List.finRange T)
  unfold driftEndpoint
  rw [← avg_finset]
  unfold sweepTrials
  rw [avg_map]
  change Q.avg _ ≤ Q.avg _
  apply avg_mono_leaves
  apply allLeaves_mono _ _ hlen
  intro ys hys
  apply sum_le_sum
  intro p _
  rw [signed_balance_terminal_eq z p _ ys hys]
  have hp : max ((if plus then (1:ℝ) else -1) * ternaryBucket z (listToTernary T ys) p 0) 0 ≤
      |ternaryBucket z (listToTernary T ys) p 0| := by
    apply max_le
    · cases plus
      · simpa using neg_le_abs (ternaryBucket z (listToTernary T ys) p 0)
      · simpa using le_abs_self (ternaryBucket z (listToTernary T ys) p 0)
    · exact abs_nonneg _
  exact hp.trans (single_le_sum
    (f:=fun k : Fin 3 => |ternaryBucket z (listToTernary T ys) p k|)
    (fun k _ => abs_nonneg _) (mem_univ (0 : Fin 3)))

theorem joint_visited_active_capacity {T : ℕ} (_hT : 1 ≤ T) (hb : 1 ≤ squareSide T) :
    allLeaves (fun rows => ((scheduleProjection rows).flatMap
      (List.replicate (squareSide T ^ 6))).length ≤ T)
      (squareLatentSchedule (squareSide T) hb) := by
  apply allLeaves_mono _ _ (latent_active_cells_bound (squareSide T) hb)
  intro rows h
  rw [repeat_cells_length]
  have hh := Nat.mul_le_mul_right (squareSide T ^ 6) h
  exact hh.trans (by simpa [pow_two] using active_length_le_T T)

private theorem traverse_avg_kernel_congr {α β : Type} (F G : α → Lottery β)
    (h : ∀ x f, (F x).avg f = (G x).avg f) (xs : List α) (k : List β → ℝ) :
    (lotteryTraverse F xs).avg k = (lotteryTraverse G xs).avg k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [lotteryTraverse, avg_bind, avg_map]
    rw [h x]
    congr 1
    funext y
    exact ih (fun l => k (y::l))

private theorem traverse_two_stage {α β γ : Type} (F : α → Lottery β) (G : β → Lottery γ)
    (xs : List α) (k : List γ → ℝ) :
    (lotteryTraverse (fun x => lotteryBind (F x) G) xs).avg k =
      (lotteryTraverse F xs).avg (fun ys => (lotteryTraverse G ys).avg k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [lotteryTraverse, avg_bind, avg_map]
    congr 1
    funext y
    simp_rw [ih]
    exact avg_commute _ _ _

abbrev ObservedCell (b : ℕ) := (Fin (b*b) × List (Fin 3)) × Bool
abbrev ObservedRow (b : ℕ) := (Fin b × List (ObservedCell b)) × Bool

def sampleVisitedRow {b : ℕ} (r : VisitedRow b) : Lottery (ObservedRow b) :=
  (lotteryTraverse (fun c => (cellBlockObservation c.1).map (fun v => (v,c.2))) r.cells).map
    (fun cs => ((r.row,cs),r.outerStop))

/-- Sampling each visited block before its coin, or sampling the latent
schedule first and observing its visited blocks, has exactly the same joint
expectation for every function of the labeled blocks and marks. -/
theorem online_deck_schedule_first (b : ℕ) (hb : 1 ≤ b) (k : List (ObservedRow b) → ℝ) :
    (onlineBlockDeck b hb).avg k =
      (squareLatentSchedule b hb).avg (fun rows => (lotteryTraverse sampleVisitedRow rows).avg k) := by
  let p := visitProbability b hb
  let F := fun r : Fin b × Bool => (stopTrace p (rowCells b r.1)).map
    (fun cs => (⟨r.1,r.2,cs⟩ : VisitedRow b))
  let G := fun r : Fin b × Bool => (rowBlockObservation b p r.1).map (fun v => (v,r.2))
  have hFG (r : Fin b × Bool) (f : ObservedRow b → ℝ) :
      (G r).avg f = (lotteryBind (F r) sampleVisitedRow).avg f := by
    unfold G F rowBlockObservation sampleVisitedRow
    simp only [avg_map, avg_bind]
    exact observeStop_reorder p cellBlockObservation (rowCells b r.1) _
  unfold onlineBlockDeck
  rw [observeStop_reorder]
  change _ = (squareLatentSchedule b hb).avg _
  rw [show squareLatentSchedule b hb =
    lotteryBind (stopTrace p (List.finRange b)) (lotteryTraverse F) from rfl, avg_bind]
  congr 1
  funext ts
  exact (traverse_avg_kernel_congr G (fun r => lotteryBind (F r) sampleVisitedRow) hFG ts k).trans
    (traverse_two_stage F sampleVisitedRow ts k)

private theorem cell_observation_projection {b : ℕ} (c : Fin (b*b) × Bool)
    (f : List (Fin 3) → ℝ) :
    ((cellBlockObservation c.1).map (fun v => (v,c.2))).avg (fun a => f a.1.2) =
      (lotteryTraverse cellTrial (List.replicate (b^6) c.1)).avg f := by
  unfold cellBlockObservation
  simp only [avg_map]
  rw [traverse_head_projection cellTrial (fun _ : Unit => c.1)]
  simp

def rowRawOutcomes {b : ℕ} (r : ObservedRow b) : List (Fin 3) :=
  (r.1.2.map (fun c => c.1.2)).flatten

def deckRawOutcomes {b : ℕ} (rows : List (ObservedRow b)) : List (Fin 3) :=
  (rows.map rowRawOutcomes).flatten

def rowActiveLabels {b : ℕ} (r : VisitedRow b) : List (Fin (b*b)) :=
  (r.cells.map Prod.fst).flatMap (List.replicate (b^6))

theorem row_observation_projection {b : ℕ} (r : VisitedRow b) (f : List (Fin 3) → ℝ) :
    (sampleVisitedRow r).avg (fun v => f (rowRawOutcomes v)) =
      (lotteryTraverse cellTrial (rowActiveLabels r)).avg f := by
  unfold sampleVisitedRow
  simp only [avg_map, rowRawOutcomes]
  rw [traverse_projection _ _ (fun v : ObservedCell b => v.1.2) cell_observation_projection
    r.cells (fun l => f l.flatten)]
  rw [traverse_head_projection (fun j => lotteryTraverse cellTrial (List.replicate (b^6) j)) Prod.fst]
  exact (traverse_flatMap_average cellTrial (List.replicate (b^6)) (r.cells.map Prod.fst) f).symm

private theorem activeLabels_flatten {b : ℕ} (rows : List (VisitedRow b)) :
    rows.flatMap rowActiveLabels =
      (scheduleProjection rows).flatMap (List.replicate (b^6)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, scheduleProjection, List.map_cons, List.flatten_cons,
      List.flatMap_append] at *
    rw [ih]
    rfl

theorem deck_observation_projection {b : ℕ} (rows : List (VisitedRow b)) (f : List (Fin 3) → ℝ) :
    (lotteryTraverse sampleVisitedRow rows).avg (fun us => f (deckRawOutcomes us)) =
      (lotteryTraverse cellTrial ((scheduleProjection rows).flatMap (List.replicate (b^6)))).avg f := by
  unfold deckRawOutcomes
  rw [traverse_projection _ _ rowRawOutcomes row_observation_projection rows (fun l => f l.flatten)]
  rw [← traverse_flatMap_average, activeLabels_flatten]

theorem online_deck_active_outcomes (b : ℕ) (hb : 1 ≤ b) (f : List (Fin 3) → ℝ) :
    (onlineBlockDeck b hb).avg (fun rs => f (deckRawOutcomes rs)) =
    (squareLatentSchedule b hb).avg (fun rows =>
      (lotteryTraverse cellTrial ((scheduleProjection rows).flatMap (List.replicate (b^6)))).avg f) := by
  rw [online_deck_schedule_first]
  simp_rw [deck_observation_projection]

private theorem trial_label_word {α : Type} (active : List α) (T : ℕ)
    (h : active.length ≤ T) :
    (List.finRange T).map (fun t => active[t.val]?) =
      active.map some ++ List.replicate (T - active.length) none := by
  apply List.ext_getElem
  · simp; omega
  · intro i ha hb
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_mk]
    change active[i]? = _
    by_cases hi : i < active.length
    · rw [List.getElem?_eq_getElem hi, List.getElem_append_left (by simpa)]
      simp
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi), List.getElem_append_right (by simpa using Nat.le_of_not_gt hi)]
      simp

def paddingTrial : SweepPadding → Lottery (Fin 3)
  | .driftPlus => .pure 0
  | .driftMinus => .pure 1
  | .noise => noiseTrial

def labeledTrial {b : ℕ} (p : SweepPadding) : Option (Fin (b*b)) → Lottery (Fin 3)
  | some j => cellTrial j
  | none => paddingTrial p

private theorem active_word_padding_average (T b : ℕ) (cells : List (Fin (b*b))) (p : SweepPadding)
    (hc : (cells.flatMap (List.replicate (b^6))).length ≤ T) (f : TernarySeq T → ℝ) :
    (sweepTrials T b cells p).avg f =
      (lotteryTraverse cellTrial (cells.flatMap (List.replicate (b^6)))).avg (fun ys =>
        (lotteryTraverse (fun _ : Unit => paddingTrial p) (List.replicate (T - ys.length) ())).avg
          (fun tail => f (listToTernary T (ys++tail)))) := by
  let w := cells.flatMap (List.replicate (b^6))
  unfold sweepTrials
  rw [avg_map]
  have e (t : Fin T) : roundTrial cells p t = labeledTrial p (w[t.val]?) := by
    unfold roundTrial labeledTrial w
    split <;> rfl
  change (lotteryTraverse (roundTrial cells p) (List.finRange T)).avg
      (fun ys => f (listToTernary T ys)) = _
  rw [show (roundTrial cells p : Fin T → Lottery (Fin 3)) =
    (fun t => labeledTrial p (w[t.val]?)) from funext e]
  rw [traverse_head_projection (labeledTrial p), trial_label_word w T hc, traverse_append_average]
  rw [← traverse_head_projection (labeledTrial p) some]
  rw [show List.replicate (T-w.length) (none : Option (Fin (b*b))) =
      (List.replicate (T-w.length) ()).map (fun _ => none) by simp]
  simp_rw [← traverse_head_projection (labeledTrial p) (fun _ : Unit => none)]
  change (lotteryTraverse cellTrial w).avg (fun ys =>
    (lotteryTraverse (fun _ : Unit => paddingTrial p) (List.replicate (T-w.length) ())).avg
      (fun tail => f (listToTernary T (ys++tail)))) = _
  apply avg_congr_leaves
  apply allLeaves_mono _ _ (traverse_length_leaves cellTrial w)
  intro ys hy
  rw [hy]

theorem online_deck_full_word (T : ℕ) (hT : 1 ≤ T) (hb : 1 ≤ squareSide T) (f : TernarySeq T → ℝ) :
    (squareSweepLaw T hT).ev f =
    (onlineBlockDeck (squareSide T) hb).avg (fun rows =>
      sweepPadding.avg (fun p =>
        (lotteryTraverse (fun _ : Unit => paddingTrial p)
          (List.replicate (T - (deckRawOutcomes rows).length) ())).avg
          (fun tail => f (listToTernary T (deckRawOutcomes rows ++ tail))))) := by
  rw [← square_joint_law_projection]
  unfold squareSweepJoint
  simp only [avg_bind, avg_map]
  rw [online_deck_active_outcomes (squareSide T) hb (fun ys =>
    sweepPadding.avg (fun p =>
      (lotteryTraverse (fun _ : Unit => paddingTrial p)
        (List.replicate (T - ys.length) ())).avg
        (fun tail => f (listToTernary T (ys ++ tail)))))]
  apply avg_congr_leaves
  apply allLeaves_mono _ _ (joint_visited_active_capacity hT hb)
  intro rows hr
  rw [avg_commute]
  congr 1
  funext p
  exact active_word_padding_average T (squareSide T) (scheduleProjection rows) p hr f

abbrev RowPayload (b : ℕ) := Fin b × List (ObservedCell b)
abbrev CellPayload (b : ℕ) := Fin (b*b) × List (Fin 3)
abbrev PredictableBlockReward (b : ℕ) :=
  List (RowPayload b) → Fin b → List (CellPayload b) → CellPayload b → ℝ

def nestedPayoff {b : ℕ} (U : PredictableBlockReward b) (inner : Bool → ℝ) (outer : Bool → ℝ) :
    List (ObservedRow b) → ℝ
  | [] => 0
  | (v,o) :: tail =>
    outer o * traceScore (U [] v.1) inner v.2 +
      nestedPayoff (fun h => U (v::h)) inner outer tail

private theorem nestedPayoff_as_outer_trace {b : ℕ} (U : PredictableBlockReward b)
    (inner outer : Bool → ℝ) (rs : List (ObservedRow b)) :
    nestedPayoff U inner outer rs =
      traceScore (fun past v => traceScore (U past v.1) inner v.2) outer rs := by
  induction rs generalizing U with
  | nil => rfl
  | cons v rs ih =>
    rcases v with ⟨v,m⟩
    simp only [nestedPayoff, traceScore, ih]

theorem outer_coin_expected_selection (b : ℕ) (hb : 1 ≤ b) (U : PredictableBlockReward b) :
    (onlineBlockDeck b hb).avg (nestedPayoff U (fun _ => 1) (fun x => if x then 1 else 0)) =
      (visitProbability b hb).val * (onlineBlockDeck b hb).avg
        (nestedPayoff U (fun _ => 1) (fun _ => 1)) := by
  have he (w : Bool → ℝ) : nestedPayoff U (fun _ => 1) w =
      traceScore (fun past v => traceScore (U past v.1) (fun _ => 1) v.2) w :=
    funext (nestedPayoff_as_outer_trace U _ w)
  rw [he,he]
  exact randomized_guard_selection _ _ _ _

private theorem inner_coin_expected_selection_general (b : ℕ) (p : Price)
    (xs : List (Fin b)) (U : PredictableBlockReward b) :
    (observeStop p (rowBlockObservation b p) xs).avg
        (nestedPayoff U (fun x => if x then 1 else 0) (fun _ => 1)) =
      p.val * (observeStop p (rowBlockObservation b p) xs).avg
        (nestedPayoff U (fun _ => 1) (fun _ => 1)) := by
  induction xs generalizing U with
  | nil => simp [observeStop,Lottery.avg,nestedPayoff]
  | cons r rs ih =>
    let Q := rowBlockObservation b p r
    let W := fun F : List (ObservedRow b) → ℝ => (observeStop p (rowBlockObservation b p) rs).avg F
    let v := fun i : Bool → ℝ => fun y : RowPayload b => traceScore (U [] y.1) i y.2
    let iFirst := fun x : Bool => if x then (1:ℝ) else 0
    let iAll := fun _ : Bool => (1:ℝ)
    have hHead : Q.avg (v iFirst) = p.val * Q.avg (v iAll) := by
      dsimp [Q,v]
      unfold rowBlockObservation
      simp only [avg_map]
      exact randomized_guard_selection p cellBlockObservation (rowCells b r) (U [] r)
    have hTail (y : RowPayload b) :
      W (nestedPayoff (fun h => U (y::h)) iFirst iAll) =
        p.val * W (nestedPayoff (fun h => U (y::h)) iAll iAll) := ih _
    simp only [observeStop, avg_bind, Lottery.avg, avg_map, nestedPayoff, one_mul, add_zero, avg_add, avg_const]
    change Q.avg (fun y => (1-p.val)* (v iFirst y + W (nestedPayoff (fun h => U (y :: h)) iFirst iAll))) +
        Q.avg (fun y => p.val * v iFirst y) =
      p.val * (Q.avg (fun y => (1-p.val)*(v iAll y + W (nestedPayoff (fun h => U (y :: h)) iAll iAll))) +
        Q.avg (fun y => p.val*v iAll y))
    simp only [avg_mul, avg_add, hHead, hTail]
    ring

theorem inner_coin_expected_selection (b : ℕ) (hb : 1 ≤ b) (U : PredictableBlockReward b) :
    (onlineBlockDeck b hb).avg (nestedPayoff U (fun x => if x then 1 else 0) (fun _ => 1)) =
      (visitProbability b hb).val * (onlineBlockDeck b hb).avg
        (nestedPayoff U (fun _ => 1) (fun _ => 1)) :=
  inner_coin_expected_selection_general b _ _ _

def blockPast {b : ℕ} (rows : List (RowPayload b)) (cs : List (CellPayload b)) :
    List (Fin 3) :=
  (rows.flatMap (fun row => row.2.flatMap (fun c => c.1.2))) ++ cs.flatMap Prod.snd

def driftStep {T b : ℕ} (z : TernaryFractional T) (p : Simplex3) (plus : Bool) :
    PredictableBlockReward b := fun rows _ cs cell =>
  let before := blockPast rows cs
  let d : ℝ := if plus then 1 else -1
  if decide (p.val 0 ≤ cellMean (b*b) cell.1) = plus then
    max (signedBalance z p d (before ++ cell.2)) 0 - max (signedBalance z p d before) 0
  else 0

theorem square_positive_drift_guard_identity {T b : ℕ} (hb : 1 ≤ b)
    (z : TernaryFractional T) (p : Simplex3) :
    (onlineBlockDeck b hb).avg (nestedPayoff (driftStep (b:=b) z p true)
      (fun x => if x then 1 else 0) (fun _ => 1)) =
      (1/(b : ℝ)) * (onlineBlockDeck b hb).avg
        (nestedPayoff (driftStep (b:=b) z p true) (fun _ => 1) (fun _ => 1)) :=
  inner_coin_expected_selection b hb _

theorem square_negative_drift_guard_identity {T b : ℕ} (hb : 1 ≤ b)
    (z : TernaryFractional T) (p : Simplex3) :
    (onlineBlockDeck b hb).avg (nestedPayoff (driftStep (b:=b) z p false)
      (fun _ => 1) (fun x => if x then 1 else 0)) =
      (1/(b : ℝ)) * (onlineBlockDeck b hb).avg
        (nestedPayoff (driftStep (b:=b) z p false) (fun _ => 1) (fun _ => 1)) :=
  outer_coin_expected_selection b hb _

theorem fixed_cell_signed_drift_expectation {T b : ℕ} (z : TernaryFractional T)
    (p : Simplex3) (j : Fin (b*b)) (hist : List (Fin 3)) (rounds : ℕ) (d : ℝ) :
    (lotteryTraverse (fun _ : Unit => cellTrial j) (List.replicate rounds ())).avg
      (fun ys => signedBalance z p d (hist++ys) - signedBalance z p d hist) =
    (d*(cellMean (b*b) j-p.val 0)) *
      (lotteryTraverse (fun _ : Unit => cellTrial j) (List.replicate rounds ())).avg
        (predictableSum (fun hs => massOnHistory z p (hist++hs)) (fun _ => 1)) := by
  let c := d*(cellMean (b*b) j-p.val 0)
  let Q := lotteryTraverse (fun _ : Unit => cellTrial j) (List.replicate rounds ())
  let A := fun hs => massOnHistory z p (hist++hs)
  let X := firstSignal (p.val 0) d
  have hc : (cellTrial j).avg (fun y => X y - c) = 0 := by
    rw [show (fun y => X y - c) = (fun y => X y + -c) by funext y; ring, avg_add, avg_const]
    rw [active_first_signal_mean]
    ring
  have hzero := traverse_centered_predictable (fun _ : Unit => cellTrial j)
    (fun y => X y-c) (List.replicate rounds ()) A (fun _ _ => hc)
  simp only [signedBalance, predictableSum_append, add_sub_cancel_left]
  change Q.avg (predictableSum A X) = c * Q.avg (predictableSum A (fun _ => 1))
  have hx : X = (fun y => (X y-c)+c) := by funext y; ring
  have he (ys : List (Fin 3)) : predictableSum A X ys =
      predictableSum A (fun y => X y-c) ys + c * predictableSum A (fun _ => 1) ys := by
    conv_lhs => rw [hx]
    rw [predictableSum_add_signal, predictableSum_const_signal]
  rw [show predictableSum A X = (fun ys =>
      predictableSum A (fun y => X y-c) ys + c * predictableSum A (fun _ => 1) ys) from funext he,
    avg_add, avg_mul]
  exact add_eq_right.mpr hzero

private theorem traceScore_add {β : Type} (U V : List β → β → ℝ) (w : Bool → ℝ)
    (ts : List (β × Bool)) :
    traceScore (fun h y => U h y + V h y) w ts = traceScore U w ts + traceScore V w ts := by
  induction ts generalizing U V with
  | nil => simp [traceScore]
  | cons t ts ih =>
    rcases t with ⟨y,x⟩
    simp only [traceScore, ih]
    ring

private theorem traceScore_scale {β : Type} (U : List β → β → ℝ) (w : Bool → ℝ)
    (a : ℝ) (ts : List (β × Bool)) :
    traceScore (fun h y => a*U h y) w ts = a*traceScore U w ts := by
  induction ts generalizing U with
  | nil => simp [traceScore]
  | cons t ts ih =>
    rcases t with ⟨y,x⟩
    simp only [traceScore, ih]
    ring

private theorem nestedPayoff_add {b : ℕ} (U V : PredictableBlockReward b) (i o : Bool → ℝ)
    (rows : List (ObservedRow b)) :
    nestedPayoff (fun h r c a => U h r c a + V h r c a) i o rows =
      nestedPayoff U i o rows + nestedPayoff V i o rows := by
  induction rows generalizing U V with
  | nil => simp [nestedPayoff]
  | cons y ys ih =>
    rcases y with ⟨y,m⟩
    simp only [nestedPayoff, traceScore_add, ih]
    ring

private theorem nestedPayoff_scale {b : ℕ} (U : PredictableBlockReward b) (i o : Bool → ℝ)
    (a : ℝ) (rows : List (ObservedRow b)) :
    nestedPayoff (fun h r c x => a*U h r c x) i o rows = a*nestedPayoff U i o rows := by
  induction rows generalizing U with
  | nil => simp [nestedPayoff]
  | cons y ys ih =>
    rcases y with ⟨y,m⟩
    simp only [nestedPayoff, traceScore_scale, ih]
    ring

private theorem traceScore_telescope {α β : Type} (data : α → List β) (F : List β → ℝ)
    (initial : List β) (ts : List (α × Bool)) :
    traceScore (fun h y => F (initial ++ h.flatMap data ++ data y) - F (initial ++ h.flatMap data))
      (fun _ => 1) ts =
      F (initial ++ ts.flatMap (fun a => data a.1)) - F initial := by
  induction ts generalizing initial with
  | nil => simp [traceScore]
  | cons q qs ih =>
    rcases q with ⟨y,m⟩
    simp only [traceScore, one_mul, List.flatMap_nil, List.append_nil, List.flatMap_cons]
    have he := ih (initial ++ data y)
    simp only [List.append_assoc] at he ⊢
    rw [he]
    ring

def boardAbsChange {T b : ℕ} (z : TernaryFractional T) (p : Simplex3) :
    PredictableBlockReward b := fun rows _ prior cell =>
      |signedBalance z p 1 (blockPast rows prior ++ cell.2)| -
        |signedBalance z p 1 (blockPast rows prior)|

private theorem signedBalance_scale {T : ℕ} (z : TernaryFractional T)
    (p : Simplex3) (d : ℝ) (ys : List (Fin 3)) :
    signedBalance z p d ys = d * signedBalance z p 1 ys := by
  unfold signedBalance
  have hh : firstSignal (p.val 0) d = (fun y => d*firstSignal (p.val 0) 1 y) := by
    funext y; unfold firstSignal; ring
  rw [hh, predictableSum_scale_signal]

def driftSignedChange {T b : ℕ} (z : TernaryFractional T) (p : Simplex3) :
    PredictableBlockReward b := fun rows _ prior cell =>
      let d : ℝ := if p.val 0 ≤ cellMean (b*b) cell.1 then 1 else -1
      signedBalance z p d (blockPast rows prior ++ cell.2) -
        signedBalance z p d (blockPast rows prior)

theorem drift_step_partition {T b : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (rs : List (RowPayload b)) (r : Fin b) (cs : List (CellPayload b)) (c : CellPayload b) :
    driftStep z p true rs r cs c + driftStep z p false rs r cs c =
      (boardAbsChange z p rs r cs c + driftSignedChange z p rs r cs c) / 2 := by
  unfold driftStep boardAbsChange driftSignedChange
  by_cases h : p.val 0 ≤ cellMean (b*b) c.1
  · simp only [h, decide_true, if_true, Bool.true_eq_false, if_false, add_zero]
    rw [signedBalance_scale z p 1 (blockPast rs cs ++ c.2),
      signedBalance_scale z p 1 (blockPast rs cs), one_mul, one_mul]
    have he := first_coordinate_identity (signedBalance z p 1 (blockPast rs cs))
      (signedBalance z p 1 (blockPast rs cs ++ c.2)) 1 (.inl rfl)
    simp only [one_mul] at he
    linarith
  · simp only [h, decide_false, Bool.false_eq_true, if_false, if_true, zero_add]
    rw [signedBalance_scale z p (-1) (blockPast rs cs ++ c.2),
      signedBalance_scale z p (-1) (blockPast rs cs)]
    linarith [first_coordinate_identity (signedBalance z p 1 (blockPast rs cs))
      (signedBalance z p 1 (blockPast rs cs ++ c.2)) (-1) (.inr rfl)]

private theorem nestedPayoff_telescope {b : ℕ} (F : List (Fin 3) → ℝ)
    (initial : List (Fin 3)) (rows : List (ObservedRow b)) :
    nestedPayoff (fun h _ c x => F (initial ++ blockPast h c ++ x.2) -
        F (initial ++ blockPast h c)) (fun _ => 1) (fun _ => 1) rows =
      F (initial ++ deckRawOutcomes rows) - F initial := by
  induction rows generalizing initial with
  | nil => simp [nestedPayoff, deckRawOutcomes]
  | cons r rs ih =>
    rcases r with ⟨r,m⟩
    let ys := r.2.flatMap (fun c => c.1.2)
    have hrow :
      traceScore (fun c x => F (initial ++ blockPast [] c ++ x.2) -
          F (initial ++ blockPast [] c)) (fun _ => 1) r.2 =
        F (initial ++ ys) - F initial := by
      simpa [blockPast,ys] using traceScore_telescope (fun c : CellPayload b => c.2) F initial r.2
    simp only [nestedPayoff, one_mul]
    rw [hrow]
    have htail :
      nestedPayoff (fun h _ c x => F (initial ++ blockPast (r::h) c ++ x.2) -
        F (initial ++ blockPast (r::h) c)) (fun _ => 1) (fun _ => 1) rs =
      F (initial ++ ys ++ deckRawOutcomes rs) - F (initial ++ ys) := by
      simpa only [blockPast, List.flatMap_cons, List.append_assoc, ys] using ih (initial ++ ys)
    rw [htail]
    have he : deckRawOutcomes ((r,m)::rs) = ys ++ deckRawOutcomes rs := by
      simp only [deckRawOutcomes,List.map_cons,List.flatten_cons,rowRawOutcomes,ys]
      congr 1
    rw [he, ← List.append_assoc]
    ring

theorem board_abs_change_nonnegative {T b : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (rows : List (ObservedRow b)) :
    0 ≤ nestedPayoff (boardAbsChange z p) (fun _ => 1) (fun _ => 1) rows := by
  have h := nestedPayoff_telescope (fun ys => |signedBalance z p 1 ys|) [] rows
  simp only [List.nil_append, signedBalance, predictableSum, abs_zero, sub_zero] at h
  unfold boardAbsChange signedBalance
  rw [h]
  exact abs_nonneg _

theorem board_drift_steps_bound {T b : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (rows : List (ObservedRow b)) :
    nestedPayoff (driftSignedChange z p) (fun _ => 1) (fun _ => 1) rows / 2 ≤
      nestedPayoff (driftStep z p true) (fun _ => 1) (fun _ => 1) rows +
      nestedPayoff (driftStep z p false) (fun _ => 1) (fun _ => 1) rows := by
  rw [← nestedPayoff_add]
  have h : (fun rs r cs c => driftStep (b:=b) z p true rs r cs c +
      driftStep z p false rs r cs c) =
      (fun rs r cs c => (1/2:ℝ) * (boardAbsChange z p rs r cs c +
        driftSignedChange z p rs r cs c)) := by
    funext rs r cs c
    rw [drift_step_partition]
    ring
  rw [h, nestedPayoff_scale, nestedPayoff_add]
  linarith [board_abs_change_nonnegative z p rows]

private theorem observeStop_trace_expectation_congr {α β : Type} (p : Price)
    (F : α → Lottery β) (xs : List α) (U V : List β → β → ℝ)
    (h : ∀ (hist : List β) x, (F x).avg (U hist) = (F x).avg (V hist)) :
    (observeStop p F xs).avg (traceScore U (fun _ => 1)) =
      (observeStop p F xs).avg (traceScore V (fun _ => 1)) := by
  induction xs generalizing U V with
  | nil => rfl
  | cons x xs ih =>
    simp only [observeStop, avg_bind, Lottery.avg, avg_map, traceScore, one_mul,
      add_zero, avg_add, avg_const, avg_mul]
    have ht (y : β) :
      (observeStop p F xs).avg (traceScore (fun hs a => U (y::hs) a) (fun _ => 1)) =
        (observeStop p F xs).avg (traceScore (fun hs a => V (y::hs) a) (fun _ => 1)) :=
      ih _ _ (fun hist a => h (y::hist) a)
    simp_rw [ht]
    rw [h [] x]

theorem online_nested_expectation_congr (b : ℕ) (hb : 1 ≤ b)
    (U V : PredictableBlockReward b)
    (h : ∀ rs r cs j, (cellBlockObservation j).avg (U rs r cs) =
      (cellBlockObservation j).avg (V rs r cs)) :
    (onlineBlockDeck b hb).avg (nestedPayoff U (fun _ => 1) (fun _ => 1)) =
    (onlineBlockDeck b hb).avg (nestedPayoff V (fun _ => 1) (fun _ => 1)) := by
  unfold onlineBlockDeck
  let p := visitProbability b hb
  let lhs := fun past (v : RowPayload b) => traceScore (U past v.1) (fun _ => 1) v.2
  let rhs := fun past (v : RowPayload b) => traceScore (V past v.1) (fun _ => 1) v.2
  rw [show nestedPayoff U (fun _ => 1) (fun _ => 1) =
        traceScore lhs (fun _ => 1) from funext (nestedPayoff_as_outer_trace U _ _),
    show nestedPayoff V (fun _ => 1) (fun _ => 1) =
        traceScore rhs (fun _ => 1) from funext (nestedPayoff_as_outer_trace V _ _)]
  apply observeStop_trace_expectation_congr
  intro hst r
  unfold rowBlockObservation
  simp only [avg_map]
  exact observeStop_trace_expectation_congr p cellBlockObservation (rowCells b r)
    (U hst r) (V hst r) (fun c j => h hst r c j)

def driftDistanceMass {T b : ℕ} (z : TernaryFractional T) (p : Simplex3) :
    PredictableBlockReward b := fun rows _ prior cell =>
      |cellMean (b*b) cell.1 - p.val 0| *
        predictableSum (fun h => massOnHistory z p (blockPast rows prior ++ h))
          (fun _ => 1) cell.2

theorem active_signed_drift_equals_distance_mass {T b : ℕ} (hb : 1 ≤ b)
    (z : TernaryFractional T) (p : Simplex3) :
    (onlineBlockDeck b hb).avg (nestedPayoff (driftSignedChange z p) (fun _ => 1) (fun _ => 1)) =
      (onlineBlockDeck b hb).avg (nestedPayoff (driftDistanceMass z p) (fun _ => 1) (fun _ => 1)) := by
  apply online_nested_expectation_congr
  intro rs r cs j
  unfold cellBlockObservation
  simp only [avg_map, driftSignedChange, driftDistanceMass]
  let d : ℝ := if p.val 0 ≤ cellMean (b*b) j then 1 else -1
  have hd : d*(cellMean (b*b) j-p.val 0) = |cellMean (b*b) j-p.val 0| := by
    dsimp [d]
    split
    · rw [abs_of_nonneg (by linarith), one_mul]
    · rw [abs_of_nonpos (by linarith), neg_one_mul]
  rw [fixed_cell_signed_drift_expectation z p j (blockPast rs cs) (b^6) d, hd, ← avg_mul]

theorem online_selected_drift_distance_lower {T b : ℕ} (hb : 1 ≤ b)
    (z : TernaryFractional T) (p : Simplex3) :
    (1 / (2 * (b : ℝ))) *
        (onlineBlockDeck b hb).avg (nestedPayoff (driftDistanceMass z p) (fun _ => 1) (fun _ => 1)) ≤
      (onlineBlockDeck b hb).avg (nestedPayoff (driftStep z p true)
        (fun x => if x then 1 else 0) (fun _ => 1)) +
      (onlineBlockDeck b hb).avg (nestedPayoff (driftStep z p false)
        (fun _ => 1) (fun x => if x then 1 else 0)) := by
  have h :=
    avg_mono (onlineBlockDeck b hb) (board_drift_steps_bound z p)
  rw [avg_add] at h
  rw [show (fun rows => nestedPayoff (driftSignedChange (b:=b) z p) (fun _ => 1) (fun _ => 1) rows / 2) =
      (fun rows => (1/2:ℝ) * nestedPayoff (driftSignedChange z p) (fun _ => 1) (fun _ => 1) rows)
      by funext rows; ring, avg_mul, active_signed_drift_equals_distance_mass hb] at h
  rw [square_positive_drift_guard_identity hb, square_negative_drift_guard_identity hb]
  have hp : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left h hp
  convert hh using 1 <;> ring

def GuardPath {α : Type} (select : α → Bool) (safe : α → Prop) :
    Bool → List α → Prop
  | _, [] => True
  | seen, a::xs => (seen = true → safe a) ∧ GuardPath select safe (seen || select a) xs

theorem guardPath_from_pairwise {α : Type} (select : α → Bool) (safe : α → Prop)
    (xs : List α) (seen : Bool)
    (hpair : xs.Pairwise (fun a b => select a = true → safe b))
    (hbefore : seen = true → ∀ x ∈ xs, safe x) : GuardPath select safe seen xs := by
  induction xs generalizing seen with
  | nil => trivial
  | cons x xs ih =>
    have ha := List.pairwise_cons.mp hpair
    refine ⟨fun h => hbefore h x (by simp), ?_⟩
    refine ih (seen || select x) ha.2 ?_
    intro hs y hy
    cases h : seen
    · exact ha.1 y hy (by simpa [h] using hs)
    · exact hbefore h y (List.mem_cons.mpr (.inr hy))

def guardState {α β S : Type} (step : S → β → S) (st : S) : List (α × β) → S
  | [] => st
  | (_,y)::ys => guardState step (step st y) ys

def guardPayoff {α β S : Type} (select : α → Bool) (step : S → β → S) (B : S → ℝ)
    (st : S) : List (α × β) → ℝ
  | [] => 0
  | (a,y)::ys => (if select a then B (step st y) - B st else 0) +
      guardPayoff select step B (step st y) ys

theorem finite_guarded_process_bound {α β S : Type} (F : α → Lottery β)
    (select : α → Bool) (safe : α → Prop) (step : S → β → S) (B : S → ℝ)
    (hnonneg : ∀ s, 0 ≤ B s)
    (hmean : ∀ a, safe a → ∀ s, B s ≤ (F a).avg (fun y => B (step s y)))
    (xs : List α) (seen : Bool) (hs : GuardPath select safe seen xs) (s : S) :
    (lotteryTraverse (fun a => (F a).map (fun y => (a,y))) xs).avg
        (guardPayoff select step B s) ≤
      (lotteryTraverse (fun a => (F a).map (fun y => (a,y))) xs).avg
        (fun z => B (guardState step s z)) - (if seen then B s else 0) := by
  induction xs generalizing seen s with
  | nil =>
    cases seen
    · simpa [lotteryTraverse, Lottery.avg, guardPayoff,guardState] using hnonneg s
    · simp [lotteryTraverse,Lottery.avg,guardPayoff,guardState]
  | cons a xs ih =>
    let Q := lotteryTraverse (fun a => (F a).map (fun y => (a,y))) xs
    let C := fun y => Q.avg (fun z => B (guardState step (step s y) z))
    let W := fun y => Q.avg (guardPayoff select step B (step s y))
    have htail (y : β) : W y ≤ C y - (if seen || select a then B (step s y) else 0) :=
      ih _ hs.2 (step s y)
    simp only [lotteryTraverse,avg_bind,avg_map,guardPayoff,guardState,avg_const]
    have he (y : β) : Q.avg (fun z => (if select a then B (step s y) - B s else 0) +
      guardPayoff select step B (step s y) z) =
        (if select a then B (step s y) - B s else 0) + W y := by rw [avg_add, avg_const]
    change (F a).avg (fun y => Q.avg (fun z =>
        (if select a then B (step s y) - B s else 0) + guardPayoff select step B (step s y) z)) ≤
      (F a).avg C - (if seen then B s else 0)
    rw [funext he]
    change (F a).avg (fun y => (if select a then B (step s y) - B s else 0) + W y) ≤
      (F a).avg C - (if seen then B s else 0)
    have hp : (F a).avg (fun y => (if select a then B (step s y)- B s else 0)+W y) ≤
      (F a).avg (fun y => (if select a then B (step s y)- B s else 0) +
        (C y - (if seen || select a then B (step s y) else 0))) :=
      avg_mono _ (fun y => add_le_add_left (htail y) _)
    refine hp.trans ?_
    by_cases ha : select a = true
    · simp only [ha, Bool.or_true, if_true]
      have he : (fun y => (B (step s y)-B s)+(C y-B (step s y))) =
          (fun y => C y + -B s) := by funext y; ring
      rw [he, avg_add, avg_const]
      cases seen
      · simpa using show (F a).avg C + -B s ≤ (F a).avg C from by linarith [hnonneg s]
      · simp
    · have hef : select a = false := Bool.eq_false_of_not_eq_true ha
      simp only [hef, Bool.or_false, Bool.false_eq_true, if_false, zero_add]
      cases hseen : seen
      · simp
      · simp only [if_true]
        have he : (fun y => C y-B (step s y)) = (fun y => C y + -(B (step s y))) := by
          funext y; ring
        rw [he, avg_add]
        have hh := hmean a (hs.1 hseen) s
        have hm : (F a).avg (fun y => -(B (step s y))) = -(F a).avg (fun y => B (step s y)) := by
          simpa only [neg_one_mul] using avg_mul (F a) (-1) (fun y => B (step s y))
        rw [hm]
        linarith

structure ScheduledMark (b : ℕ) where
  cell : Fin (b*b)
  inner : Bool
  outer : Bool

def rowMarks {b : ℕ} (r : VisitedRow b) : List (ScheduledMark b) :=
  r.cells.map (fun c => ⟨c.1,c.2,r.outerStop⟩)

def deckMarks {b : ℕ} (rows : List (VisitedRow b)) : List (ScheduledMark b) :=
  rows.flatMap rowMarks

def selectMark {b : ℕ} (p : Simplex3) (plus : Bool) (m : ScheduledMark b) : Bool :=
  if plus then m.inner && decide (p.val 0 ≤ cellMean (b*b) m.cell)
  else m.outer && decide (cellMean (b*b) m.cell < p.val 0)

def compatibleMark {b : ℕ} (p : Simplex3) (plus : Bool) (m : ScheduledMark b) : Prop :=
  0 ≤ (if plus then 1 else -1)*(cellMean (b*b) m.cell-p.val 0)

private theorem TraceSpec.before_false {α : Type} {xs : List α} {vs : List (α × Bool)}
    (h : TraceSpec xs vs) : vs.Pairwise (fun a _ => a.2 = false) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | stop x xs => exact .cons (by simp) .nil
  | keep hs ih => exact .cons (by simp) ih

theorem scheduled_mark_geometry {b : ℕ} {rows : List (VisitedRow b)}
    (hrows : TraceSpec (List.finRange b) (rows.map (fun r => (r.row,r.outerStop))))
    (hcell : ∀ r ∈ rows, TraceSpec (rowCells b r.row) r.cells)
    (p : Simplex3) (plus : Bool) :
    (deckMarks rows).Pairwise (fun a b => selectMark p plus a = true → compatibleMark p plus b) := by
  unfold deckMarks
  rw [List.pairwise_flatMap]
  constructor
  · intro r hr
    unfold rowMarks
    rw [List.pairwise_map]
    have ha := (hcell r hr).before_false
    have hd := valid_cell_order (hcell r hr)
    apply (ha.and hd).imp
    intro a m h hsel
    rcases h with ⟨ha,hm⟩
    cases plus
    · have hp : cellMean (b*b) a.1 < p.val 0 := by
        have h' : r.outerStop = true ∧ cellMean (b*b) a.1 < p.val 0 := by
          simpa [selectMark] using hsel
        exact h'.2
      have hh := cellMean_strictMono hm
      simp [compatibleMark]
      linarith
    · simp [selectMark,ha] at hsel
  · have ha := hrows.before_false
    rw [List.pairwise_map] at ha
    have hd := valid_row_order hrows
    apply (ha.and hd).imp_of_mem
    intro r s hr hsRow hh a ha' m hm' hs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm'
    cases plus
    · have hh' : r.outerStop = false := hh.1
      simp [selectMark,hh'] at hs
    · have hp : p.val 0 ≤ cellMean (b*b) x.1 := by
        have h' : x.2 = true ∧ p.val 0 ≤ cellMean (b*b) x.1 := by
          simpa [selectMark] using hs
        exact h'.2
      have hx' : x.1 ∈ rowCells b r.row :=
        (hcell r hr).prefix.sublist.subset (List.mem_map.mpr ⟨x,hx,rfl⟩)
      have hy' : y.1 ∈ rowCells b s.row :=
        (hcell s hsRow).prefix.sublist.subset (List.mem_map.mpr ⟨y,hy,rfl⟩)
      have ht : x.1 < y.1 :=
        (cell_index_belongs_row hx').2.trans_le
          ((Nat.mul_le_mul_right b (Nat.succ_le_of_lt hh.2)).trans (cell_index_belongs_row hy').1)
      have ho := cellMean_strictMono ht
      simp [compatibleMark]
      linarith

def markedBlockSample {b : ℕ} (m : ScheduledMark b) : Lottery (List (Fin 3)) :=
  lotteryTraverse (fun _ : Unit => cellTrial m.cell) (List.replicate (b^6) ())

def markedDeckSample {b : ℕ} (rows : List (VisitedRow b)) :
    Lottery (List (ScheduledMark b × List (Fin 3))) :=
  lotteryTraverse (fun m => (markedBlockSample m).map (fun ys => (m,ys))) (deckMarks rows)

def rowMarkedObservations {b : ℕ} (r : ObservedRow b) : List (ScheduledMark b × List (Fin 3)) :=
  r.1.2.map (fun c => (⟨c.1.1,c.2,r.2⟩,c.1.2))

def deckMarkedObservations {b : ℕ} (rows : List (ObservedRow b)) :
    List (ScheduledMark b × List (Fin 3)) := rows.flatMap rowMarkedObservations

private theorem row_marked_observation_projection {b : ℕ} (r : VisitedRow b)
    (f : List (ScheduledMark b × List (Fin 3)) → ℝ) :
    (sampleVisitedRow r).avg (fun v => f (rowMarkedObservations v)) =
    (lotteryTraverse (fun m => (markedBlockSample m).map (fun ys => (m,ys))) (rowMarks r)).avg f := by
  unfold sampleVisitedRow rowMarkedObservations rowMarks
  rw [avg_map, ← traverse_head_projection
    (fun m : ScheduledMark b => (markedBlockSample m).map (fun ys => (m,ys)))
      (fun c : Fin (b*b) × Bool => ⟨c.1,c.2,r.outerStop⟩) r.cells]
  apply traverse_projection _ _ (fun c : ObservedCell b => (⟨c.1.1,c.2,r.outerStop⟩,c.1.2)) _ r.cells f
  intro c k
  simp only [cellBlockObservation, markedBlockSample, avg_map]

theorem marked_observation_projection {b : ℕ} (rows : List (VisitedRow b))
    (f : List (ScheduledMark b × List (Fin 3)) → ℝ) :
    (lotteryTraverse sampleVisitedRow rows).avg (fun v => f (deckMarkedObservations v)) =
      (markedDeckSample rows).avg f := by
  unfold deckMarkedObservations markedDeckSample deckMarks
  simp only [List.flatMap]
  rw [traverse_projection _ _ rowMarkedObservations row_marked_observation_projection rows (fun l => f l.flatten)]
  exact (traverse_flatMap_average _ rowMarks rows f).symm

def observedDriftPotential {T : ℕ} (z : TernaryFractional T) (p : Simplex3) (plus : Bool)
    (hist : List (Fin 3)) : ℝ :=
  max (signedBalance z p (if plus then 1 else -1) hist) 0

theorem safe_mark_increases_potential {T b : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (plus : Bool) (m : ScheduledMark b) (hs : compatibleMark p plus m) (hist : List (Fin 3)) :
    observedDriftPotential z p plus hist ≤
      (markedBlockSample m).avg (fun ys => observedDriftPotential z p plus (hist++ys)) := by
  unfold observedDriftPotential
  apply positive_part_protection
  have he := fixed_cell_signed_drift_expectation z p m.cell hist (b^6) (if plus then 1 else -1)
  have hn : 0 ≤ (markedBlockSample m).avg
    (predictableSum (fun h => massOnHistory z p (hist++h)) (fun _ => 1)) :=
      le_avg _ (fun ys => predictable_exposure_nonnegative _ ys
        (fun h => massOnHistory_nonnegative z p (hist++h)))
  have h := mul_nonneg hs hn
  have eq' : (markedBlockSample m).avg (fun ys => signedBalance z p (if plus then 1 else -1) (hist++ys)) -
      signedBalance z p (if plus then 1 else -1) hist =
    (if plus then 1 else -1)*(cellMean (b*b) m.cell-p.val 0) *
      (markedBlockSample m).avg (predictableSum (fun h => massOnHistory z p (hist++h)) (fun _ => 1)) := by
    simp only [markedBlockSample] at h ⊢
    have hd : (fun ys => signedBalance z p (if plus then 1 else -1) (hist++ys) -
        signedBalance z p (if plus then 1 else -1) hist) =
      (fun ys => signedBalance z p (if plus then 1 else -1) (hist++ys) +
        -(signedBalance z p (if plus then 1 else -1) hist)) := by
      funext ys; ring
    rw [hd, avg_add, avg_const] at he
    exact he
  linarith

theorem fixed_schedule_guarded_drift_bound {T b : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (plus : Bool) (rows : List (VisitedRow b))
    (hrows : TraceSpec (List.finRange b) (rows.map (fun r => (r.row,r.outerStop))))
    (hcell : ∀ r ∈ rows, TraceSpec (rowCells b r.row) r.cells) :
    (markedDeckSample rows).avg
      (guardPayoff (selectMark p plus) List.append (observedDriftPotential z p plus) []) ≤
      (markedDeckSample rows).avg (fun samples =>
        observedDriftPotential z p plus (guardState List.append [] samples)) := by
  have hpath := guardPath_from_pairwise (selectMark p plus) (compatibleMark p plus)
    (deckMarks rows) false (scheduled_mark_geometry hrows hcell p plus) (by simp)
  have he := finite_guarded_process_bound markedBlockSample (selectMark p plus) (compatibleMark p plus)
    List.append (observedDriftPotential z p plus) (fun _ => le_max_right _ _)
    (safe_mark_increases_potential z p plus) (deckMarks rows) false hpath []
  simpa only [markedDeckSample, Bool.false_eq_true, if_false,sub_zero] using he

private theorem guardState_list_append {α β : Type} (hist : List β) (xs : List (α × List β)) :
    guardState List.append hist xs = hist ++ xs.flatMap Prod.snd := by
  induction xs generalizing hist with
  | nil => simp [guardState]
  | cons x xs ih =>
    rcases x with ⟨tag,ys⟩
    simp only [guardState, List.flatMap_cons, ih, List.append_assoc]
    exact List.append_assoc hist ys _

private theorem guardPayoff_append {α β S : Type} (select : α → Bool) (step : S → β → S)
    (B : S → ℝ) (hist : S) (xs ys : List (α × β)) :
    guardPayoff select step B hist (xs ++ ys) =
      guardPayoff select step B hist xs + guardPayoff select step B (guardState step hist xs) ys := by
  induction xs generalizing hist with
  | nil => simp [guardPayoff, guardState]
  | cons x xs ih =>
    rcases x with ⟨a,x⟩
    simp only [List.cons_append, guardPayoff, guardState, ih, add_assoc]

private def localDriftReward {T b : ℕ} (z : TernaryFractional T) (p : Simplex3) (plus : Bool)
    (hist : List (Fin 3)) (c : CellPayload b) : ℝ :=
  if decide (p.val 0 ≤ cellMean (b*b) c.1) = plus then
    observedDriftPotential z p plus (hist ++ c.2) - observedDriftPotential z p plus hist
  else 0

private def maskInner (plus m : Bool) : ℝ := if plus then (if m then 1 else 0) else 1
private def maskOuter (plus m : Bool) : ℝ := if plus then 1 else (if m then 1 else 0)

private theorem row_guard_payoff {T b : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (plus o : Bool) (hist : List (Fin 3)) (cs : List (ObservedCell b)) :
    guardPayoff (selectMark p plus) List.append (observedDriftPotential z p plus) hist
      (cs.map (fun c => (⟨c.1.1,c.2,o⟩,c.1.2))) =
    maskOuter plus o * traceScore (fun prior c => localDriftReward z p plus (hist ++ prior.flatMap Prod.snd) c)
      (maskInner plus) cs := by
  induction cs generalizing hist with
  | nil => simp [guardPayoff,traceScore]
  | cons x xs ih =>
    rcases x with ⟨c,m⟩
    simp only [List.map_cons, guardPayoff, traceScore]
    rw [ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    cases plus <;> cases o <;> cases m <;>
      by_cases hh : p.val 0 ≤ cellMean (b*b) c.1 <;>
      simp [selectMark, maskOuter, maskInner, localDriftReward, hh, lt_of_not_ge]

private theorem rowMarked_raw {b : ℕ} (v : ObservedRow b) :
    (rowMarkedObservations v).flatMap Prod.snd = rowRawOutcomes v := by
  simp [rowMarkedObservations,rowRawOutcomes,List.flatMap,List.map_map]
  rfl

theorem deck_guard_payoff_matches_nested {T b : ℕ} (z : TernaryFractional T)
    (p : Simplex3) (plus : Bool) (hist : List (Fin 3)) (rows : List (ObservedRow b)) :
    guardPayoff (selectMark p plus) List.append (observedDriftPotential z p plus) hist
      (deckMarkedObservations rows) =
    nestedPayoff (fun h _ cs c => localDriftReward z p plus (hist ++ blockPast h cs) c)
      (maskInner plus) (maskOuter plus) rows := by
  induction rows generalizing hist with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨v,o⟩
    simp only [deckMarkedObservations,List.flatMap_cons,guardPayoff_append,nestedPayoff]
    rw [guardState_list_append, rowMarked_raw]
    have htail := ih (hist ++ rowRawOutcomes (v,o))
    unfold deckMarkedObservations at htail
    rw [htail]
    have hrow := row_guard_payoff z p plus o hist v.2
    rw [show rowMarkedObservations (v,o) = v.2.map (fun c => (⟨c.1.1,c.2,o⟩,c.1.2)) from rfl, hrow]
    simp [blockPast,rowRawOutcomes,List.flatMap,List.append_assoc]

theorem deck_guard_payoff_empty {T b : ℕ} (z : TernaryFractional T)
    (p : Simplex3) (plus : Bool) (rows : List (ObservedRow b)) :
    guardPayoff (selectMark p plus) List.append (observedDriftPotential z p plus) []
      (deckMarkedObservations rows) =
      nestedPayoff (driftStep z p plus) (maskInner plus) (maskOuter plus) rows := by
  simpa [driftStep, localDriftReward, observedDriftPotential] using
    deck_guard_payoff_matches_nested z p plus [] rows

theorem deck_guard_state_raw {b : ℕ} (hist : List (Fin 3)) (rows : List (ObservedRow b)) :
    guardState List.append hist (deckMarkedObservations rows) = hist ++ deckRawOutcomes rows := by
  rw [guardState_list_append]
  congr 1
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hr := rowMarked_raw r
    simpa only [deckMarkedObservations,List.flatMap_cons,List.flatMap_append,
      deckRawOutcomes,List.map_cons,List.flatten_cons,hr] using
      congrArg (fun s => rowRawOutcomes r ++ s) ih

theorem averaged_deck_guard_bound {T b : ℕ} (hb : 1 ≤ b) (z : TernaryFractional T)
    (p : Simplex3) (plus : Bool) :
    (onlineBlockDeck b hb).avg (nestedPayoff (driftStep z p plus) (maskInner plus) (maskOuter plus)) ≤
      (onlineBlockDeck b hb).avg (fun rows => observedDriftPotential z p plus (deckRawOutcomes rows)) := by
  rw [show nestedPayoff (driftStep (b:=b) z p plus) (maskInner plus) (maskOuter plus) =
      (fun rows => guardPayoff (selectMark p plus) List.append (observedDriftPotential z p plus) []
        (deckMarkedObservations rows)) from funext fun rows => (deck_guard_payoff_empty z p plus rows).symm,
      show (fun rows => observedDriftPotential z p plus (deckRawOutcomes rows)) =
      (fun rows => observedDriftPotential z p plus
        (guardState List.append [] (deckMarkedObservations rows))) by
        funext rows; rw [deck_guard_state_raw,List.nil_append]]
  rw [online_deck_schedule_first, online_deck_schedule_first]
  apply avg_mono_leaves
  apply allLeaves_mono _ _ (square_latent_schedule_valid b hb)
  intro rows h
  rw [marked_observation_projection rows, marked_observation_projection rows
    (fun samples => observedDriftPotential z p plus (guardState List.append [] samples))]
  exact fixed_schedule_guarded_drift_bound z p plus rows h.1 h.2

def driftMode (plus : Bool) : SweepPadding := if plus then .driftPlus else .driftMinus

def padOutcomes (T : ℕ) (p : SweepPadding) (hist : List (Fin 3)) : Lottery (List (Fin 3)) :=
  (lotteryTraverse (fun _ : Unit => paddingTrial p) (List.replicate (T-hist.length) ())).map
    (fun tail => hist++tail)

theorem pad_drift_potential_monotone {T : ℕ} (z : TernaryFractional T) (p : Simplex3)
    (plus : Bool) (hist : List (Fin 3)) :
    observedDriftPotential z p plus hist ≤
      (padOutcomes T (driftMode plus) hist).avg (observedDriftPotential z p plus) := by
  let K := fun _ : Unit => paddingTrial (driftMode plus)
  let X := firstSignal (p.val 0) (if plus then 1 else -1)
  let A := fun more => massOnHistory z p (hist++more)
  let rs := List.replicate (T-hist.length) ()
  have hk (u : Unit) : 0 ≤ (K u).avg X := by
    cases plus
    · exact (drift_padding_first_positive p).2
    · exact (drift_padding_first_positive p).1
  have h := traverse_drift_predictable K X rs A (fun u _ => hk u)
    (fun hs => massOnHistory_nonnegative z p _)
  unfold padOutcomes observedDriftPotential
  rw [avg_map]
  apply positive_part_protection
  simp only [signedBalance,predictableSum_append,avg_add,avg_const]
  exact le_add_of_nonneg_right h

def deckDriftCost {T : ℕ} (b : ℕ) (hb : 1 ≤ b) (z : TernaryFractional T) (plus : Bool) : ℝ :=
  (onlineBlockDeck b hb).avg (fun rows => (padOutcomes T (driftMode plus) (deckRawOutcomes rows)).avg
    (fun ys => ternaryCalibrationError z (listToTernary T ys)))

theorem selected_square_drift_cost_bound {T : ℕ} (hT : 1 ≤ T) (hb : 1 ≤ squareSide T)
    (z : TernaryFractional T) (plus : Bool) :
    (∑ p ∈ z.support, (onlineBlockDeck (squareSide T) hb).avg
      (nestedPayoff (driftStep z p plus) (maskInner plus) (maskOuter plus))) ≤
    deckDriftCost (squareSide T) hb z plus := by
  let b := squareSide T
  let Q := onlineBlockDeck b hb
  let R := squareLatentSchedule b hb
  have hbnd (p : Simplex3) :
    Q.avg (nestedPayoff (driftStep z p plus) (maskInner plus) (maskOuter plus)) ≤
      Q.avg (fun rows => observedDriftPotential z p plus (deckRawOutcomes rows)) :=
    averaged_deck_guard_bound hb z p plus
  calc
    _ ≤ ∑ p ∈ z.support, Q.avg (fun rows => observedDriftPotential z p plus (deckRawOutcomes rows)) :=
      sum_le_sum (fun p _ => hbnd p)
    _ = Q.avg (fun rows => ∑ p ∈ z.support, observedDriftPotential z p plus (deckRawOutcomes rows)) :=
      (avg_finset _ _ _).symm
    _ ≤ _ := by
      unfold deckDriftCost
      rw [online_deck_active_outcomes b hb (fun hist =>
        ∑ p ∈ z.support, observedDriftPotential z p plus hist)]
      rw [online_deck_active_outcomes b hb (fun hist =>
        (padOutcomes T (driftMode plus) hist).avg (fun ys => ternaryCalibrationError z (listToTernary T ys)))]
      apply avg_mono_leaves
      apply allLeaves_mono _ _ (joint_visited_active_capacity hT hb)
      intro rs hr
      apply avg_mono_leaves
      apply allLeaves_mono _ _ (traverse_length_leaves cellTrial
        ((scheduleProjection rs).flatMap (List.replicate (b^6))))
      intro hist hlen
      let P := padOutcomes T (driftMode plus) hist
      calc
        _ ≤ ∑ p ∈ z.support, P.avg (observedDriftPotential z p plus) :=
          sum_le_sum (fun p _ => pad_drift_potential_monotone z p plus hist)
        _ = P.avg (fun ys => ∑ p ∈ z.support, observedDriftPotential z p plus ys) :=
          (avg_finset _ _ _).symm
        _ ≤ _ := by
          apply avg_mono_leaves
          have hhist : hist.length ≤ T := hlen.trans_le hr
          have ht : allLeaves (fun ys => ys.length = T) P := by
            unfold P padOutcomes
            rw [allLeaves_map]
            apply allLeaves_mono _ _ (traverse_length_leaves _ _)
            intro ys hy
            rw [List.length_append,hy,List.length_replicate]
            omega
          apply allLeaves_mono _ _ ht
          intro ys hys
          apply sum_le_sum
          intro p _
          unfold observedDriftPotential
          rw [signed_balance_terminal_eq z p _ ys hys]
          apply le_trans _ (single_le_sum
            (f:=fun k : Fin 3 => |ternaryBucket z (listToTernary T ys) p k|)
            (fun k _ => abs_nonneg _) (mem_univ (0 : Fin 3)))
          apply max_le _ (abs_nonneg _)
          cases plus
          · simpa using neg_le_abs (ternaryBucket z (listToTernary T ys) p 0)
          · simpa using le_abs_self (ternaryBucket z (listToTernary T ys) p 0)

def squareDistance {T : ℕ} (b : ℕ) (hb : 1 ≤ b) (z : TernaryFractional T) : ℝ :=
  ∑ p ∈ z.support, (onlineBlockDeck b hb).avg (nestedPayoff (driftDistanceMass z p)
    (fun _ => 1) (fun _ => 1))

private theorem square_law_padding_cost_lower {T : ℕ} (hT : 1 ≤ T)
    (hb : 1 ≤ squareSide T) (z : TernaryFractional T) :
    (deckDriftCost (squareSide T) hb z true + deckDriftCost (squareSide T) hb z false) / 4 ≤
      (squareSweepLaw T hT).ev (ternaryCalibrationError z) := by
  let Q := onlineBlockDeck (squareSide T) hb
  let C := fun (p : SweepPadding) (rows : List (ObservedRow (squareSide T))) =>
    (padOutcomes T p (deckRawOutcomes rows)).avg
    (fun ys => ternaryCalibrationError z (listToTernary T ys))
  have he : (squareSweepLaw T hT).ev (ternaryCalibrationError z) =
      Q.avg (fun rows => sweepPadding.avg (fun p => C p rows)) := by
    rw [online_deck_full_word T hT hb]
    simp [C,Q,padOutcomes,avg_map]
  have hplus : deckDriftCost (squareSide T) hb z true = Q.avg (C .driftPlus) := rfl
  have hminus : deckDriftCost (squareSide T) hb z false = Q.avg (C .driftMinus) := rfl
  rw [he,hplus,hminus]
  have hN : 0 ≤ Q.avg (C .noise) := le_avg _ (fun _ => le_avg _ (fun _ => ternary_error_nonnegative z _))
  have hh : (fun rows => sweepPadding.avg (fun p => C p rows)) =
      (fun rows => (1/4:ℝ)*C .driftPlus rows + (1/4:ℝ)*C .driftMinus rows + (1/2:ℝ)*C .noise rows) := by
    funext rows
    simp only [sweepPadding,coinHalf,mixProbability,Lottery.avg]
    ring
  rw [hh,avg_add,avg_add,avg_mul,avg_mul,avg_mul]
  linarith

theorem square_law_drift_distance {T : ℕ} (hT : 1 ≤ T) (hb : 1 ≤ squareSide T)
    (z : TernaryFractional T) :
    squareDistance (squareSide T) hb z / (8 * (squareSide T : ℝ)) ≤
      (squareSweepLaw T hT).ev (ternaryCalibrationError z) := by
  let b := squareSide T
  let Q := onlineBlockDeck b hb
  let D := fun p => Q.avg (nestedPayoff (driftDistanceMass z p) (fun _ => 1) (fun _ => 1))
  let P := fun p => Q.avg (nestedPayoff (driftStep z p true) (fun x => if x then 1 else 0) (fun _ => 1))
  let M := fun p => Q.avg (nestedPayoff (driftStep z p false) (fun _ => 1) (fun x => if x then 1 else 0))
  have hh : (1/(2*(b : ℝ))) * (∑ p ∈ z.support, D p) ≤
      (∑ p ∈ z.support, P p) + (∑ p ∈ z.support, M p) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun p _ => online_selected_drift_distance_lower hb z p)
  have hp : (∑ p ∈ z.support, P p) ≤ deckDriftCost b hb z true := by
    simpa [P,Q,maskInner,maskOuter] using selected_square_drift_cost_bound hT hb z true
  have hm : (∑ p ∈ z.support, M p) ≤ deckDriftCost b hb z false := by
    simpa [M,Q,maskInner,maskOuter] using selected_square_drift_cost_bound hT hb z false
  have h : (1/(2*(b : ℝ))) * (∑ p ∈ z.support, D p) ≤
      deckDriftCost b hb z true + deckDriftCost b hb z false := hh.trans (add_le_add hp hm)
  have hlast := square_law_padding_cost_lower hT hb z
  change (∑ p ∈ z.support, D p) / (8*(b : ℝ)) ≤ _
  have hel : ((∑ p ∈ z.support, D p) / (8*(b:ℝ))) =
      ((1/(2*(b:ℝ))) * (∑ p ∈ z.support, D p))/4 := by ring
  rw [hel]
  exact (div_le_div_of_nonneg_right h (by norm_num)).trans hlast

theorem square_law_drift_case {T : ℕ} (hT : 1 ≤ T) (hb : 1 ≤ squareSide T)
    (z : TernaryFractional T)
    (hD : (squareSide T : ℝ)^6 / 128 ≤ squareDistance (squareSide T) hb z) :
    (2 : ℝ) ^ (-(19 : ℤ)) * (T : ℝ) ^ ((5 : ℝ) / 8) ≤
      (squareSweepLaw T hT).ev (ternaryCalibrationError z) := by
  let b : ℝ := squareSide T
  have hp : 0 < b := by dsimp [b]; exact_mod_cast Nat.succ_le_iff.mp hb
  apply (square_five_eighths_constant T hT).trans
  calc
    _ ≤ b^5/1024 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    _ = (b^6/128)/(8*b) := by field_simp; ring
    _ ≤ squareDistance (squareSide T) hb z / (8*b) :=
      div_le_div_of_nonneg_right hD (by positivity)
    _ ≤ _ := square_law_drift_distance hT hb z

def boardOnReward {T b : ℕ} (z : TernaryFractional T) : PredictableBlockReward b :=
  fun rows _ prior cell =>
    predictableSum (fun hist => cellStake z cell.1 (blockPast rows prior ++ hist)) (fun _ => 1) cell.2

def totalStake {T : ℕ} (z : TernaryFractional T) (hist : List (Fin 3)) : ℝ :=
  ∑ p ∈ z.support, massOnHistory z p hist

def boardTotalReward {T b : ℕ} (z : TernaryFractional T) : PredictableBlockReward b :=
  fun rows _ prior cell =>
    predictableSum (fun hist => totalStake z (blockPast rows prior ++ hist)) (fun _ => 1) cell.2

theorem totalStake_eq_one {T : ℕ} (z : TernaryFractional T) (hist : List (Fin 3)) (hh : hist.length < T) :
    totalStake z hist = 1 := by
  unfold totalStake massOnHistory
  simp only [dif_pos hh]
  exact z.total _

private theorem cumulative_totalStake {T : ℕ} (z : TernaryFractional T)
    (hist ys : List (Fin 3)) (hlen : hist.length+ys.length ≤ T) :
    predictableSum (fun h => totalStake z (hist++h)) (fun _ => 1) ys = ys.length := by
  induction ys generalizing hist with
  | nil => simp [predictableSum]
  | cons y ys ih =>
    simp only [predictableSum,List.append_nil,List.length_cons,Nat.cast_succ,mul_one]
    have hhh : hist.length < T := by simp only [List.length_cons] at hlen; omega
    have he : (hist++[y]).length+ys.length ≤ T := by simp at hlen ⊢; omega
    rw [totalStake_eq_one _ _ hhh]
    have h := ih (hist++[y]) he
    simp only [List.append_assoc,List.singleton_append] at h
    rw [h]
    ring

theorem board_total_reward_raw {T b : ℕ} (z : TernaryFractional T) (rs : List (ObservedRow b)) :
    nestedPayoff (boardTotalReward z) (fun _ => 1) (fun _ => 1) rs =
      predictableSum (totalStake z) (fun _ => 1) (deckRawOutcomes rs) := by
  let F := predictableSum (totalStake z) (fun _ => 1)
  have he (rows : List (RowPayload b)) (r : Fin b) (prior : List (CellPayload b)) (cell : CellPayload b) :
      boardTotalReward z rows r prior cell = F (blockPast rows prior ++ cell.2) - F (blockPast rows prior) := by
    simp only [boardTotalReward,F,predictableSum_append,add_sub_cancel_left]
  rw [show boardTotalReward (b:=b) z = (fun rows r prior cell =>
    F ([] ++ blockPast rows prior ++ cell.2) - F ([] ++ blockPast rows prior)) from
      funext (fun rows => funext (fun r => funext (fun prior => funext (he rows r prior))))]
  rw [nestedPayoff_telescope]
  simp [F,predictableSum]

theorem online_total_active_mass_expected {T : ℕ} (hT : 1 ≤ T)
    (hb : 1 ≤ squareSide T) (z : TernaryFractional T) :
    (onlineBlockDeck (squareSide T) hb).avg (nestedPayoff (boardTotalReward z) (fun _ => 1) (fun _ => 1)) =
      (squareSide T : ℝ)^6 * expectedVisited (squareSide T) := by
  let b := squareSide T
  rw [show nestedPayoff (boardTotalReward (b:=b) z) (fun _ => 1) (fun _ => 1) =
    (fun rs => predictableSum (totalStake z) (fun _ => 1) (deckRawOutcomes rs)) from
      funext (board_total_reward_raw z), online_deck_active_outcomes]
  have h : (squareLatentSchedule b hb).avg (fun rs =>
      (lotteryTraverse cellTrial ((scheduleProjection rs).flatMap (List.replicate (b^6)))).avg
        (predictableSum (totalStake z) (fun _ => 1))) =
    (squareLatentSchedule b hb).avg (fun rs =>
      (b : ℝ)^6 * ((scheduleProjection rs).length : ℝ)) := by
    apply avg_congr_leaves
    apply allLeaves_mono _ _ (joint_visited_active_capacity hT hb)
    intro rs hr
    let xs := (scheduleProjection rs).flatMap (List.replicate (b^6))
    have hs (ys : List (Fin 3)) (hy : ys.length = xs.length) :
        predictableSum (totalStake z) (fun _ => 1) ys = (b : ℝ)^6 * ((scheduleProjection rs).length : ℝ) := by
      have hm := cumulative_totalStake z [] ys (by rw [List.length_nil,zero_add,hy]; exact hr)
      simp only [List.nil_append] at hm
      rw [hm,hy]
      simp [xs,repeat_cells_length]
      ring
    rw [avg_congr_leaves _ (allLeaves_mono hs _ (traverse_length_leaves cellTrial xs)), avg_const]
  rw [h,avg_mul, square_latent_schedule_projection b hb (fun c => (c.length : ℝ)),
    square_schedule_expected_visited]

theorem on_off_block_distance {T b : ℕ} (z : TernaryFractional T)
    (rs : List (RowPayload b)) (r : Fin b) (prior : List (CellPayload b)) (c : CellPayload b) :
    (1/(16*((b*b : ℕ):ℝ))) * (boardTotalReward z rs r prior c - boardOnReward z rs r prior c) ≤
      ∑ p ∈ z.support, driftDistanceMass z p rs r prior c := by
  classical
  let A := fun p => predictableSum (fun hs => massOnHistory z p (blockPast rs prior ++ hs)) (fun _ => 1) c.2
  let N := cellPrices z c.1
  let d : ℝ := 1/(16*((b*b : ℕ):ℝ))
  have hn : N ⊆ z.support := fun p h => (mem_filter.mp h).1
  have hp (p : Simplex3) : 0 ≤ A p :=
    predictable_exposure_nonnegative _ _ (fun h => massOnHistory_nonnegative z p _)
  have h' : (∑ p ∈ z.support, A p) - ∑ p ∈ N, A p = ∑ p ∈ z.support \ N, A p := by
    have hh := sum_sdiff hn (f := A)
    linarith
  unfold boardTotalReward boardOnReward totalStake cellStake driftDistanceMass
  rw [predictable_sum_stakes, predictable_sum_stakes]
  change d*((∑ p ∈ z.support, A p)-(∑ p ∈ N,A p)) ≤
    ∑ p ∈ z.support, |cellMean (b*b) c.1-p.val 0| * A p
  rw [h',mul_sum]
  refine (sum_le_sum (fun p h => ?_)).trans
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset) (fun p _ _ => mul_nonneg (abs_nonneg _) (hp p)))
  apply mul_le_mul_of_nonneg_right _ (hp p)
  have hh := (mem_sdiff.mp h).2
  have hmem := (mem_sdiff.mp h).1
  rw [abs_sub_comm]
  by_contra! ht
  exact hh (mem_filter.mpr ⟨hmem,ht⟩)

theorem valid_schedule_nodup {b : ℕ} {rows : List (VisitedRow b)}
    (hrows : TraceSpec (List.finRange b) (rows.map (fun r => (r.row,r.outerStop))))
    (hcell : ∀ r ∈ rows, TraceSpec (rowCells b r.row) r.cells) :
    (scheduleProjection rows).Nodup := by
  unfold scheduleProjection
  rw [← List.flatMap]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro v hv
    exact ((rowCells_descending b v.row).sublist (hcell v hv).prefix.sublist).imp (fun h => ne_of_gt h)
  · apply (valid_row_order hrows).imp_of_mem
    intro a b' ha hb h x hx y hy
    have hx' := (cell_index_belongs_row ((hcell a ha).prefix.sublist.subset hx)).2
    have hy' := (cell_index_belongs_row ((hcell b' hb).prefix.sublist.subset hy)).1
    exact ne_of_lt (hx'.trans_le ((Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)).trans hy'))

private theorem mapped_take_trial_labels {T b : ℕ} (cells : List (Fin (b*b))) (j : Fin (b*b))
    (hc : cells.length * b^6 ≤ T) :
    (cellLead T b cells j).map (fun t =>
      (cells.flatMap (List.replicate (b^6)))[t.val]?) =
    ((cells.take (cells.idxOf j)).flatMap (List.replicate (b^6))).map some := by
  let k := cells.idxOf j
  let L := b^6
  let w := cells.flatMap (List.replicate L)
  let before := (cells.take k).flatMap (List.replicate L)
  let rest := (cells.drop k).flatMap (List.replicate L)
  have hlen : before.length = k*L := by
    rw [repeat_cells_length, List.length_take_of_le List.idxOf_le_length]
  have hs : w = before ++ rest := by
    change cells.flatMap (List.replicate L) =
      (cells.take k).flatMap (List.replicate L) ++ (cells.drop k).flatMap (List.replicate L)
    rw [← List.flatMap_append,List.take_append_drop]
  have hw : w.length ≤ T := by simpa [w,L,repeat_cells_length] using hc
  change ((List.finRange T).take (k*L)).map (fun t => w[t.val]?) = before.map some
  rw [List.map_take, trial_label_word w T hw, hs, List.map_append, List.append_assoc]
  rw [← hlen]
  have hh : (before.map some).length = before.length := List.length_map some
  rw [← hh, List.take_left]

private theorem const_traverse_average {α β : Type} (Q : Lottery β) (xs : List α)
    (f : List β → ℝ) :
    (lotteryTraverse (fun _ => Q) xs).avg f =
      (lotteryTraverse (fun _ : Unit => Q) (List.replicate xs.length ())).avg f := by
  have h : xs.map (fun _ => ()) = List.replicate xs.length () := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.length_cons,List.replicate_succ]
      exact congrArg (fun l => ()::l) ih
  rw [←h,← traverse_head_projection (fun _ : Unit => Q) (fun _ => ())]

theorem concrete_lead_projection {T b : ℕ} (cells : List (Fin (b*b))) (j : Fin (b*b))
    (hc : cells.length * b^6 ≤ T) (f : List (Fin 3) → ℝ) :
    (lotteryTraverse (roundTrial cells .noise) (cellLead T b cells j)).avg f =
      (lotteryTraverse cellTrial ((cells.take (cells.idxOf j)).flatMap (List.replicate (b^6)))).avg f := by
  let w := cells.flatMap (List.replicate (b^6))
  have e (t : Fin T) : roundTrial cells .noise t = labeledTrial .noise (w[t.val]?) := by
    unfold roundTrial labeledTrial w
    split <;> rfl
  rw [show (roundTrial cells .noise : Fin T → Lottery (Fin 3)) = (fun t => labeledTrial .noise (w[t.val]?))
      from funext e, traverse_head_projection, mapped_take_trial_labels cells j hc,
      ← traverse_head_projection (labeledTrial .noise) some]
  rfl

theorem concrete_block_projection {T b : ℕ} (cells : List (Fin (b*b))) (j : Fin (b*b))
    (hc : cells.length*b^6 ≤ T) (hj : j ∈ cells) (f : List (Fin 3) → ℝ) :
    (lotteryTraverse (roundTrial cells .noise) (cellBlock T b cells j)).avg f =
      (lotteryTraverse (fun _ : Unit => cellTrial j) (List.replicate (b^6) ())).avg f := by
  rw [← show (cellBlock T b cells j).length = b^6 by
    simpa [hj] using concrete_cell_block_length T b cells j hc, ← const_traverse_average]
  exact traverse_average_congr _ _ _ (fun t ht => actual_cell_block_trial cells j t ht _) f

def activeDose {b : ℕ} (A : Fin (b*b) → List (Fin 3) → ℝ)
    (hist : List (Fin 3)) : List (CellPayload b) → ℝ
  | [] => 0
  | (j,ys)::cs => predictableSum (fun h => A j (hist++h)) (fun _ => 1) ys +
      activeDose A (hist++ys) cs

private theorem activeDose_append {b : ℕ} (A : Fin (b*b) → List (Fin 3) → ℝ)
    (hist : List (Fin 3)) (xs ys : List (CellPayload b)) :
    activeDose A hist (xs++ys) = activeDose A hist xs + activeDose A (hist++xs.flatMap Prod.snd) ys := by
  induction xs generalizing hist with
  | nil => simp [activeDose]
  | cons x xs ih =>
    rcases x with ⟨j,cs⟩
    simp only [List.cons_append, activeDose, List.flatMap_cons, ih, add_assoc,List.append_assoc]

def deckCellPayloads {b : ℕ} (rows : List (ObservedRow b)) : List (CellPayload b) :=
  rows.flatMap (fun r => r.1.2.map Prod.fst)

private theorem traceOn_as_dose {T b : ℕ} (z : TernaryFractional T) (hist : List (Fin 3))
    (ts : List (ObservedCell b)) :
    traceScore (fun prev c => predictableSum (fun h =>
      cellStake z c.1 (hist ++ prev.flatMap Prod.snd ++ h)) (fun _ => 1) c.2) (fun _ => 1) ts =
    activeDose (cellStake z) hist (ts.map Prod.fst) := by
  induction ts generalizing hist with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨⟨j,ys⟩,m⟩
    simp only [traceScore,activeDose,List.map_cons,List.flatMap_nil,List.append_nil,
      List.flatMap_cons,one_mul]
    have he := ih (hist++ys)
    simp only [List.append_assoc] at he ⊢
    rw [he]

theorem nestedOn_as_activeDose {T b : ℕ} (z : TernaryFractional T) (hist : List (Fin 3))
    (rows : List (ObservedRow b)) :
    nestedPayoff (fun past _ prev c => predictableSum (fun h =>
      cellStake z c.1 (hist ++ blockPast past prev ++ h)) (fun _ => 1) c.2)
      (fun _ => 1) (fun _ => 1) rows =
    activeDose (cellStake z) hist (deckCellPayloads rows) := by
  induction rows generalizing hist with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨v,m⟩
    simp only [nestedPayoff,one_mul,deckCellPayloads,List.flatMap_cons,activeDose_append,
      blockPast,List.flatMap_nil,List.nil_append]
    rw [traceOn_as_dose]
    have htail := ih (hist ++ (v.2.map Prod.fst).flatMap Prod.snd)
    simp only [blockPast,List.flatMap,List.map_cons,List.flatten_cons,List.map_map,
      Function.comp_def,List.append_assoc] at htail ⊢
    rw [htail]
    rfl

private theorem row_payload_projection {b : ℕ} (r : VisitedRow b)
    (f : List (CellPayload b) → ℝ) :
    (sampleVisitedRow r).avg (fun v => f (v.1.2.map Prod.fst)) =
      (lotteryTraverse cellBlockObservation (r.cells.map Prod.fst)).avg f := by
  unfold sampleVisitedRow
  simp only [avg_map]
  rw [traverse_projection _ _ Prod.fst (by intro a k; rw [avg_map]) r.cells f]
  rw [traverse_head_projection cellBlockObservation Prod.fst]

theorem deck_payload_projection {b : ℕ} (rows : List (VisitedRow b))
    (f : List (CellPayload b) → ℝ) :
    (lotteryTraverse sampleVisitedRow rows).avg (fun v => f (deckCellPayloads v)) =
      (lotteryTraverse cellBlockObservation (scheduleProjection rows)).avg f := by
  unfold deckCellPayloads scheduleProjection
  simp only [List.flatMap] 
  rw [traverse_projection _ _ (fun v : ObservedRow b => v.1.2.map Prod.fst)
    row_payload_projection rows (fun l => f l.flatten)]
  exact (traverse_flatMap_average cellBlockObservation (fun r : VisitedRow b => r.cells.map Prod.fst) rows f).symm

theorem online_on_mass_projected {T b : ℕ} (z : TernaryFractional T) (hb : 1 ≤ b) :
    (onlineBlockDeck b hb).avg (nestedPayoff (boardOnReward z) (fun _ => 1) (fun _ => 1)) =
    (squareLatentSchedule b hb).avg (fun rows =>
      (lotteryTraverse cellBlockObservation (scheduleProjection rows)).avg (activeDose (cellStake z) [])) := by
  have he : nestedPayoff (boardOnReward (b:=b) z) (fun _ => 1) (fun _ => 1) =
    (fun rows => activeDose (cellStake z) [] (deckCellPayloads rows)) := by
    funext rows
    simpa [boardOnReward] using nestedOn_as_activeDose z [] rows
  rw [he, online_deck_schedule_first]
  simp_rw [deck_payload_projection]

private theorem cell_observation_time_projection {b : ℕ} (sched : List (Fin (b*b))) (f : List (Fin 3) → ℝ) :
    (lotteryTraverse cellBlockObservation sched).avg (fun obs => f (obs.flatMap Prod.snd)) =
      (lotteryTraverse cellTrial (sched.flatMap (List.replicate (b^6)))).avg f := by
  rw [show (fun obs : List (CellPayload b) => f (obs.flatMap Prod.snd)) =
      (fun obs => f (obs.map Prod.snd).flatten) from rfl]
  rw [traverse_projection _ _ Prod.snd (fun j k => by
      simpa only [avg_map] using cell_observation_projection (j,false) k)
      sched (fun l => f l.flatten)]
  exact (traverse_flatMap_average cellTrial (List.replicate (b^6)) sched f).symm

private theorem cell_observation_identity {b : ℕ} (cells : List (Fin (b*b))) :
    allLeaves (fun xs => xs.map Prod.fst = cells) (lotteryTraverse cellBlockObservation cells) := by
  have h := traverse_allLeaves_relation (@cellBlockObservation b) (fun j c => c.1 = j)
    (fun j => by unfold cellBlockObservation; rw [allLeaves_map]; induction
          (lotteryTraverse (fun _ : Unit => cellTrial j) (List.replicate (b^6) ())) <;>
        simp_all [allLeaves]) cells
  apply allLeaves_mono _ _ h
  intro ys hy
  clear h
  induction hy with
  | nil => rfl
  | cons h _ ih => simp [h,ih]

def singleOnStake {T b : ℕ} (z : TernaryFractional T) (j k : Fin (b*b))
    (hist : List (Fin 3)) : ℝ :=
  if j = k then cellStake z k hist else 0

private theorem predictable_zero {β : Type} (X : β → ℝ) (ys : List β) :
    predictableSum (fun _ => 0) X ys = 0 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [predictableSum,ih]

private theorem singleOn_absent {T b : ℕ} (z : TernaryFractional T) (j : Fin (b*b))
    (hist : List (Fin 3)) (xs : List (CellPayload b)) (ha : j ∉ xs.map Prod.fst) :
    activeDose (singleOnStake z j) hist xs = 0 := by
  induction xs generalizing hist with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,ys⟩
    simp only [List.map_cons,Prod.fst,List.mem_cons,not_or] at ha
    simp [activeDose,singleOnStake,ha.1,predictable_zero,ih _ ha.2]

private theorem activeDose_sum {b : ℕ} {I : Type} (S : Finset I)
    (A : I → Fin (b*b) → List (Fin 3) → ℝ) (hist : List (Fin 3)) (obs : List (CellPayload b)) :
    activeDose (fun j hs => ∑ i ∈ S, A i j hs) hist obs =
      ∑ i ∈ S, activeDose (A i) hist obs := by
  induction obs generalizing hist with
  | nil => simp [activeDose]
  | cons x xs ih =>
    rcases x with ⟨j,ys⟩
    simp only [activeDose,ih,predictable_sum_stakes,sum_add_distrib]

theorem activeDose_split_on {T b : ℕ} (z : TernaryFractional T)
    (hist : List (Fin 3)) (obs : List (CellPayload b)) :
    activeDose (cellStake z) hist obs =
      ∑ j : Fin (b*b), activeDose (singleOnStake z j) hist obs := by
  classical
  rw [← activeDose_sum]
  congr 1
  funext k hs
  simp [singleOnStake]

private theorem singleOn_absent_average {T b : ℕ} (z : TernaryFractional T)
    (j : Fin (b*b)) (hist : List (Fin 3)) (cells : List (Fin (b*b))) (ha : j ∉ cells) :
    (lotteryTraverse cellBlockObservation cells).avg (activeDose (singleOnStake z j) hist) = 0 := by
  rw [← avg_const (lotteryTraverse cellBlockObservation cells) 0]
  apply avg_congr_leaves
  apply allLeaves_mono _ _ (cell_observation_identity cells)
  intro obs h
  exact singleOn_absent z j hist obs (by simpa [h] using ha)

private theorem singleOn_present_average {T b : ℕ} (z : TernaryFractional T)
    (j : Fin (b*b)) (pre post : List (Fin (b*b))) (hpre : j ∉ pre) (hpost : j ∉ post) :
    (lotteryTraverse cellBlockObservation (pre++j::post)).avg (activeDose (singleOnStake z j) []) =
    (lotteryTraverse cellTrial (pre.flatMap (List.replicate (b^6)))).avg (fun hist =>
      (lotteryTraverse (fun _ : Unit => cellTrial j) (List.replicate (b^6) ())).avg
        (predictableSum (fun short => cellStake z j (hist++short)) (fun _ => 1))) := by
  let Q := lotteryTraverse (fun _ : Unit => cellTrial j) (List.replicate (b^6) ())
  rw [traverse_append_average, ← cell_observation_time_projection]
  apply avg_congr_leaves
  apply allLeaves_mono _ _ (cell_observation_identity pre)
  intro obs he
  have hzero := singleOn_absent z j [] obs (by simpa [he] using hpre)
  simp only [activeDose_append, List.nil_append, hzero, zero_add]
  simp only [lotteryTraverse, avg_bind, avg_map, cellBlockObservation, activeDose, singleOnStake, if_true,
    avg_add,avg_const]
  let Q := lotteryTraverse (fun _ : Unit => cellTrial j) (List.replicate (b^6) ())
  let P := lotteryTraverse cellBlockObservation post
  let G := fun ys => predictableSum (fun h => cellStake z j (obs.flatMap Prod.snd ++ h))
    (fun _ => 1) ys
  change Q.avg G + Q.avg (fun ys => P.avg (activeDose (singleOnStake z j) (obs.flatMap Prod.snd ++ ys))) =
    Q.avg G
  have hz (ys : List (Fin 3)) : P.avg (activeDose (singleOnStake z j) (obs.flatMap Prod.snd ++ ys)) = 0 :=
    singleOn_absent_average z j _ post hpost
  rw [funext hz, avg_const, add_zero]

theorem singleOn_matches_noise_mass {T b : ℕ} (z : TernaryFractional T)
    (cells : List (Fin (b*b))) (hN : cells.Nodup) (hcap : cells.length*b^6 ≤ T) (j : Fin (b*b)) :
    (lotteryTraverse cellBlockObservation cells).avg (activeDose (singleOnStake z j) []) =
      squareNoiseCellMass z cells j := by
  by_cases hj : j ∈ cells
  · let k := cells.idxOf j
    have hk : k < cells.length := List.idxOf_lt_length_iff.mpr hj
    let pre := cells.take k
    let post := cells.drop (k+1)
    have hd : cells.drop k = j :: post := by
      rw [List.drop_eq_getElem_cons hk]
      rw [List.getElem_idxOf hk]
    have hs : cells = pre ++ j :: post := by
      exact (List.take_append_drop k cells).symm.trans (congrArg (List.append pre) hd)
    have hn := List.nodup_append.mp (hs ▸ hN)
    have hpre : j ∉ pre := fun h => hn.2.2 h (by simp)
    have hpost : j ∉ post := (List.nodup_cons.mp hn.2.1).1
    nth_rewrite 1 [hs]
    rw [singleOn_present_average z j pre post hpre hpost]
    unfold squareNoiseCellMass conditionalBlockMass
    rw [concrete_lead_projection cells j hcap]
    congr 1
    funext hist
    exact (concrete_block_projection cells j hcap hj _).symm
  · rw [singleOn_absent_average z j [] cells hj]
    have h0 : cellBlock T b cells j = [] :=
      List.length_eq_zero_iff.mp (by simpa [hj] using concrete_cell_block_length T b cells j hcap)
    simp [squareNoiseCellMass,conditionalBlockMass,h0,lotteryTraverse,Lottery.avg,predictableSum,avg_const]

theorem online_on_mass_matches_joint_noise {T : ℕ} (_hT : 1 ≤ T) (hb : 1 ≤ squareSide T)
    (z : TernaryFractional T) :
    (onlineBlockDeck (squareSide T) hb).avg (nestedPayoff (boardOnReward z) (fun _ => 1) (fun _ => 1)) =
      ∑ j : Fin (squareSide T*squareSide T), averagedNoiseMass (squareSide T) hb z j := by
  let b := squareSide T
  rw [online_on_mass_projected]
  change _ = ∑ j : Fin (b*b), (squareLatentSchedule b hb).avg
    (fun rs => squareNoiseCellMass z (scheduleProjection rs) j)
  rw [← avg_finset]
  apply avg_congr_leaves
  apply allLeaves_mono _ _ (square_latent_schedule_valid b hb)
  intro rows hv
  let cells := scheduleProjection rows
  have hc' : cells.length ≤ b*b := by
    have q : rows.length ≤ b := by simpa using traceLength hv.1
    have r (w : VisitedRow b) (hw : w ∈ rows) : w.cells.length ≤ b := by
      simpa [rowCells] using traceLength (hv.2 w hw)
    have hh : cells.length ≤ rows.length*b := by
      change (scheduleProjection rows).length ≤ _
      clear q hv cells
      induction rows with
      | nil => simp [scheduleProjection]
      | cons v vs ih =>
        have hp := r v (by simp)
        have ht := ih (fun w h => r w (List.mem_cons.mpr (.inr h)))
        simp only [scheduleProjection,List.map_cons,List.flatten_cons,List.length_append,
          List.length_map,List.length_cons,Nat.add_mul,one_mul] at *
        omega
    exact hh.trans (Nat.mul_le_mul_right _ q)
  have hcap := (Nat.mul_le_mul_right (b^6) hc').trans
    (by simpa [b,pow_two] using active_length_le_T T)
  rw [show activeDose (cellStake (b:=b) z) [] =
    (fun xs => ∑ j : Fin (b*b), activeDose (singleOnStake z j) [] xs) from
      funext (activeDose_split_on z []), avg_finset]
  apply sum_congr rfl
  intro j _
  exact singleOn_matches_noise_mass z cells (valid_schedule_nodup hv.1 hv.2) hcap j

private theorem traceScore_mono_one {α : Type} (U V : List α → α → ℝ)
    (h : ∀ a b, U a b ≤ V a b) (xs : List (α × Bool)) :
    traceScore U (fun _ => 1) xs ≤ traceScore V (fun _ => 1) xs := by
  induction xs generalizing U V with
  | nil => exact le_rfl
  | cons a as ih =>
    rcases a with ⟨x,m⟩
    simp only [traceScore, one_mul]
    exact add_le_add (h [] x) (ih _ _ (fun _ _ => h _ _))

private theorem nestedPayoff_mono_one {b : ℕ} (U V : PredictableBlockReward b)
    (h : ∀ h r cs c, U h r cs c ≤ V h r cs c) (xs : List (ObservedRow b)) :
    nestedPayoff U (fun _ => 1) (fun _ => 1) xs ≤
      nestedPayoff V (fun _ => 1) (fun _ => 1) xs := by
  induction xs generalizing U V with
  | nil => exact le_rfl
  | cons a as ih =>
    rcases a with ⟨v,m⟩
    simp only [nestedPayoff, one_mul]
    exact add_le_add (traceScore_mono_one _ _ (fun _ _ => h _ _ _ _) _)
      (ih _ _ (fun _ _ _ _ => h _ _ _ _))

private theorem nestedPayoff_sum {b : ℕ} {α : Type} (s : Finset α)
    (U : α → PredictableBlockReward b) (rows : List (ObservedRow b)) :
    nestedPayoff (fun h r cs c => ∑ p ∈ s, U p h r cs c) (fun _ => 1) (fun _ => 1) rows =
    ∑ p ∈ s, nestedPayoff (U p) (fun _ => 1) (fun _ => 1) rows := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using nestedPayoff_scale (b:=b) (fun _ _ _ _ => 0) (fun _ => 1) (fun _ => 1) 0 rows
  | insert p s hp ih =>
    simp only [sum_insert hp, nestedPayoff_add, ih]

private theorem nestedPayoff_sub {b : ℕ} (U V : PredictableBlockReward b)
    (xs : List (ObservedRow b)) :
    nestedPayoff (fun h r cs c => U h r cs c-V h r cs c) (fun _ => 1) (fun _ => 1) xs =
    nestedPayoff U (fun _ => 1) (fun _ => 1) xs -
      nestedPayoff V (fun _ => 1) (fun _ => 1) xs := by
  rw [show (fun h r cs c => U h r cs c-V h r cs c) =
    (fun h r cs c => U h r cs c + -(1:ℝ)*V h r cs c) by funext h r cs c; ring]
  rw [nestedPayoff_add,nestedPayoff_scale]
  ring

private theorem avg_sub {α : Type} (Q : Lottery α) (f g : α → ℝ) :
    Q.avg (fun x => f x-g x) = Q.avg f-Q.avg g := by
  rw [show (fun x => f x-g x) = (fun x => f x+-(1:ℝ)*g x) by funext x; ring,
    avg_add,avg_mul]
  ring

theorem online_on_off_conservation {T b : ℕ} (hb : 1 ≤ b) (z : TernaryFractional T) :
    (1/(16*((b*b : ℕ):ℝ))) *
      ((onlineBlockDeck b hb).avg (nestedPayoff (boardTotalReward z) (fun _ => 1) (fun _ => 1)) -
       (onlineBlockDeck b hb).avg (nestedPayoff (boardOnReward z) (fun _ => 1) (fun _ => 1))) ≤
    squareDistance b hb z := by
  let a : ℝ := 1/(16*((b*b : ℕ):ℝ))
  let Q := onlineBlockDeck b hb
  have hpoint (rs : List (ObservedRow b)) :
      a*(nestedPayoff (boardTotalReward z) (fun _ => 1) (fun _ => 1) rs -
         nestedPayoff (boardOnReward z) (fun _ => 1) (fun _ => 1) rs) ≤
      ∑ p ∈ z.support, nestedPayoff (driftDistanceMass z p) (fun _ => 1) (fun _ => 1) rs := by
    have hp := nestedPayoff_mono_one
      (fun h r cs c => a * (boardTotalReward z h r cs c - boardOnReward z h r cs c))
      (fun h r cs c => ∑ p ∈ z.support, driftDistanceMass z p h r cs c)
      (on_off_block_distance z) rs
    rw [nestedPayoff_scale,nestedPayoff_sub,nestedPayoff_sum] at hp
    exact hp
  have h := avg_mono Q hpoint
  rw [avg_mul,avg_sub,avg_finset] at h
  exact h

theorem ternary_five_eighths_law_lower (T : ℕ) (hT : 1 ≤ T) (z : TernaryFractional T) :
    (2 : ℝ) ^ (-(19 : ℤ)) * (T : ℝ) ^ ((5 : ℝ) / 8) ≤
      (squareSweepLaw T hT).ev (ternaryCalibrationError z) := by
  let b := squareSide T
  have hb : 1 ≤ b := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hT : (1:ℝ) ≤ T) (by norm_num : (0:ℝ) ≤ 1 / 8))
  let M := ∑ j : Fin (b*b), averagedNoiseMass b hb z j
  by_cases hM : (b : ℝ)^8 / 8 ≤ M
  · exact square_law_noise_case hT z hb hM
  · apply square_law_drift_case hT hb z
    have h := online_on_off_conservation hb z
    rw [online_total_active_mass_expected hT hb, online_on_mass_matches_joint_noise hT hb] at h
    change (1/(16*((b*b : ℕ):ℝ))) * ((b:ℝ)^6 * expectedVisited b - M) ≤ squareDistance b hb z at h
    have hx : (0:ℝ) < b := by exact_mod_cast (Nat.succ_le_iff.mp hb)
    have hN := expected_visited_cells_ge b hb
    have hA := mul_le_mul_of_nonneg_left hN (show (0:ℝ) ≤ (b:ℝ)^6 by positivity)
    push_cast at hA
    have he : (b:ℝ)^8/4 ≤ (b:ℝ)^6 * expectedVisited b := by nlinarith only [hA]
    have hgap : (b:ℝ)^8/8 ≤ (b:ℝ)^6*expectedVisited b - M := by linarith
    calc
      _ = (1/(16*((b*b : ℕ):ℝ))) * ((b:ℝ)^8/8) := by
        push_cast
        field_simp
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hgap (by positivity)).trans h

theorem ternary_five_eighths_lower (T : ℕ) (hT : 1 ≤ T) :
    (2 : ℝ) ^ (-(19 : ℤ)) * (T : ℝ) ^ ((5 : ℝ) / 8) ≤ F3 T :=
  ternary_fractional_law_lower (squareSweepLaw T hT) (ternary_five_eighths_law_lower T hT)

theorem binary_vs_ternary_separation
    (upper : UpperBound sStar) (hcap : g_of_s_real sStar ≤ 605391 / 1000000) :
    (fun T : ℕ => V T) =o[atTop] (fun T : ℕ => F3 T) := by
  apply binary_vs_ternary_separation_of_power_lower upper hcap
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact ternary_five_eighths_lower T hT

end OneExponent.Multiclass
