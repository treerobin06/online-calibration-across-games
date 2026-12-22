import OneExponent.HeatThreeFifths
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

/-!
# Unconditional Exact-Integer Finite Obstructions (`n ≤ 73`, `α(2) ∈ (0.0551, 0.0552)`)

Proves unconditionally via exact integer/rational arithmetic (zero `native_decide`,
zero `sorry`, zero custom axioms):
1. Exact Fekete witness for `M_2(3) = 17/16`:
   `17^200 > 16^200 * 3^11`, `17^10000 > 16^10000 * 3^551`, and `17^10000 < 16^10000 * 3^552`,
   yielding `551/10000 < log(17/16) / log 3 < 552/10000`.
2. Exact threshold power inequality `(96/125)^800 * 4^153 > 1`, yielding
   `4^(-s/2) < 96/125` for all `s ≥ 153/400 = 0.3825`.
3. Exact Catalan/Heat finite no-go for ALL `2 ≤ n ≤ 73`:
   `(1 + (96/125) * (H(n) - 1))^400 < n^153`, where
   `H(n) = 2 * (2*n - 1) * Nat.choose (2*n - 2) (n - 1) / (3 * 4^(n - 1))`.
4. Direct terminal-revelation bridge to `OneExponent.Heat`:
   for every word `w : Word n` and `s ≥ 0`, `crossChargePow s w ≤ 4^(-s/2) * crossCharge w`,
   and no finite tree on `2 ≤ n ≤ 73` satisfying `M_1(n) ≤ H(n)` and
   `M_{1+s/2}(n) - 1 ≤ 4^(-s/2) * (M_1(n) - 1)` can reach rate `≥ 153/400`.
-/

namespace OneExponent.FiniteNoGo73

noncomputable section

/-! ## 1. Exact Integer Fekete Witnesses for `M_2(3) = 17 / 16` -/

theorem fekete_alpha2_gt_0055 : (17 : ℕ) ^ 200 > 16 ^ 200 * 3 ^ 11 := by
  norm_num

theorem fekete_alpha2_gt_00551 : (17 : ℕ) ^ 10000 > 16 ^ 10000 * 3 ^ 551 := by
  have h1 : 429 * (16 : ℕ) ^ 100 < 17 ^ 100 := by norm_num
  have h2 : (3 : ℕ) ^ 551 < 429 ^ 100 := by norm_num
  have h1p : (429 * (16 : ℕ) ^ 100) ^ 100 < (17 ^ 100) ^ 100 :=
    Nat.pow_lt_pow_left h1 (by decide)
  have hmul : (16 : ℕ) ^ 10000 * 3 ^ 551 < (16 : ℕ) ^ 10000 * 429 ^ 100 :=
    Nat.mul_lt_mul_of_pos_left h2 (by positivity)
  have heq1 : (429 * (16 : ℕ) ^ 100) ^ 100 = (16 : ℕ) ^ 10000 * 429 ^ 100 := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have heq2 : ((17 : ℕ) ^ 100) ^ 100 = 17 ^ 10000 := by rw [← pow_mul]
  omega

theorem fekete_alpha2_lt_00552 : (17 : ℕ) ^ 10000 < 16 ^ 10000 * 3 ^ 552 := by
  have h1 : (17 : ℕ) ^ 100 < 430 * 16 ^ 100 := by norm_num
  have h2 : (430 : ℕ) ^ 100 < 3 ^ 552 := by norm_num
  have h1p : ((17 : ℕ) ^ 100) ^ 100 < (430 * 16 ^ 100) ^ 100 :=
    Nat.pow_lt_pow_left h1 (by decide)
  have hmul : (16 : ℕ) ^ 10000 * 430 ^ 100 < (16 : ℕ) ^ 10000 * 3 ^ 552 :=
    Nat.mul_lt_mul_of_pos_left h2 (by positivity)
  have heq1 : (430 * (16 : ℕ) ^ 100) ^ 100 = (16 : ℕ) ^ 10000 * 430 ^ 100 := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have heq2 : ((17 : ℕ) ^ 100) ^ 100 = 17 ^ 10000 := by rw [← pow_mul]
  omega

theorem fekete_alpha2_log_gt : (551 : ℝ) / 10000 < Real.log (17 / 16) / Real.log 3 := by
  have hnat : ((16 : ℝ) ^ 10000) * (3 : ℝ) ^ 551 < (17 : ℝ) ^ 10000 := by
    exact_mod_cast fekete_alpha2_gt_00551
  have hdiv : (3 : ℝ) ^ 551 < ((17 : ℝ) / 16) ^ 10000 := by
    rw [div_pow, lt_div_iff₀ (by positivity : (0 : ℝ) < (16 : ℝ) ^ 10000)]
    linarith
  have hlog := Real.log_lt_log (by positivity) hdiv
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) hlog3]
  push_cast at hlog
  linarith

theorem fekete_alpha2_log_lt : Real.log (17 / 16) / Real.log 3 < (552 : ℝ) / 10000 := by
  have hnat : (17 : ℝ) ^ 10000 < ((16 : ℝ) ^ 10000) * (3 : ℝ) ^ 552 := by
    exact_mod_cast fekete_alpha2_lt_00552
  have hdiv : ((17 : ℝ) / 16) ^ 10000 < (3 : ℝ) ^ 552 := by
    rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (16 : ℝ) ^ 10000)]
    linarith
  have hlog := Real.log_lt_log (by positivity) hdiv
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ hlog3 (by norm_num)]
  push_cast at hlog
  linarith

/-! ## 2. Exact Threshold Power Inequality `(96/125)^800 * 4^153 > 1` -/

theorem threshold_pow_gt_one : ((96 : ℝ) / 125) ^ 800 * (4 : ℝ) ^ 153 > 1 := by
  have h1 : (2596 : ℝ) / 100000000 ≤ ((96 : ℝ) / 125) ^ 40 := by norm_num
  have h2 : (1 : ℝ) < ((2596 : ℝ) / 100000000) ^ 20 * (4 : ℝ) ^ 153 := by norm_num
  have h1p : ((2596 : ℝ) / 100000000) ^ 20 ≤ (((96 : ℝ) / 125) ^ 40) ^ 20 :=
    pow_le_pow_left₀ (by norm_num) h1 20
  rw [← pow_mul] at h1p
  have hmul : ((2596 : ℝ) / 100000000) ^ 20 * (4 : ℝ) ^ 153 ≤
      ((96 : ℝ) / 125) ^ 800 * (4 : ℝ) ^ 153 :=
    mul_le_mul_of_nonneg_right h1p (by positivity)
  linarith

theorem four_rpow_neg_half_lt_96_125 {s : ℝ} (hs : (153 : ℝ) / 400 ≤ s) :
    (4 : ℝ) ^ (-(s / 2)) < (96 : ℝ) / 125 := by
  have hmono : (4 : ℝ) ^ (-(s / 2)) ≤ (4 : ℝ) ^ (-((153 : ℝ) / 800)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hstrict : (4 : ℝ) ^ (-((153 : ℝ) / 800)) < (96 : ℝ) / 125 := by
    have hpow : ((4 : ℝ) ^ (-((153 : ℝ) / 800))) ^ (800 : ℕ) < ((96 : ℝ) / 125) ^ (800 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hexp : (-((153 : ℝ) / 800)) * (800 : ℕ) = -(153 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num), show (153 : ℝ) = ((153 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, inv_lt_iff_one_lt_mul₀ (by positivity)]
      linarith [threshold_pow_gt_one]
    by_contra hge
    push_neg at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 96 / 125) hge 800
    linarith
  exact lt_of_le_of_lt hmono hstrict

/-! ## 3. Exact Catalan/Heat Upper Bound `H(n)` and Finite No-Go for `2 ≤ n ≤ 73` -/

/-- Exact Catalan/Heat upper bound `H(n)` in `ℝ`. -/
def heatCatalanH (n : ℕ) : ℝ :=
  (2 * (2 * (n : ℝ) - 1) * (Nat.choose (2 * n - 2) (n - 1) : ℝ)) / (3 * (4 : ℝ) ^ (n - 1))

private theorem choose_step {k k' c c' : ℕ} (hk : k' = k + 1) (h : Nat.choose (2 * k) k = c)
    (heq : k' * c' = 2 * (2 * k + 1) * c) :
    Nat.choose (2 * k') k' = c' := by
  subst hk
  have hrec : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k := by
    have h1 := Nat.succ_mul_choose_eq (2 * k + 1) k
    have h2 := Nat.succ_mul_choose_eq (2 * k) k
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      simpa [show 2 * k + 1 - k = k + 1 by omega] using this
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    have h1' : (2 * k + 2) * Nat.choose (2 * k + 1) k =
        Nat.choose (2 * k + 1 + 1) (k + 1) * (k + 1) := by
      simpa [Nat.succ_eq_add_one] using h1
    have h2' : (2 * k + 1) * Nat.choose (2 * k) k =
        Nat.choose (2 * k + 1) (k + 1) * (k + 1) := by
      simpa [Nat.succ_eq_add_one] using h2
    rw [hsym] at h2'
    nlinarith
  rw [h] at hrec
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (hrec.trans heq.symm)

private theorem cb0 : Nat.choose (2 * 0) 0 = 1 := rfl
private theorem cb1 : Nat.choose (2 * 1) 1 = 2 := choose_step rfl cb0 (by norm_num)
private theorem cb2 : Nat.choose (2 * 2) 2 = 6 := choose_step rfl cb1 (by norm_num)
private theorem cb3 : Nat.choose (2 * 3) 3 = 20 := choose_step rfl cb2 (by norm_num)
private theorem cb4 : Nat.choose (2 * 4) 4 = 70 := choose_step rfl cb3 (by norm_num)
private theorem cb5 : Nat.choose (2 * 5) 5 = 252 := choose_step rfl cb4 (by norm_num)
private theorem cb6 : Nat.choose (2 * 6) 6 = 924 := choose_step rfl cb5 (by norm_num)
private theorem cb7 : Nat.choose (2 * 7) 7 = 3432 := choose_step rfl cb6 (by norm_num)
private theorem cb8 : Nat.choose (2 * 8) 8 = 12870 := choose_step rfl cb7 (by norm_num)
private theorem cb9 : Nat.choose (2 * 9) 9 = 48620 := choose_step rfl cb8 (by norm_num)
private theorem cb10 : Nat.choose (2 * 10) 10 = 184756 := choose_step rfl cb9 (by norm_num)
private theorem cb11 : Nat.choose (2 * 11) 11 = 705432 := choose_step rfl cb10 (by norm_num)
private theorem cb12 : Nat.choose (2 * 12) 12 = 2704156 := choose_step rfl cb11 (by norm_num)
private theorem cb13 : Nat.choose (2 * 13) 13 = 10400600 := choose_step rfl cb12 (by norm_num)
private theorem cb14 : Nat.choose (2 * 14) 14 = 40116600 := choose_step rfl cb13 (by norm_num)
private theorem cb15 : Nat.choose (2 * 15) 15 = 155117520 := choose_step rfl cb14 (by norm_num)
private theorem cb16 : Nat.choose (2 * 16) 16 = 601080390 := choose_step rfl cb15 (by norm_num)
private theorem cb17 : Nat.choose (2 * 17) 17 = 2333606220 := choose_step rfl cb16 (by norm_num)
private theorem cb18 : Nat.choose (2 * 18) 18 = 9075135300 := choose_step rfl cb17 (by norm_num)
private theorem cb19 : Nat.choose (2 * 19) 19 = 35345263800 := choose_step rfl cb18 (by norm_num)
private theorem cb20 : Nat.choose (2 * 20) 20 = 137846528820 := choose_step rfl cb19 (by norm_num)
private theorem cb21 : Nat.choose (2 * 21) 21 = 538257874440 := choose_step rfl cb20 (by norm_num)
private theorem cb22 : Nat.choose (2 * 22) 22 = 2104098963720 := choose_step rfl cb21 (by norm_num)
private theorem cb23 : Nat.choose (2 * 23) 23 = 8233430727600 := choose_step rfl cb22 (by norm_num)
private theorem cb24 : Nat.choose (2 * 24) 24 = 32247603683100 := choose_step rfl cb23 (by norm_num)
private theorem cb25 : Nat.choose (2 * 25) 25 = 126410606437752 := choose_step rfl cb24 (by norm_num)
private theorem cb26 : Nat.choose (2 * 26) 26 = 495918532948104 := choose_step rfl cb25 (by norm_num)
private theorem cb27 : Nat.choose (2 * 27) 27 = 1946939425648112 := choose_step rfl cb26 (by norm_num)
private theorem cb28 : Nat.choose (2 * 28) 28 = 7648690600760440 := choose_step rfl cb27 (by norm_num)
private theorem cb29 : Nat.choose (2 * 29) 29 = 30067266499541040 := choose_step rfl cb28 (by norm_num)
private theorem cb30 : Nat.choose (2 * 30) 30 = 118264581564861424 := choose_step rfl cb29 (by norm_num)
private theorem cb31 : Nat.choose (2 * 31) 31 = 465428353255261088 := choose_step rfl cb30 (by norm_num)
private theorem cb32 : Nat.choose (2 * 32) 32 = 1832624140942590534 := choose_step rfl cb31 (by norm_num)
private theorem cb33 : Nat.choose (2 * 33) 33 = 7219428434016265740 := choose_step rfl cb32 (by norm_num)
private theorem cb34 : Nat.choose (2 * 34) 34 = 28453041475240576740 := choose_step rfl cb33 (by norm_num)
private theorem cb35 : Nat.choose (2 * 35) 35 = 112186277816662845432 := choose_step rfl cb34 (by norm_num)
private theorem cb36 : Nat.choose (2 * 36) 36 = 442512540276836779204 := choose_step rfl cb35 (by norm_num)
private theorem cb37 : Nat.choose (2 * 37) 37 = 1746130564335626209832 := choose_step rfl cb36 (by norm_num)
private theorem cb38 : Nat.choose (2 * 38) 38 = 6892620648693261354600 := choose_step rfl cb37 (by norm_num)
private theorem cb39 : Nat.choose (2 * 39) 39 = 27217014869199032015600 := choose_step rfl cb38 (by norm_num)
private theorem cb40 : Nat.choose (2 * 40) 40 = 107507208733336176461620 := choose_step rfl cb39 (by norm_num)
private theorem cb41 : Nat.choose (2 * 41) 41 = 424784580848791721628840 := choose_step rfl cb40 (by norm_num)
private theorem cb42 : Nat.choose (2 * 42) 42 = 1678910486211891090247320 := choose_step rfl cb41 (by norm_num)
private theorem cb43 : Nat.choose (2 * 43) 43 = 6637553085023755473070800 := choose_step rfl cb42 (by norm_num)
private theorem cb44 : Nat.choose (2 * 44) 44 = 26248505381684851188961800 := choose_step rfl cb43 (by norm_num)
private theorem cb45 : Nat.choose (2 * 45) 45 = 103827421287553411369671120 := choose_step rfl cb44 (by norm_num)
private theorem cb46 : Nat.choose (2 * 46) 46 = 410795449442059149332177040 := choose_step rfl cb45 (by norm_num)
private theorem cb47 : Nat.choose (2 * 47) 47 = 1625701140345170250548615520 := choose_step rfl cb46 (by norm_num)
private theorem cb48 : Nat.choose (2 * 48) 48 = 6435067013866298908421603100 := choose_step rfl cb47 (by norm_num)
private theorem cb49 : Nat.choose (2 * 49) 49 = 25477612258980856902730428600 := choose_step rfl cb48 (by norm_num)
private theorem cb50 : Nat.choose (2 * 50) 50 = 100891344545564193334812497256 := choose_step rfl cb49 (by norm_num)
private theorem cb51 : Nat.choose (2 * 51) 51 = 399608854866744452032002440112 := choose_step rfl cb50 (by norm_num)
private theorem cb52 : Nat.choose (2 * 52) 52 = 1583065848125949175357548128136 := choose_step rfl cb51 (by norm_num)
private theorem cb53 : Nat.choose (2 * 53) 53 = 6272525058612251449529907677520 := choose_step rfl cb52 (by norm_num)
private theorem cb54 : Nat.choose (2 * 54) 54 = 24857784491537440929618523018320 := choose_step rfl cb53 (by norm_num)
private theorem cb55 : Nat.choose (2 * 55) 55 = 98527218530093856775578873054432 := choose_step rfl cb54 (by norm_num)
private theorem cb56 : Nat.choose (2 * 56) 56 = 390590044887157789360330532465784 := choose_step rfl cb55 (by norm_num)
private theorem cb57 : Nat.choose (2 * 57) 57 = 1548655265692941410446222812934512 := choose_step rfl cb56 (by norm_num)
private theorem cb58 : Nat.choose (2 * 58) 58 = 6141219157058215937976400809912720 := choose_step rfl cb57 (by norm_num)
private theorem cb59 : Nat.choose (2 * 59) 59 = 24356699707654619143838606602026720 := choose_step rfl cb58 (by norm_num)
private theorem cb60 : Nat.choose (2 * 60) 60 = 96614908840363322603893139521372656 := choose_step rfl cb59 (by norm_num)
private theorem cb61 : Nat.choose (2 * 61) 61 = 383291933432261050330199012527412832 := choose_step rfl cb60 (by norm_num)
private theorem cb62 : Nat.choose (2 * 62) 62 = 1520803477811874490019821888415218656 := choose_step rfl cb61 (by norm_num)
private theorem cb63 : Nat.choose (2 * 63) 63 = 6034934435761406706427864636568328000 := choose_step rfl cb62 (by norm_num)
private theorem cb64 : Nat.choose (2 * 64) 64 = 23951146041928082866135587776380551750 := choose_step rfl cb63 (by norm_num)
private theorem cb65 : Nat.choose (2 * 65) 65 = 95067625827960698145584333020095113100 := choose_step rfl cb64 (by norm_num)
private theorem cb66 : Nat.choose (2 * 66) 66 = 377389666165540953244592352291892721700 := choose_step rfl cb65 (by norm_num)
private theorem cb67 : Nat.choose (2 * 67) 67 = 1498293301493043187508381577755872596600 := choose_step rfl cb66 (by norm_num)
private theorem cb68 : Nat.choose (2 * 68) 68 = 5949105755928259715106809205795376486500 := choose_step rfl cb67 (by norm_num)
private theorem cb69 : Nat.choose (2 * 69) 69 = 23623985175715118288974865541854103729000 := choose_step rfl cb68 (by norm_num)
private theorem cb70 : Nat.choose (2 * 70) 70 = 93820969697840041204785894580506297666600 := choose_step rfl cb69 (by norm_num)
private theorem cb71 : Nat.choose (2 * 71) 71 = 372641034574519600278163693967644731577200 := choose_step rfl cb70 (by norm_num)
private theorem cb72 : Nat.choose (2 * 72) 72 = 1480212998448786189993816895482588794876100 := choose_step rfl cb71 (by norm_num)

private theorem nogo_of_nat_witness {n m c p q : ℕ} (hn : 1 ≤ n) (hm : m = n - 1)
    (hc : Nat.choose (2 * m) m = c)
    (h1 : 100000 * (29 * (3 * 4 ^ (n - 1)) + 96 * (2 * (2 * n - 1) * c)) ≤
      125 * p * (3 * 4 ^ (n - 1)))
    (h2 : p ^ 20 * 10000 ≤ q * 100000 ^ 20)
    (h3 : q ^ 20 < n ^ 153 * 10000 ^ 20) :
    (1 + (96 / 125 : ℝ) * (heatCatalanH n - 1)) ^ 400 < (n : ℝ) ^ 153 := by
  have hchoose : Nat.choose (2 * n - 2) (n - 1) = c := by
    rw [show 2 * n - 2 = 2 * m by omega, ← hm, hc]
  have h1r : (100000 : ℝ) * (29 * (3 * (4 : ℝ) ^ (n - 1)) + 96 * (2 * (2 * (n : ℝ) - 1) * (c : ℝ))) ≤
      125 * (p : ℝ) * (3 * (4 : ℝ) ^ (n - 1)) := by
    have hnat : ((100000 * (29 * (3 * 4 ^ (n - 1)) + 96 * (2 * (2 * n - 1) * c)) : ℕ) : ℝ) ≤
        ((125 * p * (3 * 4 ^ (n - 1)) : ℕ) : ℝ) := Nat.cast_le.mpr h1
    have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      push_cast
      rfl
    push_cast at hnat
    rw [hsub] at hnat
    exact hnat
  have hden_pos : (0 : ℝ) < 3 * (4 : ℝ) ^ (n - 1) := by positivity
  have hu : 1 + (96 / 125 : ℝ) * (heatCatalanH n - 1) ≤ (p : ℝ) / 100000 := by
    unfold heatCatalanH
    rw [hchoose]
    have hident : 1 + (96 / 125 : ℝ) *
        ((2 * (2 * (n : ℝ) - 1) * (c : ℝ)) / (3 * (4 : ℝ) ^ (n - 1)) - 1) =
        (29 * (3 * (4 : ℝ) ^ (n - 1)) + 96 * (2 * (2 * (n : ℝ) - 1) * (c : ℝ))) /
        (125 * (3 * (4 : ℝ) ^ (n - 1))) := by
      field_simp [hden_pos.ne']
      ring
    rw [hident, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2r : ((p : ℝ) / 100000) ^ 20 ≤ (q : ℝ) / 10000 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hnat : ((p ^ 20 * 10000 : ℕ) : ℝ) ≤ ((q * 100000 ^ 20 : ℕ) : ℝ) := Nat.cast_le.mpr h2
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnat
  have h3r : ((q : ℝ) / 10000) ^ 20 < (n : ℝ) ^ 153 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    have hnat : ((q ^ 20 : ℕ) : ℝ) < ((n ^ 153 * 10000 ^ 20 : ℕ) : ℝ) := Nat.cast_lt.mpr h3
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnat
  have hH_nonneg : 0 ≤ heatCatalanH n := by
    unfold heatCatalanH
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2n : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
    positivity
  have hbase_nonneg : 0 ≤ 1 + (96 / 125 : ℝ) * (heatCatalanH n - 1) := by linarith
  have hp1 : (1 + (96 / 125 : ℝ) * (heatCatalanH n - 1)) ^ 20 ≤ ((p : ℝ) / 100000) ^ 20 :=
    pow_le_pow_left₀ hbase_nonneg hu 20
  have hp2 : ((1 + (96 / 125 : ℝ) * (heatCatalanH n - 1)) ^ 20) ^ 20 ≤ ((q : ℝ) / 10000) ^ 20 :=
    pow_le_pow_left₀ (pow_nonneg hbase_nonneg 20) (hp1.trans h2r) 20
  rw [← pow_mul] at hp2
  exact lt_of_le_of_lt hp2 h3r

private theorem nogo_2 : (1 + (96 / 125 : ℝ) * (heatCatalanH 2 - 1)) ^ 400 < (2 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 2) (c := 2) (p := 100000) (q := 10000) (by norm_num) rfl cb1 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_3 : (1 + (96 / 125 : ℝ) * (heatCatalanH 3 - 1)) ^ 400 < (3 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 3) (c := 6) (p := 119200) (q := 335371) (by norm_num) rfl cb2 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_4 : (1 + (96 / 125 : ℝ) * (heatCatalanH 4 - 1)) ^ 400 < (4 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 4) (c := 20) (p := 135200) (q := 4164222) (by norm_num) rfl cb3 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_5 : (1 + (96 / 125 : ℝ) * (heatCatalanH 5 - 1)) ^ 400 < (5 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 5) (c := 70) (p := 149200) (q := 29879716) (by norm_num) rfl cb4 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_6 : (1 + (96 / 125 : ℝ) * (heatCatalanH 6 - 1)) ^ 400 < (6 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 6) (c := 252) (p := 161800) (q := 151206460) (by norm_num) rfl cb5 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_7 : (1 + (96 / 125 : ℝ) * (heatCatalanH 7 - 1)) ^ 400 < (7 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 7) (c := 924) (p := 173350) (q := 600450098) (by norm_num) rfl cb6 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_8 : (1 + (96 / 125 : ℝ) * (heatCatalanH 8 - 1)) ^ 400 < (8 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 8) (c := 3432) (p := 184075) (q := 1994785410) (by norm_num) rfl cb7 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_9 : (1 + (96 / 125 : ℝ) * (heatCatalanH 9 - 1)) ^ 400 < (9 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 9) (c := 12870) (p := 194130) (q := 5779005275) (by norm_num) rfl cb8 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_10 : (1 + (96 / 125 : ℝ) * (heatCatalanH 10 - 1)) ^ 400 < (10 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 10) (c := 48620) (p := 203626) (q := 15019815660) (by norm_num) rfl cb9 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_11 : (1 + (96 / 125 : ℝ) * (heatCatalanH 11 - 1)) ^ 400 < (11 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 11) (c := 184756) (p := 212648) (q := 35745884580) (by norm_num) rfl cb10 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_12 : (1 + (96 / 125 : ℝ) * (heatCatalanH 12 - 1)) ^ 400 < (12 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 12) (c := 705432) (p := 221259) (q := 79071304644) (by norm_num) rfl cb11 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_13 : (1 + (96 / 125 : ℝ) * (heatCatalanH 13 - 1)) ^ 400 < (13 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 13) (c := 2704156) (p := 229511) (q := 164463718225) (by norm_num) rfl cb12 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_14 : (1 + (96 / 125 : ℝ) * (heatCatalanH 14 - 1)) ^ 400 < (14 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 14) (c := 10400600) (p := 237446) (q := 324561616443) (by norm_num) rfl cb13 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_15 : (1 + (96 / 125 : ℝ) * (heatCatalanH 15 - 1)) ^ 400 < (15 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 15) (c := 40116600) (p := 245098) (q := 612061903306) (by norm_num) rfl cb14 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_16 : (1 + (96 / 125 : ℝ) * (heatCatalanH 16 - 1)) ^ 400 < (16 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 16) (c := 155117520) (p := 252494) (q := 1109229086560) (by norm_num) rfl cb15 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_17 : (1 + (96 / 125 : ℝ) * (heatCatalanH 17 - 1)) ^ 400 < (17 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 17) (c := 601080390) (p := 259660) (q := 1941337551277) (by norm_num) rfl cb16 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_18 : (1 + (96 / 125 : ℝ) * (heatCatalanH 18 - 1)) ^ 400 < (18 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 18) (c := 2333606220) (p := 266615) (q := 3293757271079) (by norm_num) rfl cb17 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_19 : (1 + (96 / 125 : ℝ) * (heatCatalanH 19 - 1)) ^ 400 < (19 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 19) (c := 9075135300) (p := 273376) (q := 5435101934907) (by norm_num) rfl cb18 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_20 : (1 + (96 / 125 : ℝ) * (heatCatalanH 20 - 1)) ^ 400 < (20 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 20) (c := 35345263800) (p := 279960) (q := 8748220014075) (by norm_num) rfl cb19 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_21 : (1 + (96 / 125 : ℝ) * (heatCatalanH 21 - 1)) ^ 400 < (21 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 21) (c := 137846528820) (p := 286379) (q := 13766494481203) (by norm_num) rfl cb20 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_22 : (1 + (96 / 125 : ℝ) * (heatCatalanH 22 - 1)) ^ 400 < (22 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 22) (c := 538257874440) (p := 292645) (q := 21223752236023) (by norm_num) rfl cb21 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_23 : (1 + (96 / 125 : ℝ) * (heatCatalanH 23 - 1)) ^ 400 < (23 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 23) (c := 2104098963720) (p := 298769) (q := 32115202857348) (by norm_num) rfl cb22 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_24 : (1 + (96 / 125 : ℝ) * (heatCatalanH 24 - 1)) ^ 400 < (24 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 24) (c := 8233430727600) (p := 304759) (q := 47767311363299) (by norm_num) rfl cb23 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_25 : (1 + (96 / 125 : ℝ) * (heatCatalanH 25 - 1)) ^ 400 < (25 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 25) (c := 32247603683100) (p := 310625) (q := 69940401573444) (by norm_num) rfl cb24 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_26 : (1 + (96 / 125 : ℝ) * (heatCatalanH 26 - 1)) ^ 400 < (26 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 26) (c := 126410606437752) (p := 316373) (q := 100922559078937) (by norm_num) rfl cb25 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_27 : (1 + (96 / 125 : ℝ) * (heatCatalanH 27 - 1)) ^ 400 < (27 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 27) (c := 495918532948104) (p := 322011) (q := 143685899731686) (by norm_num) rfl cb26 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_28 : (1 + (96 / 125 : ℝ) * (heatCatalanH 28 - 1)) ^ 400 < (28 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 28) (c := 1946939425648112) (p := 327545) (q := 202031684813310) (by norm_num) rfl cb27 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_29 : (1 + (96 / 125 : ℝ) * (heatCatalanH 29 - 1)) ^ 400 < (29 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 29) (c := 7648690600760440) (p := 332980) (q := 280777937419071) (by norm_num) rfl cb28 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_30 : (1 + (96 / 125 : ℝ) * (heatCatalanH 30 - 1)) ^ 400 < (30 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 30) (c := 30067266499541040) (p := 338321) (q := 385992722288909) (by norm_num) rfl cb29 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_31 : (1 + (96 / 125 : ℝ) * (heatCatalanH 31 - 1)) ^ 400 < (31 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 31) (c := 118264581564861424) (p := 343573) (q := 525267513247817) (by norm_num) rfl cb30 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_32 : (1 + (96 / 125 : ℝ) * (heatCatalanH 32 - 1)) ^ 400 < (32 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 32) (c := 465428353255261088) (p := 348740) (q := 708003271235919) (by norm_num) rfl cb31 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_33 : (1 + (96 / 125 : ℝ) * (heatCatalanH 33 - 1)) ^ 400 < (33 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 33) (c := 1832624140942590534) (p := 353826) (q := 945790299463923) (by norm_num) rfl cb32 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_34 : (1 + (96 / 125 : ℝ) * (heatCatalanH 34 - 1)) ^ 400 < (34 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 34) (c := 7219428434016265740) (p := 358836) (q := 1252910756226563) (by norm_num) rfl cb33 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_35 : (1 + (96 / 125 : ℝ) * (heatCatalanH 35 - 1)) ^ 400 < (35 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 35) (c := 28453041475240576740) (p := 363772) (q := 1646589554909174) (by norm_num) rfl cb34 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_36 : (1 + (96 / 125 : ℝ) * (heatCatalanH 36 - 1)) ^ 400 < (36 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 36) (c := 112186277816662845432) (p := 368637) (q := 2147723958771023) (by norm_num) rfl cb35 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_37 : (1 + (96 / 125 : ℝ) * (heatCatalanH 37 - 1)) ^ 400 < (37 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 37) (c := 442512540276836779204) (p := 373435) (q := 2781636592548063) (by norm_num) rfl cb36 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_38 : (1 + (96 / 125 : ℝ) * (heatCatalanH 38 - 1)) ^ 400 < (38 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 38) (c := 1746130564335626209832) (p := 378168) (q := 3578454788315084) (by norm_num) rfl cb37 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_39 : (1 + (96 / 125 : ℝ) * (heatCatalanH 39 - 1)) ^ 400 < (39 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 39) (c := 6892620648693261354600) (p := 382838) (q := 4574048602182702) (by norm_num) rfl cb38 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_40 : (1 + (96 / 125 : ℝ) * (heatCatalanH 40 - 1)) ^ 400 < (40 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 40) (c := 27217014869199032015600) (p := 387449) (q := 5811535384999225) (by norm_num) rfl cb39 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_41 : (1 + (96 / 125 : ℝ) * (heatCatalanH 41 - 1)) ^ 400 < (41 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 41) (c := 107507208733336176461620) (p := 392002) (q := 7341176336904157) (by norm_num) rfl cb40 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_42 : (1 + (96 / 125 : ℝ) * (heatCatalanH 42 - 1)) ^ 400 < (42 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 42) (c := 424784580848791721628840) (p := 396500) (q := 9222822131992650) (by norm_num) rfl cb41 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_43 : (1 + (96 / 125 : ℝ) * (heatCatalanH 43 - 1)) ^ 400 < (43 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 43) (c := 1678910486211891090247320) (p := 400944) (q := 11525887482842769) (by norm_num) rfl cb42 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_44 : (1 + (96 / 125 : ℝ) * (heatCatalanH 44 - 1)) ^ 400 < (44 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 44) (c := 6637553085023755473070800) (p := 405336) (q := 14331892704393280) (by norm_num) rfl cb43 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_45 : (1 + (96 / 125 : ℝ) * (heatCatalanH 45 - 1)) ^ 400 < (45 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 45) (c := 26248505381684851188961800) (p := 409679) (q := 17736750415851711) (by norm_num) rfl cb44 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_46 : (1 + (96 / 125 : ℝ) * (heatCatalanH 46 - 1)) ^ 400 < (46 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 46) (c := 103827421287553411369671120) (p := 413973) (q := 21849441125822900) (by norm_num) rfl cb45 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_47 : (1 + (96 / 125 : ℝ) * (heatCatalanH 47 - 1)) ^ 400 < (47 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 47) (c := 410795449442059149332177040) (p := 418220) (q := 26797603301699785) (by norm_num) rfl cb46 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_48 : (1 + (96 / 125 : ℝ) * (heatCatalanH 48 - 1)) ^ 400 < (48 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 48) (c := 1625701140345170250548615520) (p := 422423) (q := 32730386286169721) (by norm_num) rfl cb47 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_49 : (1 + (96 / 125 : ℝ) * (heatCatalanH 49 - 1)) ^ 400 < (49 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 49) (c := 6435067013866298908421603100) (p := 426581) (q := 39813481816116496) (by norm_num) rfl cb48 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_50 : (1 + (96 / 125 : ℝ) * (heatCatalanH 50 - 1)) ^ 400 < (50 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 50) (c := 25477612258980856902730428600) (p := 430697) (q := 48243291889206728) (by norm_num) rfl cb49 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_51 : (1 + (96 / 125 : ℝ) * (heatCatalanH 51 - 1)) ^ 400 < (51 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 51) (c := 100891344545564193334812497256) (p := 434772) (q := 58241337695106642) (by norm_num) rfl cb50 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_52 : (1 + (96 / 125 : ℝ) * (heatCatalanH 52 - 1)) ^ 400 < (52 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 52) (c := 399608854866744452032002440112) (p := 438807) (q := 70060130099501827) (by norm_num) rfl cb51 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_53 : (1 + (96 / 125 : ℝ) * (heatCatalanH 53 - 1)) ^ 400 < (53 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 53) (c := 1583065848125949175357548128136) (p := 442804) (q := 83990604521300750) (by norm_num) rfl cb52 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_54 : (1 + (96 / 125 : ℝ) * (heatCatalanH 54 - 1)) ^ 400 < (54 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 54) (c := 6272525058612251449529907677520) (p := 446762) (q := 100351652662078109) (by norm_num) rfl cb53 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_55 : (1 + (96 / 125 : ℝ) * (heatCatalanH 55 - 1)) ^ 400 < (55 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 55) (c := 24857784491537440929618523018320) (p := 450684) (q := 119520610819500860) (by norm_num) rfl cb54 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_56 : (1 + (96 / 125 : ℝ) * (heatCatalanH 56 - 1)) ^ 400 < (56 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 56) (c := 98527218530093856775578873054432) (p := 454570) (q := 141910787128080769) (by norm_num) rfl cb55 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_57 : (1 + (96 / 125 : ℝ) * (heatCatalanH 57 - 1)) ^ 400 < (57 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 57) (c := 390590044887157789360330532465784) (p := 458422) (q := 167999903108109382) (by norm_num) rfl cb56 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_58 : (1 + (96 / 125 : ℝ) * (heatCatalanH 58 - 1)) ^ 400 < (58 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 58) (c := 1548655265692941410446222812934512) (p := 462239) (q := 198304102576546496) (by norm_num) rfl cb57 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_59 : (1 + (96 / 125 : ℝ) * (heatCatalanH 59 - 1)) ^ 400 < (59 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 59) (c := 6141219157058215937976400809912720) (p := 466024) (q := 233434834365353222) (by norm_num) rfl cb58 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_60 : (1 + (96 / 125 : ℝ) * (heatCatalanH 60 - 1)) ^ 400 < (60 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 60) (c := 24356699707654619143838606602026720) (p := 469777) (q := 274053279378526011) (by norm_num) rfl cb59 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_61 : (1 + (96 / 125 : ℝ) * (heatCatalanH 61 - 1)) ^ 400 < (61 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 61) (c := 96614908840363322603893139521372656) (p := 473498) (q := 320895021029759895) (by norm_num) rfl cb60 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_62 : (1 + (96 / 125 : ℝ) * (heatCatalanH 62 - 1)) ^ 400 < (62 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 62) (c := 383291933432261050330199012527412832) (p := 477189) (q := 374807677282800440) (by norm_num) rfl cb61 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_63 : (1 + (96 / 125 : ℝ) * (heatCatalanH 63 - 1)) ^ 400 < (63 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 63) (c := 1520803477811874490019821888415218656) (p := 480851) (q := 436727431277253985) (by norm_num) rfl cb62 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_64 : (1 + (96 / 125 : ℝ) * (heatCatalanH 64 - 1)) ^ 400 < (64 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 64) (c := 6034934435761406706427864636568328000) (p := 484483) (q := 507657555652373482) (by norm_num) rfl cb63 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_65 : (1 + (96 / 125 : ℝ) * (heatCatalanH 65 - 1)) ^ 400 < (65 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 65) (c := 23951146041928082866135587776380551750) (p := 488087) (q := 588768831476587496) (by norm_num) rfl cb64 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_66 : (1 + (96 / 125 : ℝ) * (heatCatalanH 66 - 1)) ^ 400 < (66 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 66) (c := 95067625827960698145584333020095113100) (p := 491663) (q := 681319055233946242) (by norm_num) rfl cb65 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_67 : (1 + (96 / 125 : ℝ) * (heatCatalanH 67 - 1)) ^ 400 < (67 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 67) (c := 377389666165540953244592352291892721700) (p := 495212) (q := 786725450290145322) (by norm_num) rfl cb66 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_68 : (1 + (96 / 125 : ℝ) * (heatCatalanH 68 - 1)) ^ 400 < (68 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 68) (c := 1498293301493043187508381577755872596600) (p := 498734) (q := 906524454879364361) (by norm_num) rfl cb67 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_69 : (1 + (96 / 125 : ℝ) * (heatCatalanH 69 - 1)) ^ 400 < (69 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 69) (c := 5949105755928259715106809205795376486500) (p := 502231) (q := 1042486205626244409) (by norm_num) rfl cb68 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_70 : (1 + (96 / 125 : ℝ) * (heatCatalanH 70 - 1)) ^ 400 < (70 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 70) (c := 23623985175715118288974865541854103729000) (p := 505702) (q := 1196446888301164165) (by norm_num) rfl cb69 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_71 : (1 + (96 / 125 : ℝ) * (heatCatalanH 71 - 1)) ^ 400 < (71 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 71) (c := 93820969697840041204785894580506297666600) (p := 509148) (q := 1370505689574425746) (by norm_num) rfl cb70 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_72 : (1 + (96 / 125 : ℝ) * (heatCatalanH 72 - 1)) ^ 400 < (72 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 72) (c := 372641034574519600278163693967644731577200) (p := 512570) (q := 1566980813733967976) (by norm_num) rfl cb71 (by norm_num) (by norm_num) (by norm_num)
private theorem nogo_73 : (1 + (96 / 125 : ℝ) * (heatCatalanH 73 - 1)) ^ 400 < (73 : ℝ) ^ 153 :=
  nogo_of_nat_witness (n := 73) (c := 1480212998448786189993816895482588794876100) (p := 515969) (q := 1788431004137418017) (by norm_num) rfl cb72 (by norm_num) (by norm_num) (by norm_num)

/-- Exact finite no-go for ALL `2 ≤ n ≤ 73`:
`(1 + (96/125) * (H(n) - 1)) ^ 400 < n ^ 153`. -/
theorem finite_nogo_le_73 :
    ∀ n : ℕ, 2 ≤ n → n ≤ 73 →
      (1 + (96 / 125 : ℝ) * (heatCatalanH n - 1)) ^ 400 < (n : ℝ) ^ 153 := by
  intro n hn2 hn73
  have hk : n - 2 < 72 := by omega
  have hne : n = (n - 2) + 2 := by omega
  rw [hne]
  generalize n - 2 = k at hk ⊢
  match k with
  | 0 => exact nogo_2
  | 1 => exact nogo_3
  | 2 => exact nogo_4
  | 3 => exact nogo_5
  | 4 => exact nogo_6
  | 5 => exact nogo_7
  | 6 => exact nogo_8
  | 7 => exact nogo_9
  | 8 => exact nogo_10
  | 9 => exact nogo_11
  | 10 => exact nogo_12
  | 11 => exact nogo_13
  | 12 => exact nogo_14
  | 13 => exact nogo_15
  | 14 => exact nogo_16
  | 15 => exact nogo_17
  | 16 => exact nogo_18
  | 17 => exact nogo_19
  | 18 => exact nogo_20
  | 19 => exact nogo_21
  | 20 => exact nogo_22
  | 21 => exact nogo_23
  | 22 => exact nogo_24
  | 23 => exact nogo_25
  | 24 => exact nogo_26
  | 25 => exact nogo_27
  | 26 => exact nogo_28
  | 27 => exact nogo_29
  | 28 => exact nogo_30
  | 29 => exact nogo_31
  | 30 => exact nogo_32
  | 31 => exact nogo_33
  | 32 => exact nogo_34
  | 33 => exact nogo_35
  | 34 => exact nogo_36
  | 35 => exact nogo_37
  | 36 => exact nogo_38
  | 37 => exact nogo_39
  | 38 => exact nogo_40
  | 39 => exact nogo_41
  | 40 => exact nogo_42
  | 41 => exact nogo_43
  | 42 => exact nogo_44
  | 43 => exact nogo_45
  | 44 => exact nogo_46
  | 45 => exact nogo_47
  | 46 => exact nogo_48
  | 47 => exact nogo_49
  | 48 => exact nogo_50
  | 49 => exact nogo_51
  | 50 => exact nogo_52
  | 51 => exact nogo_53
  | 52 => exact nogo_54
  | 53 => exact nogo_55
  | 54 => exact nogo_56
  | 55 => exact nogo_57
  | 56 => exact nogo_58
  | 57 => exact nogo_59
  | 58 => exact nogo_60
  | 59 => exact nogo_61
  | 60 => exact nogo_62
  | 61 => exact nogo_63
  | 62 => exact nogo_64
  | 63 => exact nogo_65
  | 64 => exact nogo_66
  | 65 => exact nogo_67
  | 66 => exact nogo_68
  | 67 => exact nogo_69
  | 68 => exact nogo_70
  | 69 => exact nogo_71
  | 70 => exact nogo_72
  | 71 => exact nogo_73
  | _ + 72 => omega

/-! ## 4. Direct Bridge to `OneExponent.HeatThreeFifths` and Terminal-Revelation No-Go -/

/-- Power-weighted strict cross-charge on a binary word tree `w : Word n`. -/
def crossChargePow {n : ℕ} (s : ℝ) : Word n → ℝ
  | .stop => 0
  | .emit i w => (Heat.strictU i w * Heat.strictD i w) ^ (1 + s / 2) + crossChargePow s w
  | .mix p u v => (1 - p.val) * crossChargePow s u + p.val * crossChargePow s v

/-- Unconditional terminal-revelation contraction for every word tree `w : Word n`
and `s ≥ 0`: `crossChargePow s w ≤ 4^(-s/2) * Heat.crossCharge w`. -/
theorem crossChargePow_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (w : Word n) :
    crossChargePow s w ≤ (4 : ℝ) ^ (-(s / 2)) * Heat.crossCharge w := by
  induction w with
  | stop => simp [crossChargePow, Heat.crossCharge]
  | emit i w ih =>
    simp only [crossChargePow, Heat.crossCharge, mul_add]
    have hprod_nn : 0 ≤ Heat.strictU i w * Heat.strictD i w :=
      mul_nonneg (Heat.strictU_nonneg i w) (Heat.strictD_nonneg i w)
    have hprod_le : Heat.strictU i w * Heat.strictD i w ≤ 1 / 4 :=
      Heat.strict_prod_le_quarter i w
    have hterm : (Heat.strictU i w * Heat.strictD i w) ^ (1 + s / 2) ≤
        (4 : ℝ) ^ (-(s / 2)) * (Heat.strictU i w * Heat.strictD i w) := by
      rcases hprod_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
      · rw [Real.rpow_add hpos, Real.rpow_one, mul_comm]
        apply mul_le_mul_of_nonneg_right _ hpos.le
        have h1 : (Heat.strictU i w * Heat.strictD i w) ^ (s / 2) ≤ ((1 : ℝ) / 4) ^ (s / 2) :=
          Real.rpow_le_rpow hpos.le hprod_le (by linarith)
        have h2 : ((1 : ℝ) / 4) ^ (s / 2) = (4 : ℝ) ^ (-(s / 2)) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
        linarith
    linarith
  | mix p u v ihu ihv =>
    simp only [crossChargePow, Heat.crossCharge]
    have hp1 : 0 ≤ 1 - p.val := sub_nonneg.mpr p.property.2
    have hp2 : 0 ≤ p.val := p.property.1
    nlinarith [mul_le_mul_of_nonneg_left ihu hp1, mul_le_mul_of_nonneg_left ihv hp2]

/-- Direct Fekete substitution no-go for `2 ≤ n ≤ 73`:
any finite tree value `M_q` satisfying `M_1 ≤ H(n)` and the terminal-revelation bound
`M_q - 1 ≤ 4^(-s/2) * (M_1 - 1)` has `M_q < n^(153/400) ≤ n^s` for all `s ≥ 153/400`,
so its Fekete rate `log M_q / log n` is strictly below `153/400 ≤ s`. -/
theorem finite_tree_cannot_beat_153_400 {n : ℕ} (hn2 : 2 ≤ n) (hn73 : n ≤ 73)
    {s M₁ Mq : ℝ} (hs : (153 : ℝ) / 400 ≤ s)
    (hM1_ge : 1 ≤ M₁) (hM1_le : M₁ ≤ heatCatalanH n)
    (hMq_pos : 0 < Mq)
    (hterm : Mq - 1 ≤ (4 : ℝ) ^ (-(s / 2)) * (M₁ - 1)) :
    Real.log Mq / Real.log (n : ℝ) < 153 / 400 := by
  have h4 := four_rpow_neg_half_lt_96_125 hs
  have hMq_le : Mq ≤ 1 + (96 / 125 : ℝ) * (heatCatalanH n - 1) := by
    have h1 : (4 : ℝ) ^ (-(s / 2)) * (M₁ - 1) ≤ (96 / 125 : ℝ) * (M₁ - 1) :=
      mul_le_mul_of_nonneg_right h4.le (by linarith)
    have h2 : (96 / 125 : ℝ) * (M₁ - 1) ≤ (96 / 125 : ℝ) * (heatCatalanH n - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  have hpow_lt : Mq ^ 400 < (n : ℝ) ^ 153 := by
    have hp := pow_le_pow_left₀ hMq_pos.le hMq_le 400
    exact lt_of_le_of_lt hp (finite_nogo_le_73 n hn2 hn73)
  have hlog := Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlogn : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  rw [div_lt_div_iff₀ hlogn (by norm_num)]
  push_cast at hlog
  linarith


/-! ## 5. Unconditional Pointwise Contraction and Frozen-Word Bridge -/

private theorem g_endpoint_nonpos {q t : ℝ} (hq : 1 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t) ^ (2 * q) ≤ 1 - 2 * t + (4 : ℝ) ^ (1 - q) * t ^ 2 := by
  let g : ℝ → ℝ := fun x => (1 - x) ^ (2 * q) - (1 - 2 * x + (4 : ℝ) ^ (1 - q) * x ^ 2)
  let g1 : ℝ → ℝ := fun x => -2 * q * (1 - x) ^ (2 * q - 1) + 2 - 2 * (4 : ℝ) ^ (1 - q) * x
  let g2 : ℝ → ℝ := fun x => 2 * q * (2 * q - 1) * (1 - x) ^ (2 * q - 2) - 2 * (4 : ℝ) ^ (1 - q)
  have hg0 : g 0 = 0 := by
    simp [g]
  have hghalf : g (1 / 2) = 0 := by
    dsimp only [g]
    have h1 : (1 - (1 : ℝ) / 2) ^ (2 * q) = (4 : ℝ) ^ (1 - q) * ((1 : ℝ) / 2) ^ 2 := by
      rw [show (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) by norm_num,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        show ((1 : ℝ) / 2) ^ (2 : ℝ) = (4 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        show (1 - q : ℝ) = 1 + (-q) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
      ring
    linarith
  have hderiv1 : ∀ x < 1, HasDerivAt g (g1 x) x := by
    intro x hx
    have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hpow := hsub.rpow_const (p := 2 * q) (Or.inl (by linarith))
    have hpoly : HasDerivAt (fun y => 1 - 2 * y + (4 : ℝ) ^ (1 - q) * y ^ 2)
        (0 - 2 * 1 + (4 : ℝ) ^ (1 - q) * (2 * x ^ (2 - 1))) x := by
      exact ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).add
        ((hasDerivAt_pow 2 x).const_mul ((4 : ℝ) ^ (1 - q)))
    convert hpow.sub hpoly using 1
    dsimp only [g1]
    ring
  have hderiv2 : ∀ x < 1, HasDerivAt g1 (g2 x) x := by
    intro x hx
    have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hpow := hsub.rpow_const (p := 2 * q - 1) (Or.inl (by linarith))
    have h1 := (hpow.const_mul (-2 * q)).add (hasDerivAt_const x (2 : ℝ))
    have h2 := (hasDerivAt_id x).const_mul (2 * (4 : ℝ) ^ (1 - q))
    convert h1.sub h2 using 1
    dsimp only [g2]
    rw [show 2 * q - 1 - 1 = 2 * q - 2 by ring]
    ring
  have hg1_half : 0 ≤ g1 (1 / 2) := by
    dsimp only [g1]
    have hpow : (1 - (1 : ℝ) / 2) ^ (2 * q - 1) = (1 / 2 : ℝ) * (4 : ℝ) ^ (1 - q) := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hpow]
    have h4 : (q + 1) / 2 ≤ (4 : ℝ) ^ (q - 1) := by
      have hlog : (1 / 2 : ℝ) ≤ Real.log 4 := by
        have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h1 : (1 : ℝ) < Real.log 4 := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) hexp
        linarith
      have h1 : 1 + (q - 1) * Real.log 4 ≤ Real.exp ((q - 1) * Real.log 4) := by
        linarith [Real.add_one_le_exp ((q - 1) * Real.log 4)]
      have h2 : (4 : ℝ) ^ (q - 1) = Real.exp ((q - 1) * Real.log 4) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
      have h3 : (q - 1) * (1 / 2 : ℝ) ≤ (q - 1) * Real.log 4 :=
        mul_le_mul_of_nonneg_left hlog (by linarith)
      linarith
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hinv : (4 : ℝ) ^ (1 - q) = ((4 : ℝ) ^ (q - 1))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]; congr 1; ring
    rw [hinv]
    have hmul : (q + 1) * ((4 : ℝ) ^ (q - 1))⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ h4pos]
      linarith
    linarith
  have hg2_anti : ∀ {x y : ℝ}, x ≤ y → y ≤ 1 / 2 → g2 y ≤ g2 x := by
    intro x y hxy hy
    dsimp only [g2]
    have hpow : (1 - y) ^ (2 * q - 2) ≤ (1 - x) ^ (2 * q - 2) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hcoeff : 0 ≤ 2 * q * (2 * q - 1) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hpow hcoeff]
  suffices hgt : g t ≤ 0 by
    dsimp only [g] at hgt
    linarith
  by_contra hpos
  push_neg at hpos
  have ht0_lt : 0 < t := lt_of_le_of_ne ht0 (fun h => by rw [← h, hg0] at hpos; linarith)
  have ht1_lt : t < 1 / 2 := lt_of_le_of_ne ht1 (fun h => by rw [h, hghalf] at hpos; linarith)
  have hcont_g : ContinuousOn g (Set.Icc 0 (1 / 2)) :=
    fun x hx => (hderiv1 x (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hdiff_g : DifferentiableOn ℝ g (Set.Ioo 0 (1 / 2)) :=
    fun x hx => (hderiv1 x (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  obtain ⟨a, ha, hga⟩ := exists_deriv_eq_slope g ht0_lt
    (hcont_g.mono (Set.Icc_subset_Icc le_rfl ht1))
    (hdiff_g.mono (Set.Ioo_subset_Ioo le_rfl ht1))
  obtain ⟨b, hb, hgb⟩ := exists_deriv_eq_slope g ht1_lt
    (hcont_g.mono (Set.Icc_subset_Icc ht0 le_rfl))
    (hdiff_g.mono (Set.Ioo_subset_Ioo ht0 le_rfl))
  rw [(hderiv1 a (by linarith [ha.2])).deriv, hg0, sub_zero, sub_zero] at hga
  rw [(hderiv1 b (by linarith [hb.2])).deriv, hghalf, zero_sub] at hgb
  have hga_pos : 0 < g1 a := by
    rw [hga]; exact div_pos hpos ht0_lt
  have hgb_neg : g1 b < 0 := by
    rw [hgb]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hab : a < b := lt_trans ha.2 hb.1
  have hb_half : b < 1 / 2 := hb.2
  have hcont_g1 : ContinuousOn g1 (Set.Icc 0 (1 / 2)) :=
    fun x hx => (hderiv2 x (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hdiff_g1 : DifferentiableOn ℝ g1 (Set.Ioo 0 (1 / 2)) :=
    fun x hx => (hderiv2 x (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  obtain ⟨c1, hc1, hgc1⟩ := exists_deriv_eq_slope g1 hab
    (hcont_g1.mono (Set.Icc_subset_Icc ha.1.le hb.2.le))
    (hdiff_g1.mono (Set.Ioo_subset_Ioo ha.1.le hb.2.le))
  obtain ⟨c2, hc2, hgc2⟩ := exists_deriv_eq_slope g1 hb_half
    (hcont_g1.mono (Set.Icc_subset_Icc (by linarith [ht0, hb.1]) le_rfl))
    (hdiff_g1.mono (Set.Ioo_subset_Ioo (by linarith [ht0, hb.1]) le_rfl))
  rw [(hderiv2 c1 (by linarith [hc1.2])).deriv] at hgc1
  rw [(hderiv2 c2 (by linarith [hc2.2])).deriv] at hgc2
  have hgc1_neg : g2 c1 < 0 := by
    rw [hgc1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hgc2_pos : 0 < g2 c2 := by
    rw [hgc2]; exact div_pos (sub_pos.mpr (lt_of_lt_of_le hgb_neg hg1_half)) (sub_pos.mpr hb_half)
  have hanti := hg2_anti (le_of_lt (lt_trans hc1.2 hc2.1)) hc2.2.le
  linarith

/-- Elementary pointwise terminal-revelation contraction for all `d, u, v ≥ 0`
with `d + u + v ≤ 1` and `q ≥ 1`: `((d + u)(d + v))^q ≤ d + 4^{-(q - 1)} * (u * v)`. -/
theorem pointwise_power_contraction {d u v q : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsum : d + u + v ≤ 1) (hq : 1 ≤ q) :
    ((d + u) * (d + v)) ^ q ≤ d + (4 : ℝ) ^ (-(q - 1)) * (u * v) := by
  have hprod_le : (d + u) * (d + v) ≤ d + u * v := by nlinarith
  have hstep1 : ((d + u) * (d + v)) ^ q ≤ (d + u * v) ^ q :=
    Real.rpow_le_rpow (by positivity) hprod_le (by linarith)
  refine hstep1.trans ?_
  have hd1 : d ≤ 1 := by linarith
  have huv_nn : 0 ≤ u * v := mul_nonneg hu hv
  let X : ℝ := (1 - d) ^ 2 / 4
  have huv_le : u * v ≤ X := by
    dsimp only [X]
    nlinarith [sq_nonneg (u - v), sq_nonneg (1 - d - (u + v))]
  have hdq : d ^ q ≤ d := by
    rcases hd.eq_or_lt with rfl | hdpos
    · rw [Real.zero_rpow (by linarith)]
    · calc d ^ q ≤ d ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hdpos hd1 hq
        _ = d := Real.rpow_one d
  by_cases hX : X = 0
  · have huv0 : u * v = 0 := le_antisymm (huv_le.trans hX.le) huv_nn
    rw [huv0, add_zero, mul_zero, add_zero]
    exact hdq
  · have hXpos : 0 < X := lt_of_le_of_ne (by dsimp only [X]; positivity) (Ne.symm hX)
    let θ : ℝ := (u * v) / X
    have hθ0 : 0 ≤ θ := div_nonneg huv_nn hXpos.le
    have hθ1 : θ ≤ 1 := (div_le_one hXpos).mpr huv_le
    have hcomb : d + u * v = (1 - θ) * d + θ * (d + X) := by
      dsimp only [θ]
      field_simp [hX]
      ring
    have hconv : (d + u * v) ^ q ≤ (1 - θ) * d ^ q + θ * (d + X) ^ q := by
      rw [hcomb]
      have hc := (convexOn_rpow hq).2 (show d ∈ Set.Ici (0 : ℝ) from hd)
        (show d + X ∈ Set.Ici (0 : ℝ) from add_nonneg hd hXpos.le) (sub_nonneg.mpr hθ1) hθ0 (by ring)
      simpa [smul_eq_mul] using hc
    have hrend : (d + X) ^ q ≤ d + (4 : ℝ) ^ (-(q - 1)) * X := by
      let t : ℝ := (1 - d) / 2
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith
      have ht1 : t ≤ 1 / 2 := by dsimp only [t]; linarith
      have hdx : d + X = (1 - t) ^ (2 : ℕ) := by dsimp only [X, t]; ring
      have hrhs : d + (4 : ℝ) ^ (-(q - 1)) * X = 1 - 2 * t + (4 : ℝ) ^ (1 - q) * t ^ 2 := by
        rw [show -(q - 1) = 1 - q by ring]
        dsimp only [X, t]; ring
      rw [hdx, ← Real.rpow_natCast (1 - t) 2, ← Real.rpow_mul (by linarith),
        show ((2 : ℕ) : ℝ) * q = 2 * q by norm_num, hrhs]
      exact g_endpoint_nonpos hq ht0 ht1
    have h1 : (1 - θ) * d ^ q ≤ (1 - θ) * d :=
      mul_le_mul_of_nonneg_left hdq (sub_nonneg.mpr hθ1)
    have h2 : θ * (d + X) ^ q ≤ θ * (d + (4 : ℝ) ^ (-(q - 1)) * X) :=
      mul_le_mul_of_nonneg_left hrend hθ0
    have h3 : (1 - θ) * d + θ * (d + (4 : ℝ) ^ (-(q - 1)) * X) =
        d + (4 : ℝ) ^ (-(q - 1)) * (u * v) := by
      dsimp only [θ]
      field_simp [hX]
      ring
    linarith

/-- Structural induction on frozen `Word n`: for all `s ≥ 0` and every `w : Word n`,
`Z s w + Heat.atomStop w ≤ 1 + 4^(-s/2) * Heat.crossCharge w`. -/
theorem Z_add_atomStop_le_one_add_crossCharge {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (w : Word n) :
    Z s w + Heat.atomStop w ≤ 1 + (4 : ℝ) ^ (-(s / 2)) * Heat.crossCharge w := by
  induction w with
  | stop => simp [Z, score, Heat.atomStop, Heat.crossCharge]
  | emit i w ih =>
    simp only [Z, score, Heat.atomStop, Heat.crossCharge, add_zero, mul_add] at ih ⊢
    have hpt := pointwise_power_contraction
      (d := Heat.atomStop w) (u := Heat.strictU i w) (v := Heat.strictD i w) (q := 1 + s / 2)
      (Heat.atomStop_nonneg w) (Heat.strictU_nonneg i w) (Heat.strictD_nonneg i w)
      (Heat.heat_exclusion i w) (by linarith)
    have hprod : product i w = (Heat.atomStop w + Heat.strictU i w) *
        (Heat.atomStop w + Heat.strictD i w) := by
      unfold product up down Heat.strictU Heat.strictD Heat.tailSurv
      ring
    rw [hprod, show -(1 + s / 2 - 1) = -(s / 2) by ring] at *
    linarith
  | mix p u v ihu ihv =>
    simp only [Z, score, Heat.atomStop, Heat.crossCharge] at ihu ihv ⊢
    have hp1 : 0 ≤ 1 - p.val := sub_nonneg.mpr p.property.2
    have hp2 : 0 ≤ p.val := p.property.1
    nlinarith [mul_le_mul_of_nonneg_left ihu hp1, mul_le_mul_of_nonneg_left ihv hp2]

/-- Unconditional frozen-word terminal-revelation contraction for all `s ≥ 0` and `w : Word n`. -/
theorem Z_le_one_add_crossCharge {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (w : Word n) :
    Z s w ≤ 1 + (4 : ℝ) ^ (-(s / 2)) * Heat.crossCharge w := by
  linarith [Z_add_atomStop_le_one_add_crossCharge hs w, Heat.atomStop_nonneg w]


/-! ## 6. Sharp 1/2-Factor Heat Deletion Cost and Interior `n - 2` Payment -/

section SharpHeat
open MeasureTheory Set Filter
open scoped Classical NNReal

private theorem deletion_tail_cost_half (f g : Heat.Density) (a : ℝ≥0) :
    2 * Heat.tail (fun t => (Heat.incoming f).val t * (Heat.incoming g).val t) a ≤
      Heat.tail (Heat.incoming f).val a * Heat.tail (Heat.incoming g).val a := by
  let F := Heat.incoming f
  let G := Heat.incoming g
  let μ : Measure ℝ := Heat.tailVolume a
  have hF : Integrable F.val μ := Heat.density_tail_integrable F a.coe_nonneg
  have hG : Integrable G.val μ := Heat.density_tail_integrable G a.coe_nonneg
  have hFG_prod : Integrable (fun p : ℝ × ℝ => F.val p.1 * G.val p.2) (μ.prod μ) :=
    hF.mul_prod hG
  have hV : μ ≤ Heat.posVolume :=
    Measure.restrict_mono (Ioi_subset_Ioi a.coe_nonneg) le_rfl
  have hFG_diag : Integrable (fun t => F.val t * G.val t) μ :=
    (Heat.density_pair_integrable F G).mono_measure hV
  let S₁ : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let S₂ : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hS₁ : MeasurableSet S₁ := measurableSet_lt measurable_snd measurable_fst
  have hS₂ : MeasurableSet S₂ := measurableSet_le measurable_fst measurable_snd
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun p (h1 : p.2 < p.1) (h2 : p.1 ≤ p.2) => not_lt_of_ge h2 h1
  have hunion : S₁ ∪ S₂ = Set.univ := by
    ext p; simp [S₁, S₂, lt_or_ge]
  have hprod_eq : Heat.tail F.val a * Heat.tail G.val a =
      (∫ p in S₁, F.val p.1 * G.val p.2 ∂(μ.prod μ)) +
      (∫ p in S₂, F.val p.1 * G.val p.2 ∂(μ.prod μ)) := by
    have hmul : Heat.tail F.val a * Heat.tail G.val a =
        ∫ p : ℝ × ℝ, F.val p.1 * G.val p.2 ∂(μ.prod μ) := by
      simpa [Heat.tail, μ, Heat.tailVolume] using (integral_prod_mul F.val G.val).symm
    rw [hmul, ← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hS₂ hFG_prod.integrableOn hFG_prod.integrableOn]
  have hpart1 : Heat.tail (fun t => F.val t * G.val t) a ≤
      ∫ p in S₁, F.val p.1 * G.val p.2 ∂(μ.prod μ) := by
    rw [← integral_indicator hS₁, integral_prod_symm _ (hFG_prod.indicator hS₁)]
    have hInt1 : Integrable (fun t => ∫ s, S₁.indicator (fun p : ℝ × ℝ => F.val p.1 * G.val p.2) (s, t) ∂μ) μ :=
      (hFG_prod.indicator hS₁).integral_prod_right
    change (∫ t, F.val t * G.val t ∂μ) ≤ _
    apply integral_mono_ae hFG_diag hInt1
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have hsub : Ioi t ⊆ Ioi (a : ℝ) := Ioi_subset_Ioi ht.le
    have hind : (fun s => S₁.indicator (fun p : ℝ × ℝ => F.val p.1 * G.val p.2) (s, t)) =
        (Ioi t).indicator (fun s => F.val s * G.val t) := by
      funext s; by_cases hts : t < s <;> simp [S₁, Set.indicator, hts]
    dsimp only
    rw [hind, integral_indicator measurableSet_Ioi,
      show μ.restrict (Ioi t) = volume.restrict (Ioi t) from by
        dsimp only [μ, Heat.tailVolume]
        rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hsub],
      integral_mul_const]
    exact mul_le_mul_of_nonneg_right (Heat.incoming_le_tail f (a.coe_nonneg.trans ht.le)) (G.nonneg t)
  have hpart2 : Heat.tail (fun t => F.val t * G.val t) a ≤
      ∫ p in S₂, F.val p.1 * G.val p.2 ∂(μ.prod μ) := by
    rw [← integral_indicator hS₂, integral_prod _ (hFG_prod.indicator hS₂)]
    have hInt2 : Integrable (fun s => ∫ t, S₂.indicator (fun p : ℝ × ℝ => F.val p.1 * G.val p.2) (s, t) ∂μ) μ :=
      (hFG_prod.indicator hS₂).integral_prod_left
    change (∫ s, F.val s * G.val s ∂μ) ≤ _
    apply integral_mono_ae hFG_diag hInt2
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    have hsub : Ioi s ⊆ Ioi (a : ℝ) := Ioi_subset_Ioi hs.le
    have hmono : ∫ t, (Ioi s).indicator (fun t => F.val s * G.val t) t ∂μ ≤
        ∫ t, S₂.indicator (fun p : ℝ × ℝ => F.val p.1 * G.val p.2) (s, t) ∂μ := by
      apply integral_mono
      · exact (hG.const_mul (F.val s)).indicator measurableSet_Ioi
      · have : (fun t => S₂.indicator (fun p : ℝ × ℝ => F.val p.1 * G.val p.2) (s, t)) =
            (Ici s).indicator (fun t => F.val s * G.val t) := by
          funext t; by_cases hst : s ≤ t <;> simp [S₂, Set.indicator, hst]
        rw [this]
        exact (hG.const_mul (F.val s)).indicator measurableSet_Ici
      · intro t
        by_cases hst : s < t
        · simp [S₂, Set.indicator, hst, hst.le]
        · simp only [Set.indicator, Set.mem_Ioi, hst, ↓reduceIte]
          by_cases hle : s ≤ t
          · simp only [S₂, Set.mem_setOf_eq, hle, ↓reduceIte]
            exact mul_nonneg (F.nonneg s) (G.nonneg t)
          · simp [S₂, hle]
    have heq : ∫ t, (Ioi s).indicator (fun t => F.val s * G.val t) t ∂μ =
        F.val s * Heat.tail G.val s := by
      rw [integral_indicator measurableSet_Ioi,
        show μ.restrict (Ioi s) = volume.restrict (Ioi s) from by
          dsimp only [μ, Heat.tailVolume]
          rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr hsub],
        integral_const_mul]
      rfl
    calc F.val s * G.val s
        ≤ F.val s * Heat.tail G.val s :=
          mul_le_mul_of_nonneg_left (Heat.incoming_le_tail g (a.coe_nonneg.trans hs.le)) (F.nonneg s)
      _ = ∫ t, (Ioi s).indicator (fun t => F.val s * G.val t) t ∂μ := heq.symm
      _ ≤ ∫ t, S₂.indicator (fun p : ℝ × ℝ => F.val p.1 * G.val p.2) (s, t) ∂μ := hmono
  linarith

private theorem insertion_list_cost_half (A B : List Heat.Barrier) (a : ℝ≥0) :
    Heat.completed (A ++ none :: B) Heat.noDensity -
      Heat.completed (A ++ some a :: B) Heat.noDensity ≤
      (Heat.tail (Heat.incoming (Heat.leftOut A Heat.noDensity)).val a *
        Heat.tail (Heat.incoming (Heat.rightOut B)).val a) / 2 := by
  let f := Heat.incoming (Heat.leftOut A Heat.noDensity)
  let g := Heat.incoming (Heat.rightOut B)
  have heq : Heat.completed (A ++ none :: B) Heat.noDensity -
      Heat.completed (A ++ some a :: B) Heat.noDensity =
      Heat.tail (fun x => f.val x * g.val x) a := by
    rw [Heat.completed_append A (none :: B) Heat.noDensity,
      Heat.completed_append A (some a :: B) Heat.noDensity,
      Heat.completed_entry none B (Heat.leftOut A Heat.noDensity),
      Heat.completed_entry (some a) B (Heat.leftOut A Heat.noDensity)]
    change Heat.completed A Heat.noDensity +
        (Heat.completed B Heat.noDensity + Heat.heatPair g.val (Heat.masked none f).val) -
      (Heat.completed A Heat.noDensity +
        (Heat.completed B Heat.noDensity + Heat.heatPair g.val (Heat.masked (some a) f).val)) =
      Heat.tail (fun x => f.val x * g.val x) a
    rw [Heat.masked_none, Heat.heatPair_comm g.val f.val,
      Heat.heatPair_comm g.val (Heat.masked (some a) f).val]
    have hcut := Heat.pair_first_cut f g a
    linarith
  rw [heq]
  linarith [deletion_tail_cost_half (Heat.leftOut A Heat.noDensity) (Heat.rightOut B) a]

private theorem heat_insert_half {m : ℕ} (A : Heat.Mask m) (x : Fin m) (hx : A x = none)
    (uv : ℝ) (hu : 0 < uv) (hv : uv ≤ 1 / 4) :
    ∃ t : ℝ≥0, Heat.heatBill A x true t * Heat.heatBill A x false t = uv ∧
      Heat.heatPotential (Function.update A x (some t)) ≤ Heat.heatPotential A + uv / 2 := by
  obtain ⟨t, ht⟩ := Heat.choose_tail_product (Heat.atLeft A x) (Heat.atRight A x) hu hv
  refine ⟨t, ht, ?_⟩
  have hi := insertion_list_cost_half ((List.ofFn A).take x.val) ((List.ofFn A).drop (x.val + 1)) t
  have hw : List.ofFn (Function.update A x (some t)) =
      (List.ofFn A).take x.val ++ some t :: (List.ofFn A).drop (x.val + 1) := by
    rw [Heat.ofFn_update, List.set_eq_take_append_cons_drop, if_pos (by simp [x.isLt])]
  have hf : List.ofFn A = (List.ofFn A).take x.val ++ none :: (List.ofFn A).drop (x.val + 1) := by
    simpa only [hx] using Heat.ofFn_split_column A x
  rw [← hw, ← hf] at hi
  change Heat.completed (List.ofFn A) Heat.noDensity -
      Heat.completed (List.ofFn (Function.update A x (some t))) Heat.noDensity ≤
      (Heat.tail (Heat.incoming (Heat.atLeft A x)).val t *
        Heat.tail (Heat.incoming (Heat.atRight A x)).val t) / 2 at hi
  rw [ht] at hi
  unfold Heat.heatPotential
  linarith

private def embedInt {n : ℕ} (hn : 2 ≤ n) (x : Fin (n - 2)) : Fin n :=
  ⟨x.val + 1, by omega⟩

private def goodInt {n : ℕ} (hn : 2 ≤ n) (b : Bool) (x : Fin (n - 2)) (i : Fin n) : Prop :=
  Heat.Good b (embedInt hn x) i

private def pruneInt {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2)) (i : Fin n) :
    Heat.Marking (n - 2) :=
  fun x => (A x).filter (fun bt => decide (goodInt hn bt.1 x i))

private theorem pruneInt_some {n : ℕ} (hn : 2 ≤ n) {A : Heat.Marking (n - 2)}
    {x : Fin (n - 2)} {i : Fin n} {b : Bool} {t : ℝ≥0} :
    pruneInt hn A i x = some (b, t) ↔ A x = some (b, t) ∧ goodInt hn b x i := by
  unfold pruneInt
  cases h : A x <;> simp [h]

private theorem pruneInt_valid {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2)) (i : Fin n) :
    Heat.Valid (pruneInt hn A i) := by
  intro x y tx ty hx hy
  have h1 := (pruneInt_some hn).mp hx |>.2
  have h2 := (pruneInt_some hn).mp hy |>.2
  simp only [goodInt, Heat.Good, embedInt, ↓reduceIte, Bool.false_eq_true, Fin.lt_def] at h1 h2
  exact Fin.lt_def.mpr (by omega)

private theorem pruneInt_deletes {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2)) (i : Fin n) :
    Heat.onlyDeletes (Heat.lowerMask (pruneInt hn A i)) (Heat.lowerMask A) := by
  intro x
  unfold Heat.lowerMask pruneInt
  cases h : A x with
  | none => exact Or.inl rfl
  | some v =>
    by_cases hh : goodInt hn v.1 x i <;> simp [Option.filter, hh]

private theorem pruneInt_between {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2))
    (x : Fin (n - 2)) : Heat.Between (pruneInt hn A (embedInt hn x)) x := by
  intro y b t hy
  have h := (pruneInt_some hn).mp hy |>.2
  cases b <;> simp only [goodInt, Heat.Good, embedInt, ↓reduceIte, Bool.false_eq_true, Fin.lt_def] at h ⊢ <;> omega

private def liveInt {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2)) (w : Word n) : ℝ :=
  ∑ x : Fin (n - 2), match A x with
    | some (b, t) =>
      Heat.heatBill (Heat.lowerMask A) x b t * surv (Heat.Good b (embedInt hn x)) w
    | none => 0

private def waitingInt {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2))
    (x : Fin (n - 2)) (t : ℝ≥0) (w : Word n) : ℝ :=
  Heat.heatBill (Heat.lowerMask A) x true t * Heat.strictU (embedInt hn x) w +
    Heat.heatBill (Heat.lowerMask A) x false t * Heat.strictD (embedInt hn x) w

private theorem liveInt_stop {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2))
    (hA : Heat.Valid A) : liveInt hn A .stop ≤ Heat.heatPotential (Heat.lowerMask A) := by
  convert (Heat.kernelGeometry (n - 2)).cut A hA using 1
  unfold liveInt
  apply Finset.sum_congr rfl
  intro x _
  cases h : A x with
  | none => simp
  | some bt => rcases bt with ⟨b, t⟩; simp [surv, Heat.kernelGeometry]

private theorem liveInt_mix {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2))
    (p : Price) (u v : Word n) :
    liveInt hn A (.mix p u v) = (1 - p.val) * liveInt hn A u + p.val * liveInt hn A v := by
  unfold liveInt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases A x with
  | none => ring
  | some bt =>
    simp only [Heat.tailSurv, surv, Heat.atomStop]
    ring

private theorem waitingInt_mix {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2))
    (x : Fin (n - 2)) (t : ℝ≥0) (p : Price) (u v : Word n) :
    waitingInt hn A x t (.mix p u v) =
      (1 - p.val) * waitingInt hn A x t u + p.val * waitingInt hn A x t v := by
  unfold waitingInt
  simp only [Heat.strictU, Heat.strictD, Heat.tailSurv, surv, Heat.atomStop]
  ring

private theorem liveInt_emit_prune {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2))
    (hA : Heat.Valid A) (i : Fin n) (w : Word n) :
    liveInt hn A (.emit i w) = liveInt hn (pruneInt hn A i) w := by
  unfold liveInt
  apply Finset.sum_congr rfl
  intro x _
  cases hx : A x with
  | none =>
    have hp : pruneInt hn A i x = none := by simp [pruneInt, hx]
    rw [hp]
  | some bt =>
    obtain ⟨b, t⟩ := bt
    by_cases hg : goodInt hn b x i
    · have hp : pruneInt hn A i x = some (b, t) := (pruneInt_some hn).mpr ⟨hx, hg⟩
      rw [hp]; dsimp only
      have hbill : Heat.heatBill (Heat.lowerMask A) x b t =
          Heat.heatBill (Heat.lowerMask (pruneInt hn A i)) x b t := by
        apply Heat.heatBill_local
        intro j hj
        unfold Heat.lowerMask pruneInt
        cases hjA : A j with
        | none => rfl
        | some bt' =>
          obtain ⟨b', t'⟩ := bt'
          have hgood' : goodInt hn b' j i := by
            cases b <;> cases b'
            · simp only [Bool.false_eq_true, ↓reduceIte] at hj
              simp only [goodInt, Heat.Good, embedInt, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] at hg ⊢
              exact lt_trans hg (by omega)
            · simp only [Bool.false_eq_true, ↓reduceIte] at hj
              exfalso; exact not_lt_of_gt (hA j x t' t hjA hx) hj
            · simp only [↓reduceIte] at hj
              exfalso; exact not_lt_of_gt (hA x j t t' hx hjA) hj
            · simp only [↓reduceIte] at hj
              simp only [goodInt, Heat.Good, embedInt, ↓reduceIte, Fin.lt_def] at hg ⊢
              exact lt_trans (by omega) hg
          simp [Option.filter, hgood']
      rw [hbill]
      have hts : surv (Heat.Good b (embedInt hn x)) (.emit i w) =
          surv (Heat.Good b (embedInt hn x)) w := by
        have hgi : Heat.Good b (embedInt hn x) i := hg
        simp [surv, hgi]
      rw [hts]
    · have hp : pruneInt hn A i x = none := by
        unfold pruneInt; simp [hx, hg]
      rw [hp]; dsimp only
      have hts : surv (Heat.Good b (embedInt hn x)) (.emit i w) = 0 := by
        have hgi : ¬ Heat.Good b (embedInt hn x) i := hg
        simp [surv, hgi]
      rw [hts, mul_zero]

private theorem liveInt_place {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2))
    {x : Fin (n - 2)} (hx : Heat.Between A x) (b : Bool) (t : ℝ≥0) (w : Word n) :
    liveInt hn (Heat.place A x b t) w =
      liveInt hn A w +
        Heat.heatBill (Heat.lowerMask A) x b t * surv (Heat.Good b (embedInt hn x)) w := by
  have hsum : liveInt hn (Heat.place A x b t) w =
      ∑ y : Fin (n - 2), ((match A y with
        | some (b', t') => Heat.heatBill (Heat.lowerMask A) y b' t' *
            surv (Heat.Good b' (embedInt hn y)) w
        | none => 0) +
        if y = x then Heat.heatBill (Heat.lowerMask A) x b t *
          surv (Heat.Good b (embedInt hn x)) w else 0) := by
    unfold liveInt
    apply Finset.sum_congr rfl
    intro y _
    by_cases hyx : y = x
    · subst y
      have ht : Heat.place A x b t x = some (b, t) := by simp [Heat.place]
      rw [ht, Heat.between_none hx, if_pos rfl, zero_add]; dsimp only
      have hown : Heat.heatBill (Heat.lowerMask (Heat.place A x b t)) x b t =
          Heat.heatBill (Heat.lowerMask A) x b t :=
        Heat.place_own_bill (Heat.kernelGeometry (n - 2)) A x b t
      rw [hown]
    · have ht : Heat.place A x b t y = A y := Function.update_of_ne hyx _ _
      rw [ht, if_neg hyx, add_zero]
      cases hyA : A y with
      | none => rfl
      | some bt' =>
        obtain ⟨b', t'⟩ := bt'
        dsimp only
        have hold : Heat.heatBill (Heat.lowerMask (Heat.place A x b t)) y b' t' =
            Heat.heatBill (Heat.lowerMask A) y b' t' :=
          Heat.place_old_bill (Heat.kernelGeometry (n - 2)) A hx b t hyA
        rw [hold]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x]
  simp [liveInt]

private theorem waitingInt_realized {n : ℕ} (hn : 2 ≤ n) (A : Heat.Marking (n - 2))
    {x : Fin (n - 2)} (hx : Heat.Between A x) (i : Fin n) (t : ℝ≥0) (w : Word n) :
    liveInt hn A (.emit i w) + waitingInt hn A x t (.emit i w) =
      liveInt hn (Heat.place A x (decide (embedInt hn x < i)) t) (.emit i w) := by
  rw [liveInt_place hn A hx]
  have hgt : Heat.Good true (embedInt hn x) = (fun j => embedInt hn x < j) := rfl
  have hgf : Heat.Good false (embedInt hn x) = (fun j => j < embedInt hn x) := rfl
  by_cases h : embedInt hn x < i
  · have hh : ¬ i < embedInt hn x := asymm h
    have hd : decide (embedInt hn x < i) = true := decide_eq_true h
    rw [hd, hgt]
    simp [waitingInt, Heat.strictU, Heat.strictD, Heat.tailSurv, Heat.atomStop, surv, h, hh]
  · have hd : decide (embedInt hn x < i) = false := decide_eq_false h
    rw [hd, hgf]
    by_cases hh : i < embedInt hn x
    · simp [waitingInt, Heat.strictU, Heat.strictD, Heat.tailSurv, Heat.atomStop, surv, h, hh]
    · simp [waitingInt, Heat.strictU, Heat.strictD, Heat.tailSurv, Heat.atomStop, surv, h, hh]

private def payStableSharp {n : ℕ} (hn : 2 ≤ n) (w : Word n) : Prop :=
  ∀ A : Heat.Marking (n - 2), Heat.Valid A →
    (3 / 2 : ℝ) * Heat.crossCharge w + liveInt hn A w ≤ Heat.heatPotential (Heat.lowerMask A)

private def payPendingSharp {n : ℕ} (hn : 2 ≤ n) (w : Word n) : Prop :=
  ∀ (A : Heat.Marking (n - 2)) (x : Fin (n - 2)) (t : ℝ≥0),
    Heat.Valid A → Heat.Between A x →
    (3 / 2 : ℝ) * Heat.crossCharge w + liveInt hn A w + waitingInt hn A x t w ≤
      Heat.heatPotential (Function.update (Heat.lowerMask A) x (some t))

private theorem strictD_zero_eq_zero {n : ℕ} (i : Fin n) (hi : i.val = 0) (w : Word n) :
    Heat.strictD i w = 0 := by
  unfold Heat.strictD Heat.tailSurv
  suffices h : surv (fun j : Fin n => j < i) w = Heat.atomStop w by linarith
  induction w with
  | stop => rfl
  | emit j w _ =>
    have hnot : ¬ j < i := by simp only [Fin.lt_def]; omega
    simp [surv, Heat.atomStop, hnot]
  | mix p u v ihu ihv =>
    simp [surv, Heat.atomStop, ihu, ihv]

private theorem strictU_last_eq_zero {n : ℕ} (i : Fin n) (hi : i.val + 1 = n) (w : Word n) :
    Heat.strictU i w = 0 := by
  unfold Heat.strictU Heat.tailSurv
  suffices h : surv (fun j : Fin n => i < j) w = Heat.atomStop w by linarith
  induction w with
  | stop => rfl
  | emit j w _ =>
    have hnot : ¬ i < j := by simp only [Fin.lt_def]; omega
    simp [surv, Heat.atomStop, hnot]
  | mix p u v ihu ihv =>
    simp [surv, Heat.atomStop, ihu, ihv]

private theorem all_word_sharp_heat_payment {n : ℕ} (hn : 2 ≤ n) (w : Word n) :
    payStableSharp hn w ∧ payPendingSharp hn w := by
  induction w with
  | stop =>
    constructor
    · intro A hA
      simpa [Heat.crossCharge] using liveInt_stop hn A hA
    · intro A x t hA hx
      have h := Heat.mask_update_ext (Heat.lowerMask A) x t
      have he : Heat.lowerMask A x = none := by simp [Heat.lowerMask, Heat.between_none hx]
      have hh := Heat.heatPotential_mono (h.resolve_right (by simpa using he))
      have hw0 : waitingInt hn A x t .stop = 0 := by
        simp [waitingInt, Heat.strictU, Heat.strictD, Heat.tailSurv, surv, Heat.atomStop]
      simpa [Heat.crossCharge, hw0] using (liveInt_stop hn A hA).trans hh
  | mix p u v Iu Iv =>
    constructor
    · intro A hA
      have h₁ := mul_le_mul_of_nonneg_left (Iu.1 A hA) (sub_nonneg.mpr p.property.2)
      have h₂ := mul_le_mul_of_nonneg_left (Iv.1 A hA) p.property.1
      rw [liveInt_mix]; simp only [Heat.crossCharge]
      linarith only [h₁, h₂]
    · intro A x t hA hx
      have h₁ := mul_le_mul_of_nonneg_left (Iu.2 A x t hA hx) (sub_nonneg.mpr p.property.2)
      have h₂ := mul_le_mul_of_nonneg_left (Iv.2 A x t hA hx) p.property.1
      rw [waitingInt_mix, liveInt_mix]; simp only [Heat.crossCharge]
      linarith only [h₁, h₂]
  | emit i w I =>
    have hS : payStableSharp hn (.emit i w) := by
      intro A hA
      rw [liveInt_emit_prune hn A hA]
      have hE := Heat.heatPotential_mono (pruneInt_deletes hn A i)
      let B := pruneInt hn A i
      have hV : Heat.Valid B := pruneInt_valid hn A i
      let u := Heat.strictU i w
      let v := Heat.strictD i w
      have hu : 0 ≤ u := Heat.strictU_nonneg i w
      have hv : 0 ≤ v := Heat.strictD_nonneg i w
      have huv : u * v ≤ 1 / 4 := Heat.strict_prod_le_quarter i w
      change (3 / 2 : ℝ) * (u * v + Heat.crossCharge w) + liveInt hn B w ≤ _
      rcases (mul_nonneg hu hv).eq_or_lt with h0 | hp
      · rw [← h0, zero_add]
        exact (I.1 B hV).trans hE
      have hi0 : 0 < i.val := by
        by_contra hle
        have hiz : i.val = 0 := by omega
        have hv0 : v = 0 := strictD_zero_eq_zero i hiz w
        rw [hv0, mul_zero] at hp
        exact lt_irrefl 0 hp
      have hilast : i.val + 1 < n := by
        by_contra hge
        have hil : i.val + 1 = n := by omega
        have hu0 : u = 0 := strictU_last_eq_zero i hil w
        rw [hu0, zero_mul] at hp
        exact lt_irrefl 0 hp
      let idx : Fin (n - 2) := ⟨i.val - 1, by omega⟩
      have hEmb : embedInt hn idx = i := by
        apply Fin.ext; simp [embedInt, idx]; omega
      have hB : Heat.Between B idx := by
        simpa [B, hEmb] using pruneInt_between hn A idx
      obtain ⟨t, hProd, hPot⟩ := heat_insert_half (Heat.lowerMask B) idx
        (by simp [Heat.lowerMask, Heat.between_none hB]) (u * v) hp huv
      have hI := I.2 B idx t hV hB
      let a := Heat.heatBill (Heat.lowerMask B) idx true t
      let b := Heat.heatBill (Heat.lowerMask B) idx false t
      have ha : 0 ≤ a := Heat.heatBill_nonneg _ _ _ _
      have hb : 0 ≤ b := Heat.heatBill_nonneg _ _ _ _
      have h1 : 0 ≤ a * u + b * v := add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
      have hm : 2 * (u * v) ≤ a * u + b * v := by
        by_contra hlt
        have hlt' : a * u + b * v < 2 * (u * v) := lt_of_not_ge hlt
        have q : (a * u + b * v) ^ 2 < (2 * (u * v)) ^ 2 := pow_lt_pow_left₀ hlt' h1 (by decide)
        nlinarith only [q, sq_nonneg (a * u - b * v), congrArg (fun z : ℝ => z * (u * v)) hProd]
      have hw_eq : waitingInt hn B idx t w = a * u + b * v := by
        unfold waitingInt; rw [hEmb]
      rw [hw_eq] at hI
      linarith [hI.trans hPot, hE]
    refine ⟨hS, ?_⟩
    intro A x t hA hx
    have hT := hS (Heat.place A x (decide (embedInt hn x < i)) t) (Heat.place_valid hx _ _ hA)
    rw [Heat.lowerMask_place] at hT
    linarith only [hT, waitingInt_realized hn A hx i t w]

/-- Sharp interior heat bound: `(3/2) * crossCharge w ≤ spill (leftOut (replicate (n - 2) none) noDensity)`. -/
theorem three_halves_crossCharge_le_free_spill {n : ℕ} (hn : 2 ≤ n) (w : Word n) :
    (3 / 2 : ℝ) * Heat.crossCharge w ≤
      Heat.spill (Heat.leftOut (List.replicate (n - 2) none) Heat.noDensity) := by
  let A : Heat.Marking (n - 2) := fun _ => none
  have hA : Heat.Valid A := by intro x y tx ty hx; simp [A] at hx
  have h := (all_word_sharp_heat_payment hn w).1 A hA
  have hlive : liveInt hn A w = 0 := by simp [liveInt, A]
  rw [hlive, add_zero] at h
  have hpot : Heat.heatPotential (Heat.lowerMask A) =
      Heat.spill (Heat.leftOut (List.replicate (n - 2) none) Heat.noDensity) := by
    unfold Heat.heatPotential Heat.lowerMask
    simp only [A, Option.map_none', List.ofFn_const]
    exact Heat.free_potential (n - 2)
  linarith

end SharpHeat


/-! ## 7. Exact Catalan Free-Spill Identity and Unconditional `OneExponent.D` No-Go -/

section CatalanExact
open MeasureTheory Set Filter
open scoped Topology Classical

private def freeIter : ℕ → Heat.Density
  | 0 => Heat.noDensity
  | k + 1 => Heat.incoming (freeIter k)

private theorem freeIter_eq_leftOut_val (k : ℕ) :
    (Heat.leftOut (List.replicate k none) Heat.noDensity).val = (freeIter k).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', Heat.leftOut_append]
    change (Heat.passCell none (Heat.leftOut (List.replicate k none) Heat.noDensity)).val =
      (Heat.incoming (freeIter k)).val
    unfold Heat.passCell
    rw [Heat.masked_none]
    funext t
    change Heat.heatH t + Heat.flow (Heat.leftOut (List.replicate k none) Heat.noDensity).val t =
      Heat.heatH t + Heat.flow (freeIter k).val t
    rw [ih]

private theorem mass_heatH : Heat.mass Heat.heatH = 1 / 2 := by
  unfold Heat.mass Heat.heatH
  rw [integral_div]
  have h : (∫ x in Ioi (0 : ℝ), Real.exp (-x)) = 1 := by
    simpa using integral_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) (0 : ℝ)
  rw [h]

private theorem spill_freeIter (m : ℕ) :
    Heat.spill (freeIter m) = Heat.mass (freeIter (m + 1)).val - 1 / 2 := by
  have hmass : Heat.mass (freeIter (m + 1)).val =
      Heat.mass Heat.heatH + Heat.spill (freeIter m) := by
    change Heat.mass (fun t => Heat.heatH t + Heat.flow (freeIter m).val t) =
      Heat.mass Heat.heatH + Heat.mass (Heat.flow (freeIter m).val)
    unfold Heat.mass
    exact integral_add (Heat.heatH_integrable 0) (Heat.flow_integrable (freeIter m))
  rw [mass_heatH] at hmass
  linarith

private theorem mass_freeIter_le (k : ℕ) : Heat.mass (freeIter k).val ≤ (k : ℝ) / 2 := by
  induction k with
  | zero =>
    unfold Heat.mass freeIter Heat.noDensity
    simp
  | succ k ih =>
    have hsp : Heat.spill (freeIter k) ≤ Heat.mass (freeIter k).val := by
      unfold Heat.spill
      rw [Heat.flow_mass]
      have hpair : 0 ≤ Heat.heatPair Heat.heatH (freeIter k).val :=
        integral_nonneg fun x => mul_nonneg (Heat.heatH_nonneg x) ((freeIter k).nonneg x)
      linarith
    have h1 := spill_freeIter k
    push_cast
    linarith

private theorem flow_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t : ℝ)
    (hint : ∀ i ∈ s, Integrable (fun u => Heat.heatK t u * f i u) Heat.posVolume) :
    Heat.flow (fun u => ∑ i ∈ s, f i u) t = ∑ i ∈ s, Heat.flow (f i) t := by
  unfold Heat.flow Heat.mass
  have h1 : (fun u => Heat.heatK t u * ∑ i ∈ s, f i u) =
      fun u => ∑ i ∈ s, Heat.heatK t u * f i u := by
    funext u; rw [Finset.mul_sum]
  rw [h1, integral_finset_sum s hint]

private theorem nat_mul_pow_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    (n : ℝ) * r ^ n ≤ (2 * r / (1 - r)) * ((1 + r) / 2) ^ n := by
  set s : ℝ := (1 + r) / 2
  set δ : ℝ := (1 - r) / (2 * r)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr1) (by positivity)
  have hsr : s / r = 1 + δ := by
    dsimp only [s, δ]; field_simp [hr0.ne']; ring
  have hbern : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := one_add_mul_le_pow (by linarith) n
  have h1 : (n : ℝ) * δ ≤ (s / r) ^ n := by rw [hsr]; linarith
  rw [div_pow] at h1
  have hrn : 0 < r ^ n := pow_pos hr0 n
  have h2 : (n : ℝ) * δ * r ^ n ≤ s ^ n := (le_div_iff₀ hrn).mp h1
  have h3 : (n : ℝ) * r ^ n ≤ (1 / δ) * s ^ n := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
  have hinv : 1 / δ = 2 * r / (1 - r) := by dsimp only [δ]; field_simp [hr0.ne', show 1 - r ≠ 0 by linarith]
  rw [hinv] at h3
  exact h3

private theorem summable_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
  rcases hr0.eq_or_lt with rfl | hpos
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    cases n with
    | zero => simp
    | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
  · exact Summable.of_nonneg_of_le (fun n => by positivity) (nat_mul_pow_le hpos hr1)
      ((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _)

private theorem freeIter_genfun {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasSum (fun j => z ^ j * Heat.mass (freeIter (j + 1)).val)
      (1 / (Real.sqrt (1 - z) ^ 3 * (1 + Real.sqrt (1 - z)))) := by
  set a : ℝ := Real.sqrt (1 - z)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have ha1 : a < 1 := by nlinarith
  have h1z : 1 - z ≠ 0 := by linarith
  have h1a : 0 < 1 + a := by linarith
  let c : ℝ := a ^ 2 * (1 + a)
  have hc_pos : 0 < c := by positivity
  let g : ℝ → ℝ := fun t => Real.exp (-a * t) / c
  have hg_int : Integrable g Heat.posVolume :=
    (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).div_const c
  have hg_mass : Heat.mass g = 1 / (a ^ 3 * (1 + a)) := by
    unfold Heat.mass g
    rw [integral_div, integral_exp_mul_Ioi (by linarith : -a < 0) 0]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    dsimp only [c]; field_simp; ring
  have hg_kint : ∀ t ≥ 0, Integrable (fun u => Heat.heatK t u * g u) Heat.posVolume := by
    intro t ht
    have : (fun u => Heat.heatK t u * g u) = fun u => (Heat.heatK t u * Real.exp (-a * u)) / c := by
      funext u; simp [g, mul_div_assoc]
    rw [this]
    exact (Heat.heat_propagate_linear_integrable (by linarith : -1 < a) ht).div_const c
  have hg_fixed : ∀ t ≥ 0, Heat.heatH t / (1 - z) + z * Heat.flow g t = g t := by
    intro t ht
    have hres := Heat.propagate_exp_resolvent ha0 ha1 ht
    have hfg : Heat.flow g t = Heat.flow (fun u => Real.exp (-a * u) / (1 + a)) t / a ^ 2 := by
      unfold Heat.flow Heat.mass g
      have : (fun u => Heat.heatK t u * (Real.exp (-a * u) / c)) =
          fun u => (Heat.heatK t u * (Real.exp (-a * u) / (1 + a))) / a ^ 2 := by
        funext u; dsimp only [c]; rw [mul_div_assoc, div_div, mul_comm (1 + a)]
      rw [this, integral_div]
    rw [hfg, ← ha2, show z = 1 - a ^ 2 by linarith]
    dsimp only [g, c]
    calc Heat.heatH t / a ^ 2 + (1 - a ^ 2) * (Heat.flow (fun u => Real.exp (-a * u) / (1 + a)) t / a ^ 2)
        = (Heat.heatH t + (1 - a ^ 2) * Heat.flow (fun u => Real.exp (-a * u) / (1 + a)) t) / a ^ 2 := by ring
      _ = (Real.exp (-a * t) / (1 + a)) / a ^ 2 := by rw [hres]
      _ = Real.exp (-a * t) / (a ^ 2 * (1 + a)) := by rw [div_div, mul_comm (1 + a)]
  let S : ℕ → ℝ → ℝ := fun N t => ∑ j ∈ Finset.range N, z ^ j * (freeIter (j + 1)).val t
  have hS_int : ∀ N, Integrable (S N) Heat.posVolume := by
    intro N
    exact integrable_finset_sum _ fun j _ => (freeIter (j + 1)).integrable.const_mul _
  have hS_kint : ∀ N t, Integrable (fun u => Heat.heatK t u * S N u) Heat.posVolume := by
    intro N t
    have : (fun u => Heat.heatK t u * S N u) =
        fun u => ∑ j ∈ Finset.range N, z ^ j * (Heat.heatK t u * (freeIter (j + 1)).val u) := by
      funext u; dsimp only [S]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [this]
    exact integrable_finset_sum _ fun j _ => (Heat.multiply_heatK_integrable (freeIter (j + 1)) t).const_mul _
  have hS_rec : ∀ N t, S (N + 1) t =
      Heat.heatH t * (∑ j ∈ Finset.range (N + 1), z ^ j) + z * Heat.flow (S N) t := by
    intro N t
    dsimp only [S]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, one_mul, mul_add, mul_one]
    have hf1 : (freeIter 1).val t = Heat.heatH t := by
      change Heat.heatH t + Heat.flow (fun _ => 0) t = Heat.heatH t
      simp [Heat.flow, Heat.mass]
    rw [hf1]
    have hflowS : Heat.flow (fun u => ∑ j ∈ Finset.range N, z ^ j * (freeIter (j + 1)).val u) t =
        ∑ j ∈ Finset.range N, z ^ j * Heat.flow (freeIter (j + 1)).val t := by
      rw [flow_finset_sum]
      · apply Finset.sum_congr rfl
        intro j _
        unfold Heat.flow Heat.mass
        simp_rw [← mul_assoc, mul_comm (Heat.heatK t _) (z ^ j), mul_assoc, integral_const_mul]
      · intro j _
        have : (fun u => Heat.heatK t u * (z ^ j * (freeIter (j + 1)).val u)) =
            fun u => z ^ j * (Heat.heatK t u * (freeIter (j + 1)).val u) := by funext u; ring
        rw [this]
        exact (Heat.multiply_heatK_integrable (freeIter (j + 1)) t).const_mul _
    rw [hflowS, Finset.mul_sum, Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range N, z ^ (j + 1) * (freeIter (j + 1 + 1)).val t =
        (∑ j ∈ Finset.range N, Heat.heatH t * z ^ (j + 1)) +
        (∑ j ∈ Finset.range N, z * (z ^ j * Heat.flow (freeIter (j + 1)).val t)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change z ^ (j + 1) * (Heat.heatH t + Heat.flow (freeIter (j + 1)).val t) = _
      rw [pow_succ']
      ring
    rw [hsplit]
    ring
  let err : ℕ → ℝ → ℝ := fun N t => g t - S N t
  have herr_rec : ∀ N {t : ℝ}, 0 ≤ t →
      err (N + 1) t = (z ^ (N + 1) / (1 - z)) * Heat.heatH t + z * Heat.flow (err N) t := by
    intro N t ht
    dsimp only [err]
    rw [hS_rec N t]
    have hfix := hg_fixed t ht
    have hgeom : 1 / (1 - z) - ∑ j ∈ Finset.range (N + 1), z ^ j = z ^ (N + 1) / (1 - z) := by
      rw [geom_sum_eq hz1.ne]
      field_simp [show z - 1 ≠ 0 by linarith, h1z]
      ring
    have hflow_sub : Heat.flow (fun u => g u - S N u) t = Heat.flow g t - Heat.flow (S N) t := by
      unfold Heat.flow Heat.mass
      simp_rw [mul_sub]
      exact integral_sub (hg_kint t ht) (hS_kint N t)
    rw [hflow_sub]
    calc g t - (Heat.heatH t * (∑ j ∈ Finset.range (N + 1), z ^ j) + z * Heat.flow (S N) t)
        = (Heat.heatH t / (1 - z) + z * Heat.flow g t) -
          (Heat.heatH t * (∑ j ∈ Finset.range (N + 1), z ^ j) + z * Heat.flow (S N) t) := by
            rw [hfix]
      _ = Heat.heatH t * (1 / (1 - z) - ∑ j ∈ Finset.range (N + 1), z ^ j) +
          z * (Heat.flow g t - Heat.flow (S N) t) := by ring
      _ = (z ^ (N + 1) / (1 - z)) * Heat.heatH t + z * (Heat.flow g t - Heat.flow (S N) t) := by
            rw [hgeom]; ring
  have herr_nn : ∀ N {t : ℝ}, 0 ≤ t → 0 ≤ err N t := by
    intro N
    induction N with
    | zero =>
      intro t _
      simp [err, S, g]
      positivity
    | succ N ih =>
      intro t ht
      rw [herr_rec N ht]
      have hf_nn : 0 ≤ Heat.flow (err N) t := by
        unfold Heat.flow Heat.mass
        apply setIntegral_nonneg measurableSet_Ioi
        intro u hu
        exact mul_nonneg (Heat.heatK_nonneg t u) (ih hu.le)
      have h1 : 0 ≤ z ^ (N + 1) / (1 - z) * Heat.heatH t :=
        mul_nonneg (div_nonneg (pow_nonneg hz0.le _) (by linarith)) (Heat.heatH_nonneg t)
      linarith [mul_nonneg hz0.le hf_nn]
  have herr_flow_le : ∀ N, Heat.mass (Heat.flow (err N)) ≤ Heat.mass (err N) := by
    intro N
    let d : Heat.Density := {
      val := fun t => if 0 ≤ t then c * err N t else 0
      measurable := by
        have hg_m : Measurable g :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div_const c
        have hS_m : Measurable (S N) :=
          Finset.measurable_sum _ fun j _ => (freeIter (j + 1)).measurable.const_mul _
        exact ((hg_m.sub hS_m).const_mul c).ite measurableSet_Ici measurable_const
      integrable := by
        have heq : (fun t => if 0 ≤ t then c * err N t else 0) =ᵐ[Heat.posVolume]
            fun t => c * err N t := by
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
          have h0 : 0 ≤ t := le_of_lt ht
          simp [h0]
        exact ((hg_int.sub (hS_int N)).const_mul c).congr heq.symm
      nonneg := fun t => by
        by_cases ht : 0 ≤ t
        · simp [ht]; exact mul_nonneg hc_pos.le (herr_nn N ht)
        · simp [ht]
      bound := fun t ht => by
        simp only [ht, ↓reduceIte]
        have hS_nn : 0 ≤ S N t := Finset.sum_nonneg fun j _ =>
          mul_nonneg (pow_nonneg hz0.le _) ((freeIter (j + 1)).nonneg t)
        have hg_le : c * g t ≤ 1 := by
          dsimp only [g]
          rw [mul_div_cancel₀ _ hc_pos.ne']
          exact Real.exp_le_one_iff.mpr (by nlinarith)
        dsimp only [err]
        nlinarith
    }
    have hfm := Heat.flow_mass d
    have hpair_nn : 0 ≤ Heat.heatPair Heat.heatH d.val :=
      integral_nonneg fun x => mul_nonneg (Heat.heatH_nonneg x) (d.nonneg x)
    have hd_mass : Heat.mass d.val = c * Heat.mass (err N) := by
      unfold Heat.mass
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht; have h0 : 0 ≤ t := le_of_lt ht; simp [d, h0]
    have hd_flow : Heat.mass (Heat.flow d.val) = c * Heat.mass (Heat.flow (err N)) := by
      unfold Heat.mass
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      unfold Heat.flow Heat.mass
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have h0 : 0 ≤ u := le_of_lt hu
      simp only [d, h0, ↓reduceIte]; ring
    rw [hd_flow, hd_mass] at hfm
    nlinarith
  have herr_mass_bound : ∀ N, Heat.mass (err N) ≤ z ^ N * (Heat.mass g + (N : ℝ) / (2 * (1 - z))) := by
    intro N
    induction N with
    | zero =>
      simp [err, S]
    | succ N ih =>
      have hstep : Heat.mass (err (N + 1)) =
          (z ^ (N + 1) / (1 - z)) * Heat.mass Heat.heatH + z * Heat.mass (Heat.flow (err N)) := by
        have hcongr : Heat.mass (err (N + 1)) =
            Heat.mass (fun t => (z ^ (N + 1) / (1 - z)) * Heat.heatH t + z * Heat.flow (err N) t) := by
          unfold Heat.mass
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht; exact herr_rec N ht.le
        rw [hcongr]
        have hfl_int : Integrable (Heat.flow (err N)) Heat.posVolume := by
          have : (fun t => Heat.flow (err N) t) =ᵐ[Heat.posVolume]
              fun t => (err (N + 1) t - (z ^ (N + 1) / (1 - z)) * Heat.heatH t) / z := by
            refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
            have hr := herr_rec N (le_of_lt ht)
            rw [eq_div_iff hz0.ne']
            linarith
          exact (((hg_int.sub (hS_int (N + 1))).sub
            ((Heat.heatH_integrable 0).const_mul _)).div_const z).congr this.symm
        unfold Heat.mass
        rw [integral_add ((Heat.heatH_integrable 0).const_mul _) (hfl_int.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hstep, mass_heatH]
      have h1 := herr_flow_le N
      have h2 := mul_le_mul_of_nonneg_left (h1.trans ih) hz0.le
      calc z ^ (N + 1) / (1 - z) * (1 / 2) + z * Heat.mass (Heat.flow (err N))
          ≤ z ^ (N + 1) / (1 - z) * (1 / 2) +
            z * (z ^ N * (Heat.mass g + (N : ℝ) / (2 * (1 - z)))) := by linarith
        _ = z ^ (N + 1) * (Heat.mass g + ((N + 1 : ℕ) : ℝ) / (2 * (1 - z))) := by
            push_cast; rw [pow_succ]; field_simp [h1z]; ring
  have hsum_eq : ∀ N, ∑ j ∈ Finset.range N, z ^ j * Heat.mass (freeIter (j + 1)).val =
      Heat.mass g - Heat.mass (err N) := by
    intro N
    have hS_mass : Heat.mass (S N) = ∑ j ∈ Finset.range N, z ^ j * Heat.mass (freeIter (j + 1)).val := by
      unfold Heat.mass S
      rw [integral_finset_sum _ fun j _ => (freeIter (j + 1)).integrable.const_mul _]
      apply Finset.sum_congr rfl
      intro j _
      exact integral_const_mul _ _
    have herr_sub : Heat.mass (err N) = Heat.mass g - Heat.mass (S N) := by
      unfold Heat.mass err
      exact integral_sub hg_int (hS_int N)
    linarith
  have herr_tendsto : Tendsto (fun N => Heat.mass (err N)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => ?_) herr_mass_bound ?_
    · unfold Heat.mass
      exact setIntegral_nonneg measurableSet_Ioi fun t ht => herr_nn N ht.le
    · have h1 : Tendsto (fun N : ℕ => z ^ N * Heat.mass g) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1).mul_const (Heat.mass g)
      have h2 : Tendsto (fun N : ℕ => (N : ℝ) * z ^ N) atTop (𝓝 0) := by
        refine squeeze_zero (fun N => by positivity) (nat_mul_pow_le hz0 hz1) ?_
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ (1 + z) / 2)
          (by linarith : (1 + z) / 2 < 1)).const_mul (2 * z / (1 - z))
      have h3 : Tendsto (fun N : ℕ => z ^ N * ((N : ℝ) / (2 * (1 - z)))) atTop (𝓝 0) := by
        have := h2.div_const (2 * (1 - z))
        simpa [mul_comm, mul_div_assoc] using this
      have h4 := h1.add h3
      simp only [add_zero] at h4
      exact h4.congr fun N => by ring
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · rw [← hg_mass]
    have := (tendsto_const_nhds (x := Heat.mass g)).sub herr_tendsto
    simp only [sub_zero] at this
    exact this.congr fun N => (hsum_eq N).symm
  · intro j
    exact mul_nonneg (pow_nonneg hz0.le _) (integral_nonneg fun t => (freeIter (j + 1)).nonneg t)

private def centralC (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k

private theorem centralC_nonneg (k : ℕ) : 0 ≤ centralC k := by
  unfold centralC; positivity

private theorem centralC_succ (k : ℕ) :
    ((k : ℝ) + 1) * centralC (k + 1) = ((k : ℝ) + 1 / 2) * centralC k := by
  unfold centralC
  have hrec : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k := by
    have h1 := Nat.succ_mul_choose_eq (2 * k + 1) k
    have h2 := Nat.succ_mul_choose_eq (2 * k) k
    have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
      have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      simpa [show 2 * k + 1 - k = k + 1 by omega] using this
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    have h1' : (2 * k + 2) * Nat.choose (2 * k + 1) k =
        Nat.choose (2 * k + 1 + 1) (k + 1) * (k + 1) := by simpa [Nat.succ_eq_add_one] using h1
    have h2' : (2 * k + 1) * Nat.choose (2 * k) k =
        Nat.choose (2 * k + 1) (k + 1) * (k + 1) := by simpa [Nat.succ_eq_add_one] using h2
    rw [hsym] at h2'
    nlinarith
  have hrecR : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hrec
  rw [pow_succ]
  field_simp [pow_ne_zero k (by norm_num : (4 : ℝ) ≠ 0)]
  linear_combination (2 * (4 : ℝ) ^ k) * hrecR

private theorem centralC_le_one (k : ℕ) : centralC k ≤ 1 := by
  induction k with
  | zero => simp [centralC]
  | succ k ih =>
    have h := centralC_succ k
    have hnn := centralC_nonneg k
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    nlinarith

private theorem catalan_series_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 2) :
    HasSum (fun j : ℕ => z ^ j * ((2 * (j : ℝ) + 3) * centralC (j + 1) - 1))
      (1 / (Real.sqrt (1 - z) ^ 3 * (1 + Real.sqrt (1 - z)))) := by
  let F : ℝ → ℝ := fun x => ∑' k : ℕ, centralC k * x ^ k
  let F' : ℝ → ℝ := fun x => ∑' k : ℕ, centralC k * ((k : ℝ) * x ^ (k - 1))
  have hu : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) := by
    have h := summable_nat_mul_pow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have h2 := h.mul_left (2 : ℝ)
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring_nf; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hF_deriv : ∀ x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt F (F' x) x := by
    intro x hx
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun k y _ => (hasDerivAt_pow k y).const_mul (centralC k))
      (fun k y hy => ?_)
      (show (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) by constructor <;> norm_num)
      (by
        refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
        · cases k <;> simp [centralC_nonneg]
        · cases k <;> simp [centralC])
      hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (centralC_nonneg k),
      abs_of_nonneg (Nat.cast_nonneg k), abs_pow]
    have h1 : |y| ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) _
    have h2 : centralC k * ((k : ℝ) * |y| ^ (k - 1)) ≤ 1 * ((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) := by
      gcongr; exact centralC_le_one k
    linarith
  have hF_ode : ∀ x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), 2 * (1 - x) * F' x = F x := by
    intro x hx
    have hsum_F' : Summable (fun k : ℕ => centralC k * ((k : ℝ) * x ^ (k - 1))) := by
      refine Summable.of_norm_bounded _ hu fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (centralC_nonneg k),
        abs_of_nonneg (Nat.cast_nonneg k), abs_pow]
      have h1 : |x| ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) :=
        pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) _
      have h2 : centralC k * ((k : ℝ) * |x| ^ (k - 1)) ≤ 1 * ((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) := by
        gcongr; exact centralC_le_one k
      linarith
    have hsum_F : Summable (fun k : ℕ => centralC k * x ^ k) := by
      refine Summable.of_norm_bounded _
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (centralC_nonneg k), abs_pow]
      have h1 : |x| ^ k ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) _
      have h2 : centralC k * |x| ^ k ≤ 1 * (1 / 2 : ℝ) ^ k := by gcongr; exact centralC_le_one k
      linarith
    have hshift : F' x = ∑' k : ℕ, ((k : ℝ) + 1) * centralC (k + 1) * x ^ k := by
      dsimp only [F']
      rw [hsum_F'.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
      congr 1; funext k; push_cast; ring
    have hshift2 : F' x = ∑' k : ℕ, (((k : ℝ) * centralC k * x ^ k) + (1 / 2 : ℝ) * (centralC k * x ^ k)) := by
      rw [hshift]
      congr 1; funext k
      rw [centralC_succ k]
      ring
    have hsum_kx : Summable (fun k : ℕ => (k : ℝ) * centralC k * x ^ k) := by
      have h := hsum_F'.mul_left x
      refine h.congr fun k => ?_
      cases k with
      | zero => simp
      | succ k => simp [pow_succ]; ring
    have hkx_eq : (∑' k : ℕ, (k : ℝ) * centralC k * x ^ k) = x * F' x := by
      dsimp only [F']
      rw [← tsum_mul_left]
      congr 1; funext k
      cases k with
      | zero => simp
      | succ k => simp [pow_succ]; ring
    have hEq : F' x = x * F' x + (1 / 2 : ℝ) * F x := by
      calc F' x = ∑' k : ℕ, (((k : ℝ) * centralC k * x ^ k) + (1 / 2 : ℝ) * (centralC k * x ^ k)) := hshift2
        _ = (∑' k : ℕ, (k : ℝ) * centralC k * x ^ k) + (∑' k : ℕ, (1 / 2 : ℝ) * (centralC k * x ^ k)) :=
            hsum_kx.tsum_add (hsum_F.mul_left (1 / 2 : ℝ))
        _ = x * F' x + (1 / 2 : ℝ) * F x := by rw [hkx_eq, tsum_mul_left]
    linarith
  let H : ℝ → ℝ := fun x => Real.sqrt (1 - x) * F x
  have hH_deriv : ∀ x ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt H 0 x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hsq : HasDerivAt (fun y => Real.sqrt (1 - y)) (-(1 / (2 * Real.sqrt (1 - x)))) x := by
      have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hrp := hsub.rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1x.ne')
      have hfn : (fun y => Real.sqrt (1 - y)) = (fun y => (1 - y) ^ (1 / 2 : ℝ)) := by
        funext y; exact Real.sqrt_eq_rpow (1 - y)
      rw [hfn]
      convert hrp using 1
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow]
      ring
    convert hsq.mul (hF_deriv x hx) using 1
    have hode := hF_ode x hx
    have hsr : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
    have hsq2 : Real.sqrt (1 - x) * Real.sqrt (1 - x) = 1 - x := Real.mul_self_sqrt h1x.le
    field_simp [hsr]
    have : Real.sqrt (1 - x) * F' x * (2 * Real.sqrt (1 - x)) = 2 * (1 - x) * F' x := by
      calc Real.sqrt (1 - x) * F' x * (2 * Real.sqrt (1 - x))
          = 2 * (Real.sqrt (1 - x) * Real.sqrt (1 - x)) * F' x := by ring
        _ = 2 * (1 - x) * F' x := by rw [hsq2]
    linarith
  have hHz : H z = H 0 := Classical.byContradiction fun hne => by
    have hcont : ContinuousOn H (Set.Icc 0 z) := fun x hx =>
      (hH_deriv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ H (Set.Ioo 0 z) := fun x hx =>
      (hH_deriv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope H hz0 hcont hdiff
    rw [(hH_deriv c ⟨by linarith [hc.1], by linarith [hc.2]⟩).deriv] at hce
    have hnum : H z - H 0 = 0 := by
      have := (div_eq_zero_iff.mp hce.symm).resolve_right (by linarith)
      exact this
    exact hne (sub_eq_zero.mp hnum)
  have hH0 : H 0 = 1 := by
    dsimp only [H, F]
    rw [sub_zero, Real.sqrt_one, one_mul, tsum_eq_single 0]
    · simp [centralC]
    · intro k hk; simp [zero_pow hk]
  have hFz : F z = 1 / Real.sqrt (1 - z) := by
    have hsr : Real.sqrt (1 - z) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have h1 : Real.sqrt (1 - z) * F z = 1 := hHz.trans hH0
    field_simp [hsr]; linarith
  have hF'z : F' z = 1 / (2 * (1 - z) * Real.sqrt (1 - z)) := by
    have hode := hF_ode z ⟨by linarith, hz1⟩
    rw [hFz] at hode
    have h1z : 1 - z ≠ 0 := by linarith
    have hsr : Real.sqrt (1 - z) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [h1z, hsr] at hode ⊢
    linarith
  have hsum_F : Summable (fun k : ℕ => centralC k * z ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (centralC_nonneg k) (pow_nonneg hz0.le _))
      (fun k => ?_) (summable_geometric_of_lt_one hz0.le (by linarith))
    have := mul_le_mul_of_nonneg_right (centralC_le_one k) (pow_nonneg hz0.le k)
    linarith
  have hsum_kz : Summable (fun k : ℕ => (k : ℝ) * centralC k * z ^ k) := by
    have hu' : Summable (fun k : ℕ => (k : ℝ) * z ^ k) :=
      summable_nat_mul_pow hz0.le (by linarith)
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (centralC_nonneg k)) (pow_nonneg hz0.le k)) (fun k => ?_) hu'
    have := mul_le_mul_of_nonneg_left (centralC_le_one k) (show 0 ≤ (k : ℝ) * z ^ k by positivity)
    linarith
  have hsum_2k1 : HasSum (fun k : ℕ => (2 * (k : ℝ) + 1) * centralC k * z ^ k)
      (1 / Real.sqrt (1 - z) ^ 3) := by
    have hkz : HasSum (fun k : ℕ => (k : ℝ) * centralC k * z ^ k) (z * F' z) := by
      have h1 : (∑' k : ℕ, (k : ℝ) * centralC k * z ^ k) = z * F' z := by
        dsimp only [F']
        rw [← tsum_mul_left]
        congr 1; funext k
        cases k with
        | zero => simp
        | succ k => simp [pow_succ]; ring
      rw [← h1]
      exact hsum_kz.hasSum
    have hcomb := (hkz.mul_left 2).add hsum_F.hasSum
    have hval : 2 * (z * F' z) + F z = 1 / Real.sqrt (1 - z) ^ 3 := by
      rw [hF'z, hFz]
      have h1z : 1 - z ≠ 0 := by linarith
      have hsr : Real.sqrt (1 - z) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hsq2 : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
      have hsq3 : Real.sqrt (1 - z) ^ 3 = (1 - z) * Real.sqrt (1 - z) := by
        rw [pow_succ, hsq2]
      rw [hsq3]
      field_simp [h1z, hsr]
      ring
    rw [hval] at hcomb
    refine hcomb.congr_fun fun k => by ring
  have hsum_geom : HasSum (fun k : ℕ => z ^ k) (1 / (1 - z)) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hz0.le (by linarith)
  have hdiff := hsum_2k1.sub hsum_geom
  have hshift := (hasSum_nat_add_iff' 1).mpr hdiff
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
    centralC, Nat.choose_zero_right, Nat.cast_one, pow_zero, div_one, mul_one, sub_self, sub_zero] at hshift
  have hdiv := hshift.div_const z
  have htarget : (1 / Real.sqrt (1 - z) ^ 3 - 1 / (1 - z)) / z =
      1 / (Real.sqrt (1 - z) ^ 3 * (1 + Real.sqrt (1 - z))) := by
    set r := Real.sqrt (1 - z)
    have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have h1z : 1 - z = r ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hz_eq : z = 1 - r ^ 2 := by linarith
    have h1r : 1 + r ≠ 0 := by positivity
    rw [h1z, hz_eq]
    have h1r2 : 1 - r ^ 2 ≠ 0 := by linarith
    field_simp [hr, h1r, h1r2]
    ring
  rw [htarget] at hdiv
  refine hdiv.congr_fun fun j => ?_
  rw [pow_succ']
  dsimp only [centralC]
  push_cast
  field_simp [hz0.ne']
  ring

private theorem power_series_coeff_eq {a b : ℕ → ℝ}
    (ha : ∀ n, |a n| ≤ (n : ℝ) + 1) (hb : ∀ n, |b n| ≤ 2 * (n : ℝ) + 3)
    (heq : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), (∑' j, z ^ j * a j) = ∑' j, z ^ j * b j) :
    ∀ k, a k = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let d : ℕ → ℝ := fun n => a n - b n
    have hd_bound : ∀ n, |d n| ≤ 3 * (n : ℝ) + 4 := by
      intro n
      calc |a n - b n| ≤ |a n| + |b n| := abs_sub _ _
        _ ≤ ((n : ℝ) + 1) + (2 * (n : ℝ) + 3) := add_le_add (ha n) (hb n)
        _ = 3 * (n : ℝ) + 4 := by ring
    have hsum_major : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m * (3 * ((k + 1 + m : ℕ) : ℝ) + 4)) := by
      have h1 : Summable (fun m : ℕ => (m : ℝ) * (1 / 2 : ℝ) ^ m) :=
        summable_nat_mul_pow (by norm_num) (by norm_num)
      have h2 : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h3 := (h1.mul_left 3).add (h2.mul_left (3 * ((k + 1 : ℕ) : ℝ) + 4))
      refine h3.congr fun m => ?_
      push_cast; ring
    let C : ℝ := ∑' m : ℕ, (1 / 2 : ℝ) ^ m * (3 * ((k + 1 + m : ℕ) : ℝ) + 4)
    have hC_nn : 0 ≤ C := tsum_nonneg fun m => by positivity
    have hdk_le : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), |d k| ≤ z * C := by
      intro z hz
      have hsum_a : Summable (fun j => z ^ j * a j) := by
        have h1 : Summable (fun j : ℕ => (j : ℝ) * z ^ j) :=
          summable_nat_mul_pow hz.1.le (by linarith [hz.2])
        have h2 : Summable (fun j : ℕ => z ^ j) :=
          summable_geometric_of_lt_one hz.1.le (by linarith [hz.2])
        refine Summable.of_norm_bounded _ (h1.add h2) fun j => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.1.le _)]
        have := mul_le_mul_of_nonneg_left (ha j) (pow_nonneg hz.1.le j)
        linarith
      have hsum_b : Summable (fun j => z ^ j * b j) := by
        have h1 : Summable (fun j : ℕ => (j : ℝ) * z ^ j) :=
          summable_nat_mul_pow hz.1.le (by linarith [hz.2])
        have h2 : Summable (fun j : ℕ => z ^ j) :=
          summable_geometric_of_lt_one hz.1.le (by linarith [hz.2])
        refine Summable.of_norm_bounded _ ((h1.mul_left 2).add (h2.mul_left 3)) fun j => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.1.le _)]
        have := mul_le_mul_of_nonneg_left (hb j) (pow_nonneg hz.1.le j)
        linarith
      have hsum_d : Summable (fun j => z ^ j * d j) := by
        refine (hsum_a.sub hsum_b).congr fun j => ?_
        dsimp only [d]; ring
      have hzero : (∑' j, z ^ j * d j) = 0 := by
        have : (fun j => z ^ j * d j) = fun j => z ^ j * a j - z ^ j * b j := by
          funext j; dsimp only [d]; ring
        rw [this, hsum_a.tsum_sub hsum_b, heq z hz, sub_self]
      rw [← hsum_d.sum_add_tsum_nat_add (k + 1)] at hzero
      have hpref : ∑ j ∈ Finset.range (k + 1), z ^ j * d j = z ^ k * d k := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        simp [d, ih j hjk]
      rw [hpref] at hzero
      have htail_eq : ∑' m, z ^ (m + (k + 1)) * d (m + (k + 1)) =
          z ^ (k + 1) * ∑' m, z ^ m * d (k + 1 + m) := by
        rw [← tsum_mul_left]
        congr 1; funext m
        rw [pow_add, add_comm m (k + 1)]; ring
      rw [htail_eq] at hzero
      have hdk_eq : d k = -(z * ∑' m, z ^ m * d (k + 1 + m)) := by
        have hzk : z ^ k ≠ 0 := pow_ne_zero k hz.1.ne'
        have h1 : z ^ k * (d k + z * ∑' m, z ^ m * d (k + 1 + m)) = 0 := by
          rw [mul_add, ← mul_assoc, ← pow_succ]; exact hzero
        have h2 := (mul_eq_zero.mp h1).resolve_left hzk
        linarith
      rw [hdk_eq, abs_neg, abs_mul, abs_of_nonneg hz.1.le]
      apply mul_le_mul_of_nonneg_left _ hz.1.le
      have hsum_tail : Summable (fun m => |z ^ m * d (k + 1 + m)|) := by
        refine Summable.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => ?_) hsum_major
        rw [abs_mul, abs_of_nonneg (pow_nonneg hz.1.le _)]
        exact mul_le_mul (pow_le_pow_left₀ hz.1.le hz.2.le m) (hd_bound (k + 1 + m))
          (abs_nonneg _) (pow_nonneg (by norm_num) m)
      calc |∑' m, z ^ m * d (k + 1 + m)|
          ≤ ∑' m, |z ^ m * d (k + 1 + m)| := by
            have hnorm : Summable (fun m => ‖z ^ m * d (k + 1 + m)‖) := by
              simpa only [Real.norm_eq_abs] using hsum_tail
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
        _ ≤ C := by
          apply hsum_tail.tsum_le_tsum _ hsum_major
          intro m
          rw [abs_mul, abs_of_nonneg (pow_nonneg hz.1.le _)]
          exact mul_le_mul (pow_le_pow_left₀ hz.1.le hz.2.le m) (hd_bound (k + 1 + m))
            (abs_nonneg _) (pow_nonneg (by norm_num) m)
    by_contra hne
    have hpos : 0 < |d k| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let z0 : ℝ := min (1 / 4) (|d k| / (2 * (C + 1)))
    have hz0_pos : 0 < z0 := lt_min (by norm_num) (div_pos hpos (by linarith))
    have hz0_lt : z0 < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hbound := hdk_le z0 ⟨hz0_pos, hz0_lt⟩
    have hz0_le : z0 ≤ |d k| / (2 * (C + 1)) := min_le_right _ _
    have h1 : z0 * C ≤ (|d k| / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right hz0_le hC_nn
    have h2 : (|d k| / (2 * (C + 1))) * C < |d k| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (C + 1))]
      nlinarith
    linarith

private theorem mass_freeIter_exact (m : ℕ) :
    Heat.mass (freeIter (m + 1)).val = (2 * (m : ℝ) + 3) * centralC (m + 1) - 1 := by
  refine power_series_coeff_eq
    (a := fun j => Heat.mass (freeIter (j + 1)).val)
    (b := fun j => (2 * (j : ℝ) + 3) * centralC (j + 1) - 1) ?_ ?_ ?_ m
  · intro n
    have hnn : 0 ≤ Heat.mass (freeIter (n + 1)).val :=
      integral_nonneg fun t => (freeIter (n + 1)).nonneg t
    rw [abs_of_nonneg hnn]
    have hle := mass_freeIter_le (n + 1)
    push_cast at hle
    linarith
  · intro n
    have h1 : 0 ≤ centralC (n + 1) := centralC_nonneg (n + 1)
    have h2 : centralC (n + 1) ≤ 1 := centralC_le_one (n + 1)
    dsimp only
    rw [abs_le]
    constructor <;> nlinarith
  · intro z hz
    rw [(freeIter_genfun hz.1 (by linarith [hz.2])).tsum_eq,
      (catalan_series_eq hz.1 hz.2).tsum_eq]

/-- Exact Catalan free-spill identity for every `m : ℕ`:
`spill (leftOut (replicate m none) noDensity) = (2*m + 3) * C(2m+2, m+1) / 4^(m+1) - 3/2`. -/
theorem free_spill_exact_catalan (m : ℕ) :
    Heat.spill (Heat.leftOut (List.replicate m none) Heat.noDensity) =
      (2 * (m : ℝ) + 3) * centralC (m + 1) - 3 / 2 := by
  unfold Heat.spill
  rw [freeIter_eq_leftOut_val]
  change Heat.spill (freeIter m) = _
  rw [spill_freeIter, mass_freeIter_exact]
  ring

/-- Unconditional sharp Catalan/Heat bound on `Heat.crossCharge w` for every `n ≥ 2` and `w : Word n`. -/
theorem crossCharge_le_heatCatalanH_sub_one {n : ℕ} (hn : 2 ≤ n) (w : Word n) :
    Heat.crossCharge w ≤ heatCatalanH n - 1 := by
  have h1 := three_halves_crossCharge_le_free_spill hn w
  rw [free_spill_exact_catalan (n - 2)] at h1
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]; norm_num
  have hsub1 : n - 2 + 1 = n - 1 := by omega
  have hH : heatCatalanH n - 1 = (2 / 3 : ℝ) * ((2 * ((n - 2 : ℕ) : ℝ) + 3) * centralC (n - 2 + 1) - 3 / 2) := by
    rw [hcast, hsub1]
    unfold heatCatalanH centralC
    have h2n : 2 * (n - 1) = 2 * n - 2 := by omega
    rw [h2n]
    ring
  linarith

end CatalanExact

/-! ## 8. Unconditional End-to-End `OneExponent.D` No-Go for `2 ≤ n ≤ 73` -/

/-- Unconditional frozen-word contraction bounded directly by `heatCatalanH n` for all `n ≥ 2`, `s ≥ 0`. -/
theorem Z_le_heat_contracted {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) (w : Word n) :
    Z s w ≤ 1 + (4 : ℝ) ^ (-(s / 2)) * (heatCatalanH n - 1) := by
  have h1 := Z_le_one_add_crossCharge hs w
  have h2 := crossCharge_le_heatCatalanH_sub_one hn w
  have h4nn : 0 ≤ (4 : ℝ) ^ (-(s / 2)) := Real.rpow_nonneg (by norm_num) _
  linarith [mul_le_mul_of_nonneg_left h2 h4nn]

/-- Unconditional frozen-pressure contraction on `OneExponent.D s n` for all `n ≥ 2`, `s ≥ 0`. -/
theorem D_le_heat_contracted {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    OneExponent.D s n ≤ 1 + (4 : ℝ) ^ (-(s / 2)) * (heatCatalanH n - 1) := by
  unfold OneExponent.D
  exact ciSup_le fun w => Z_le_heat_contracted hn hs w

/-- Unconditional end-to-end finite no-go on frozen `OneExponent.D s n` for `2 ≤ n ≤ 73`
and all `s ≥ 153 / 400`: `log (D s n) / log n < 153 / 400` (zero abstract scalar premises). -/
theorem finite_D_cannot_beat_153_400 {n : ℕ} (hn2 : 2 ≤ n) (hn73 : n ≤ 73)
    {s : ℝ} (hs : (153 : ℝ) / 400 ≤ s) :
    Real.log (OneExponent.D s n) / Real.log (n : ℝ) < 153 / 400 := by
  have hD_pos : 0 < OneExponent.D s n := D_pos (by linarith) (by omega)
  have hD_le : OneExponent.D s n - 1 ≤ (4 : ℝ) ^ (-(s / 2)) * (heatCatalanH n - 1) := by
    linarith [D_le_heat_contracted hn2 (by linarith : (0 : ℝ) ≤ s)]
  have hH_ge : 1 ≤ heatCatalanH n := by
    have h0 : (0 : ℝ) ≤ Heat.crossCharge (.stop : Word n) := by simp [Heat.crossCharge]
    linarith [crossCharge_le_heatCatalanH_sub_one hn2 (.stop : Word n)]
  exact finite_tree_cannot_beat_153_400 hn2 hn73 hs hH_ge le_rfl hD_pos hD_le

end
end OneExponent.FiniteNoGo73
