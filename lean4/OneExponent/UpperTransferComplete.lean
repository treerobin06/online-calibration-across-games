import OneExponent.MainEquivalence
import OneExponent.DebtRounding
import OneExponent.FiniteUpper
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Checked pressure normalization and boundary upper transfers. -/
noncomputable section
namespace OneExponent
open Filter Topology Real

/-- A uniform constant, even only eventually, cannot hide a pressure violation.
The existing rate theorem uses `D_power`, by induction from `D_supermultiplicative`. -/
theorem pass_of_eventual_constant_pressure {s C : ℝ} (hs : 0 ≤ s) (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, D s n ≤ C * (n : ℝ) ^ s) : Pass s := by
  apply (pass_iff_d hs).2
  have htop : Tendsto (fun n : ℕ => s + log C / log n) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.add (log_constant_zero (log C))
  apply le_of_tendsto_of_tendsto (rate_limit hs) htop
  filter_upwards [h, eventually_ge_atTop 2] with n hDn hn
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh := log_le_log (D_pos hs (show 1 ≤ n by omega)) hDn
  rw [log_mul hC.ne' (rpow_pos_of_pos hnp s).ne', log_rpow hnp] at hh
  unfold rate
  rw [div_le_iff₀ (alphabet_log_pos hn), add_mul, div_mul_cancel₀ _ (alphabet_log_pos hn).ne']
  linarith

theorem pass_iff_uniform_constant_pressure {s : ℝ} (hs : 0 ≤ s) :
    Pass s ↔ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → D s n ≤ C * (n : ℝ)^s := by
  constructor
  · intro hp
    exact ⟨1, zero_lt_one, fun n hn => by simpa using hp n hn⟩
  · rintro ⟨C,hC,h⟩
    apply pass_of_eventual_constant_pressure hs hC
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact h n hn

/-- The endpoint follows from the finite mesh strategy, not the sharp transfer. -/
theorem upper_bound_endpoint_one : UpperBound 1 := by
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with T hT
  have h := adaptive_two_thirds hT
  rw [show g_of_s_real 1 = 2/3 by norm_num [g_of_s_real]]
  have hl : (1:ℝ) ≤ (L T) ^ (2 - (2:ℝ)/3) := one_le_rpow (L_one T) (by norm_num)
  exact h.trans (le_mul_of_one_le_right (by positivity) hl)

theorem no_pass_endpoint_zero : ¬ Pass 0 := by
  rw [pass_iff (show (0:ℝ) ≤ 0 by norm_num)]
  exact not_le_of_gt star_pos

/-- The exact word predicate gives a bound for each strict word. -/
theorem strict_word_bound_of_pass {s : ℝ} (hs : 0 ≤ s) (hp : Pass s)
    {n : ℕ} (hn : 2 ≤ n) (w : Word n) : Z s w ≤ (n : ℝ)^s :=
  (Z_le_D (by linarith) w).trans (hp n hn)

/-- The main charge in (U4) has the asserted logarithmic exponent
when the rounding parameter is a constant times L squared. -/
theorem u4_rounding_log_power {s k l : ℝ} (hs : 0 ≤ s)
    (hk : 0 < k) (hl : 0 < l) :
    ((k * l^2) * l^(1+s))^(1/(2+s)) =
      k^(1/(2+s)) * l^(2-g_of_s_real s) := by
  have hd : 0 < 2+s := by linarith
  have hpow : l^2 * l^(1+s) = l^(3+s) := by
    rw [← Real.rpow_natCast l 2, ← Real.rpow_add hl]
    norm_num [show (2:ℝ) + (1+s) = 3+s by ring]
  have he : (3+s)*(1/(2+s)) = 2-g_of_s_real s := by
    unfold g_of_s_real
    field_simp [hd.ne']; ring
  rw [mul_assoc, hpow, Real.mul_rpow hk.le (Real.rpow_nonneg hl.le _),
    ← Real.rpow_mul hl.le, he]

end OneExponent

namespace OneExponent
open Real Finset

/-- U1's local pressure loss: the marked event pays even after multiplying by its
reach probability. This does not construct the processed word. -/
theorem balanced_mark_pressure {u v w z p q a : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hsum : u+v=1)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hp : w/(4*u) ≤ p)
    (hq : z/(4*v) ≤ q) (ha : 1 ≤ a) :
    (w*z/16)^a ≤ (2*min u v)*(p*q)^a := by
  have hm : 0 < min u v := lt_min hu hv
  have huv : u*v ≤ min u v := by
    apply le_min
    · nlinarith [mul_nonneg hu.le (show 0 ≤ 1-v by linarith)]
    · nlinarith [mul_nonneg hv.le (show 0 ≤ 1-u by linarith)]
  have hnp : 0 ≤ p := (div_nonneg hw (by positivity)).trans hp
  have hnq : 0 ≤ q := (div_nonneg hz (by positivity)).trans hq
  have hqprod : w*z/16 ≤ (p*q)*(u*v) := by
    have h := mul_le_mul hp hq (div_nonneg hz (by positivity)) hnp
    have he : w/(4*u)*(z/(4*v)) = (w*z/16)/(u*v) := by
      field_simp [hu.ne', hv.ne']
      left; ring
    rw [he, div_le_iff₀ (mul_pos hu hv)] at h
    exact h
  have hun : u*v ≤ 1 := huv.trans ((min_le_left _ _).trans (by linarith))
  calc
    _ ≤ ((p*q)*(u*v))^a := Real.rpow_le_rpow (by positivity) hqprod (by linarith)
    _ = (p*q)^a*(u*v)^a := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (p*q)^a*(u*v)^1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (mul_pos hu hv) hun ha) (by positivity)
    _ ≤ _ := by
      rw [rpow_one, mul_comm (2*min u v)]
      exact mul_le_mul_of_nonneg_left (huv.trans (by linarith)) (by positivity)

/-- U2's algebraic coupon charging, for a given finite family of payments.
The chronological argument that supplies the coupon budget is separate. -/
theorem coupon_run_weighted_charge {ι : Type} (S : Finset ι) (R c : ι → ℝ)
    {s k M B : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hR : ∀ i ∈ S, 0 ≤ R i ∧ R i ≤ M)
    (hpay : ∀ i ∈ S, R i ≤ k*c i) (hbudget : ∑ i ∈ S, c i ≤ B) :
    ∑ i ∈ S, (R i)^(2+s) ≤ k * M^(1+s) * B := by
  calc
    _ ≤ ∑ i ∈ S, (k*M^(1+s))*c i := by
      apply sum_le_sum
      intro i hi
      have hr := hR i hi
      rw [show (2+s : ℝ) = 1+(1+s) by ring, Real.rpow_add' hr.1 (by linarith), rpow_one]
      have h := mul_le_mul (hpay i hi)
        (Real.rpow_le_rpow (z := 1+s) hr.1 hr.2 (by linarith))
        (Real.rpow_nonneg hr.1 _) (mul_nonneg hk (hc i hi))
      convert h using 1; ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hbudget (by positivity)
end OneExponent

namespace OneExponent
open Real

/-- Scalar part of the first rearrangement inequality in U3. -/
theorem u3_ordered_integrand {s x y : ℝ} (hs : 0 ≤ s)
    (hx : 0 < x) (hxy : x ≤ y) :
    (x+y) * x^(1+s) ≤ 2*(x*y)^(1+s/2) := by
  have hy := hx.trans_le hxy
  have ha : 0 ≤ s/2 := by linarith
  have hc : x^(s/2) ≤ y^(s/2) := Real.rpow_le_rpow hx.le hxy ha
  have h1 : x^(1+s) = x^(1+s/2)*x^(s/2) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have h2 : y^(1+s/2) = y*y^(s/2) := by
    rw [Real.rpow_add hy, Real.rpow_one]
  calc
    _ ≤ (2*y)*x^(1+s) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (2*y*x^(1+s/2))*x^(s/2) := by rw [h1]; ring
    _ ≤ (2*y*x^(1+s/2))*y^(s/2) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [Real.mul_rpow hx.le hy.le, h2]; ring

theorem u3_min_integrand {s x y : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y) * (min x y)^(1+s) ≤ 2*(x*y)^(1+s/2) := by
  rcases hx.eq_or_lt with e | a
  · subst x
    simp [min_eq_left hy, Real.zero_rpow (show 1+s ≠ 0 by linarith),
      Real.zero_rpow (show 1+s/2 ≠ 0 by linarith)]
  rcases hy.eq_or_lt with e | b
  · subst y
    simp [min_eq_right hx, Real.zero_rpow (show 1+s ≠ 0 by linarith),
      Real.zero_rpow (show 1+s/2 ≠ 0 by linarith)]
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact u3_ordered_integrand hs a h
  · rw [min_eq_right h, add_comm, mul_comm x y]
    exact u3_ordered_integrand hs b h
end OneExponent

namespace OneExponent
open Real Filter

theorem transfer_level_le_horizon {T : ℕ} (hT : 1 ≤ T) : L T ≤ T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  have hp : ∀ j : ℕ, j+1 ≤ 2^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      omega
  have he := (logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < (k+1:ℕ) by positivity)).2 (by
      rw [Real.rpow_natCast]
      exact_mod_cast hp k)
  have hceil : ⌈logb 2 (↑(k+1) : ℝ)⌉₊ ≤ k := Nat.ceil_le.mpr he
  unfold L
  have hc : (⌈logb 2 (↑(k+1) : ℝ)⌉₊ : ℝ) ≤ (k:ℝ) := by exact_mod_cast hceil
  simp only [Nat.cast_succ] at hc ⊢
  linarith

theorem transfer_charge_absorption {s : ℝ} (hs : 0 ≤ s)
    {T : ℕ} (hT : 1 ≤ T) :
    (T:ℝ)^(1/2:ℝ) ≤ (T:ℝ)^g_of_s_real s * (L T)^(2-g_of_s_real s) ∧
    (L T)^2 ≤ (T:ℝ)^g_of_s_real s * (L T)^(2-g_of_s_real s) := by
  have hden : 0 < 2+s := by linarith
  have hg₁ : (1/2:ℝ) ≤ g_of_s_real s := by
    exact (le_div_iff₀ hden).2 (by linarith)
  have hg₂ : g_of_s_real s ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast hT
  refine ⟨(Real.rpow_le_rpow_of_exponent_le ht hg₁).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (L_one T) (by linarith))), ?_⟩
  have h := Real.rpow_le_rpow (L_pos T).le (transfer_level_le_horizon hT)
    (show 0 ≤ g_of_s_real s by linarith)
  rw [← Real.rpow_natCast (L T), show ((2:ℕ):ℝ) =
    g_of_s_real s+(2-g_of_s_real s) by simp, Real.rpow_add (L_pos T)]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (L_pos T).le _)

/-- Final quantitative assembly given a bound on the actual game including
the U4 charge and both remainder terms. The game bound is not established here. -/
theorem upper_bound_from_realized_coupon_charge {s a b c k : ℝ}
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 < k)
    (h : ∀ᶠ T : ℕ in atTop,
      V T ≤ a*(T:ℝ)^(1/2:ℝ) + b*(L T)^2 +
        c*((T:ℝ)^g_of_s_real s * (((k*(L T)^2)*(L T)^(1+s))^(1/(2+s))))) :
    UpperBound s := by
  let f : ℝ := k^(1/(2+s))
  refine ⟨1+a+b+c*f, by have : 0 < f := Real.rpow_pos_of_pos hk _; positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with T hV hT
  let K := (T:ℝ)^g_of_s_real s * (L T)^(2-g_of_s_real s)
  have hp : 0 ≤ K := by exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (L_pos T).le _)
  have ha' := mul_le_mul_of_nonneg_left (transfer_charge_absorption hs hT).1 ha
  have hb' := mul_le_mul_of_nonneg_left (transfer_charge_absorption hs hT).2 hb
  rw [u4_rounding_log_power hs hk (L_pos T)] at hV
  change a*(T:ℝ)^(1/2:ℝ) ≤ a*K at ha'
  change b*(L T)^2 ≤ b*K at hb'
  have ht : c * ((T:ℝ)^g_of_s_real s * (f * (L T)^(2-g_of_s_real s))) = c*f*K := by
    dsimp [K]
    ring
  change V T ≤ a*(T:ℝ)^(1/2:ℝ) + b*(L T)^2 +
    c*((T:ℝ)^g_of_s_real s * (f * (L T)^(2-g_of_s_real s))) at hV
  rw [ht] at hV
  rw [mul_assoc]
  change V T ≤ (1+a+b+c*f)*K
  linarith
end OneExponent

namespace OneExponent
open Real Finset

/-- Finite one-step exponential estimate for a signed increment in [-1,1].
Taking c=3h allows mean at most 2h; c=0 allows mean at most -h. -/
theorem signed_increment_exponential {Y : Type} [Fintype Y] (μ : Law Y)
    (X : Y → ℝ) {h c : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hX : ∀ y, |X y| ≤ 1) (hm : μ.ev X ≤ c-h) :
    μ.ev (fun y => exp (h*(X y-c))) ≤ 1 := by
  have hi (y : Y) : exp (h*X y) ≤ 1+h*X y+h^2 := by
    have hat : |h*X y| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hh]
      exact (mul_le_mul_of_nonneg_left (hX y) hh).trans (by simpa using hh₁)
    have hx := (le_abs_self (exp (h*X y)-1-h*X y)).trans
      (abs_exp_sub_one_sub_id_le hat)
    have hsq : (X y)^2 ≤ 1 := by
      rcases abs_le.mp (hX y) with ⟨a,b⟩
      nlinarith [mul_nonneg (show 0 ≤ 1+X y by linarith)
        (show 0 ≤ 1-X y by linarith)]
    have hprod := mul_le_mul_of_nonneg_left hsq (sq_nonneg h)
    rw [mul_pow] at hx
    nlinarith
  have he : μ.ev (fun y => exp (h*X y)) ≤ exp (h*c) := by
    apply (ev_mono μ hi).trans
    have hid : μ.ev (fun y => 1+h*X y+h^2) = 1+h*(μ.ev X)+h^2 := by
      have hsum : (∑ y, μ.prob y * (h * X y)) =
          h * ∑ y, μ.prob y * X y := by
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        ring
      unfold Law.ev
      simp only [mul_add, sum_add_distrib, mul_one, ← sum_mul, μ.total, one_mul, hsum]
    rw [hid]
    have ha := mul_le_mul_of_nonneg_left hm hh
    exact (show 1+h*μ.ev X+h^2 ≤ 1+h*c by nlinarith).trans (by simpa [add_comm] using (Real.add_one_le_exp (h*c)))
  have hid : μ.ev (fun y => exp (h*(X y-c))) =
      exp (-(h*c)) * μ.ev (fun y => exp (h*X y)) := by
    unfold Law.ev
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    change μ.prob y * exp (h*(X y-c)) = exp (-(h*c)) * (μ.prob y * exp (h*X y))
    rw [show h*(X y-c) = -(h*c)+h*X y by ring, exp_add]
    ring
  rw [hid]
  apply (mul_le_mul_of_nonneg_left he (exp_nonneg _)).trans_eq
  rw [← exp_add, neg_add_cancel, exp_zero]
end OneExponent

namespace OneExponent
open Finset
/-- Sum local exponential estimates over an actual finite history partition,
with an arbitrary nonnegative predictable factor. -/
theorem finite_history_factor_step {Y I : Type} [Fintype Y] [Fintype I] [DecidableEq I]
    (μ : Law Y) (hist : Y → I) (W : I → ℝ) (factor : Y → ℝ)
    (hW : ∀ i, 0 ≤ W i)
    (hlocal : ∀ i, ∑ y ∈ univ.filter (fun y => hist y = i), μ.prob y * factor y
                  ≤ ∑ y ∈ univ.filter (fun y => hist y = i), μ.prob y) :
    μ.ev (fun y => W (hist y) * factor y) ≤ μ.ev (fun y => W (hist y)) := by
  change (∑ y, μ.prob y * (W (hist y) * factor y)) ≤
      ∑ y, μ.prob y * W (hist y)
  rw [← sum_fiberwise univ hist (fun y => μ.prob y * (W (hist y) * factor y)),
      ← sum_fiberwise univ hist (fun y => μ.prob y * W (hist y))]
  apply sum_le_sum
  intro i _
  calc
    _ = W i * ∑ y ∈ univ.filter (fun y => hist y = i), μ.prob y * factor y := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [(mem_filter.mp hy).2]
      ring
    _ ≤ W i * ∑ y ∈ univ.filter (fun y => hist y = i), μ.prob y :=
      mul_le_mul_of_nonneg_left (hlocal i) (hW i)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [(mem_filter.mp hy).2]
      ring
end OneExponent

namespace OneExponent
open Finset Real

/-- Iterate the finite conditional-mass test on any actual predictable sequence
of history maps. No independence across rounds is assumed. -/
theorem finite_history_exponential_iteration {Y I : Type} [Fintype Y] [Fintype I]
    [DecidableEq I] (μ : Law Y) (H : ℕ → Y → I) (B : ℕ → I → ℝ)
    (step : ℕ → Y → ℝ) (hinit : ∀ y, B 0 (H 0 y) = 0)
    (hnext : ∀ t y, B (t+1) (H (t+1) y) = B t (H t y) + step t y)
    (hlocal : ∀ t i, ∑ y ∈ univ.filter (fun y => H t y = i), μ.prob y * exp (step t y)
                      ≤ ∑ y ∈ univ.filter (fun y => H t y = i), μ.prob y)
    (n : ℕ) : μ.ev (fun y => exp (B n (H n y))) ≤ 1 := by
  induction n with
  | zero =>
      simpa only [hinit, exp_zero, ev_const] using (le_refl (1:ℝ))
  | succ n ih =>
      simp only [hnext, exp_add]
      exact (finite_history_factor_step μ (H n) (fun i => exp (B n i))
        (fun y => exp (step n y)) (fun _ => exp_nonneg _) (hlocal n)).trans ih
end OneExponent

namespace OneExponent
open Finset Real

/-- Unnormalized form of the exponential test. Empty probability fibers are
handled directly instead of dividing by their mass. -/
theorem finite_subset_exponential {Y : Type} [Fintype Y] (μ : Law Y) (S : Finset Y)
    (X : Y → ℝ) {h c : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hX : ∀ y, |X y| ≤ 1)
    (hm : ∑ y ∈ S, μ.prob y * X y ≤ (c-h) * ∑ y ∈ S, μ.prob y) :
    ∑ y ∈ S, μ.prob y * exp (h*(X y-c)) ≤ ∑ y ∈ S, μ.prob y := by
  classical
  let M := ∑ y ∈ S, μ.prob y
  have hM : 0 ≤ M := sum_nonneg (fun y _ => μ.nonneg y)
  rcases hM.eq_or_lt with hz | hM
  · have hz' : M = 0 := hz.symm
    have hzero (y : Y) (hy : y ∈ S) : μ.prob y = 0 := by
      have hle : μ.prob y ≤ M := single_le_sum (fun i _ => μ.nonneg i) hy
      rw [hz'] at hle
      exact le_antisymm hle (μ.nonneg y)
    apply le_of_eq
    rw [show ∑ y ∈ S, μ.prob y = 0 from hz']
    exact sum_eq_zero (fun y hy => by rw [hzero y hy, zero_mul])
  · have hfilter : univ.filter (fun y => y ∈ S) = S := by ext y; simp
    let ν : Law Y := {
      prob := fun y => if y ∈ S then μ.prob y/M else 0
      nonneg := fun y => by
        split
        · exact div_nonneg (μ.nonneg y) hM.le
        · exact le_rfl
      total := by
        rw [← sum_filter, hfilter, ← sum_div]
        exact div_self hM.ne' }
    have hf (f : Y → ℝ) : ν.ev f = (∑ y ∈ S, μ.prob y*f y)/M := by
      unfold Law.ev
      change (∑ y, (if y ∈ S then μ.prob y/M else 0)*f y) = _
      simp only [ite_mul, zero_mul, div_mul_eq_mul_div]
      rw [← sum_filter, hfilter, sum_div]
    have hc : ν.ev X ≤ c-h := by
      rw [hf, div_le_iff₀ hM]
      exact hm
    have he := signed_increment_exponential ν X hh hh₁ hX hc
    rw [hf, div_le_iff₀ hM, one_mul] at he
    exact he
end OneExponent

namespace OneExponent
open Finset Real

/-- Conditional signed mean bounds on finite histories imply the endpoint
exponential estimate. The charge can be any predictable function of history. -/
theorem finite_signed_history_exponential {Y I : Type} [Fintype Y] [Fintype I]
    [DecidableEq I] (μ : Law Y) (H : ℕ → Y → I) (B c : ℕ → I → ℝ)
    (X : ℕ → Y → ℝ) {h : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hinit : ∀ y, B 0 (H 0 y) = 0)
    (hnext : ∀ t y, B (t+1) (H (t+1) y) = B t (H t y) + h*(X t y-c t (H t y)))
    (hX : ∀ t y, |X t y| ≤ 1)
    (hm : ∀ t i, ∑ y ∈ univ.filter (fun y => H t y = i), μ.prob y * X t y ≤
      (c t i-h) * ∑ y ∈ univ.filter (fun y => H t y = i), μ.prob y) (n : ℕ) :
    μ.ev (fun y => exp (B n (H n y))) ≤ 1 := by
  apply finite_history_exponential_iteration μ H B
    (fun t y => h*(X t y-c t (H t y))) hinit hnext _ n
  intro t i
  apply le_trans _ (finite_subset_exponential μ _ (X t) hh hh₁ (hX t) (hm t i))
  apply le_of_eq
  apply sum_congr rfl
  intro y hy
  dsimp only
  rw [(mem_filter.mp hy).2]

/-- Finite Markov tail for the accumulated logarithmic potential. -/
theorem exponential_markov_finite {Y : Type} [Fintype Y] (μ : Law Y)
    (B : Y → ℝ) (r : ℝ) (hex : μ.ev (fun y => exp (B y)) ≤ 1) :
    (μ.ev (fun y => if r ≤ B y then (1:ℝ) else 0)) ≤ exp (-r) := by
  have hin : μ.ev (fun y => if r ≤ B y then exp r else 0) ≤ 1 := by
    apply (ev_mono μ (g := fun y => exp (B y)) ?_).trans hex
    intro y
    split
    · exact exp_le_exp.mpr (by assumption)
    · exact exp_nonneg _
  have hident : μ.ev (fun y => if r ≤ B y then exp r else 0) =
      exp r * μ.ev (fun y => if r ≤ B y then 1 else 0) := by
    unfold Law.ev
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hy : r ≤ B y <;> simp [hy, mul_comm]
  rw [hident] at hin
  apply (mul_le_mul_left (exp_pos r)).mp
  rw [← exp_add, add_neg_cancel, exp_zero]
  exact hin
end OneExponent

namespace OneExponent

/-- A chronological transducer. Returning `none` stops before the offending
input. An accepted transition can emit a label or silently update state. -/
def Word.processChronological {n m : ℕ} {S : Type}
    (advance : S → Fin n → Option (S × Option (Fin m))) (st : S) :
    Word n → Word m
  | .stop => .stop
  | .mix p u v => .mix p (u.processChronological advance st) (v.processChronological advance st)
  | .emit i w => match advance st i with
    | none => .stop
    | some (state, none) => w.processChronological advance state
    | some (state, some j) => .emit j (w.processChronological advance state)

/-- Soundness of the transducer for a maintained directional invariant. Stopping
before overflow preserves any earlier protected output. -/
theorem Word.surv_le_chronological {n m : ℕ} {S : Type}
    (advance : S → Fin n → Option (S × Option (Fin m)))
    (P : Fin n → Prop) (Q : Fin m → Prop) (Inv : S → Prop)
    (healthy : ∀ st i st' o, Inv st → P i → advance st i = some (st',o) →
      Inv st' ∧ ∀ j, o = some j → Q j)
    (w : Word n) (st : S) (hinv : Inv st) :
    surv P w ≤ surv Q (w.processChronological advance st) := by
  classical
  induction w generalizing st with
  | stop => rfl
  | mix p u v hu hv =>
    simp only [Word.processChronological, surv]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu st hinv) (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (hv st hinv) p.property.1)
  | emit i w hw =>
    by_cases hi : P i
    · cases h : advance st i with
      | none =>
        simp only [Word.processChronological, h, surv, hi, if_true]
        exact (surv_bounds P w).2
      | some pair =>
        obtain ⟨st', o⟩ := pair
        have hg := healthy st i st' o hinv hi h
        cases o with
        | none => simpa only [Word.processChronological, h, surv, hi, if_true] using hw st' hg.1
        | some j =>
          simpa only [Word.processChronological, h, surv, hi, if_true, hg.2 j rfl] using hw st' hg.1
    · rw [surv, if_neg hi]
      exact (surv_bounds Q _).1

/-- Maximum number of outputs on any path, including zero-mass paths. -/
def Word.pathLength {n : ℕ} : Word n → ℕ
  | .stop => 0
  | .emit _ w => 1 + w.pathLength
  | .mix _ u v => max u.pathLength v.pathLength

theorem Word.chronological_pathLength_le {n m : ℕ} {S : Type}
    (advance : S → Fin n → Option (S × Option (Fin m)))
    (w : Word n) (st : S) :
    (w.processChronological advance st).pathLength ≤ w.pathLength := by
  induction w generalizing st with
  | stop => rfl
  | mix p u v hu hv =>
    rw [Word.processChronological, Word.pathLength, Word.pathLength]
    exact max_le_max (hu _) (hv _)
  | emit i w hw =>
    rw [Word.processChronological, Word.pathLength]
    cases a : advance st i with
    | none => simp [a, Word.pathLength]
    | some pair =>
      obtain ⟨state, o⟩ := pair
      cases o with
      | none => simpa only [a] using (hw state).trans (by omega : w.pathLength ≤ 1+w.pathLength)
      | some j => simpa only [a, Word.pathLength] using Nat.add_le_add_left (hw state) 1

end OneExponent

namespace OneExponent

/-- Backward mass of a nonnegative tilt that consults only the first item or
termination. The recursion leaves the post-first-output suffix untouched. -/
def Word.firstMass {n : ℕ} (w0 : ℝ) (w : Fin n → ℝ) : Word n → ℝ
  | .stop => w0
  | .emit i _ => w i
  | .mix p u v => (1-p.val)*u.firstMass w0 w + p.val*v.firstMass w0 w

theorem Word.firstMass_nonneg {n : ℕ} {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (q : Word n) :
    0 ≤ q.firstMass w0 w := by
  induction q with
  | stop => exact h0
  | emit i _ _ => exact hw i
  | mix p u v a b =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.property.2) a)
      (mul_nonneg p.property.1 b)

def Word.firstWeightedSurv {n : ℕ} (w0 : ℝ) (w : Fin n → ℝ)
    (P : Fin n → Prop) : Word n → ℝ
  | .stop => w0
  | .emit i q => w i * surv P (.emit i q)
  | .mix p u v => (1-p.val)*u.firstWeightedSurv w0 w P +
      p.val*v.firstWeightedSurv w0 w P

theorem Word.firstWeightedSurv_bounds {n : ℕ} {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (P : Fin n → Prop) (q : Word n) :
    0 ≤ q.firstWeightedSurv w0 w P ∧ q.firstWeightedSurv w0 w P ≤ q.firstMass w0 w := by
  induction q with
  | stop => exact ⟨h0, le_rfl⟩
  | emit i w' _ =>
    exact ⟨mul_nonneg (hw i) (surv_bounds P (.emit i w')).1,
      mul_le_of_le_one_right (hw i) (surv_bounds P (.emit i w')).2⟩
  | mix p u v a b =>
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr p.property.2) a.1)
        (mul_nonneg p.property.1 b.1),
      add_le_add (mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr p.property.2))
        (mul_le_mul_of_nonneg_left b.2 p.property.1)⟩

/-- Reweight the first disclosed prefix. A zero-mass branch is irrelevant and
uses a fixed legal fallback. Importantly the emitted suffix is not reweighted. -/
def Word.tiltFirst {n : ℕ} (w0 : ℝ) (w : Fin n → ℝ)
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) : Word n → Word n
  | .stop => .stop
  | .emit i q => .emit i q
  | .mix p u v =>
    let A := (1-p.val)*u.firstMass w0 w
    let B := p.val*v.firstMass w0 w
    if h : 0 < A+B then
      let hA := mul_nonneg (sub_nonneg.mpr p.property.2) (u.firstMass_nonneg h0 hw)
      let hB := mul_nonneg p.property.1 (v.firstMass_nonneg h0 hw)
      .mix ⟨B/(A+B), div_nonneg hB h.le, (div_le_one h).mpr (by dsimp [A, B]; linarith)⟩
        (u.tiltFirst w0 w h0 hw) (v.tiltFirst w0 w h0 hw)
    else .stop

theorem Word.tiltFirst_survival {n : ℕ} {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (P : Fin n → Prop) (q : Word n) :
    q.firstMass w0 w * surv P (q.tiltFirst w0 w h0 hw) =
      q.firstWeightedSurv w0 w P := by
  induction q with
  | stop => simp [Word.firstMass, Word.firstWeightedSurv, Word.tiltFirst, surv]
  | emit i q _ => rfl
  | mix p u v hu hv =>
    simp only [Word.tiltFirst, Word.firstMass, Word.firstWeightedSurv]
    split
    · rename_i hp
      simp only [surv]
      let A := (1-p.val)*u.firstMass w0 w
      let B := p.val*v.firstMass w0 w
      have hp' : 0 < A+B := hp
      have ha : (A+B) * (1-B/(A+B)) = A := by field_simp [hp'.ne']
      have hb : (A+B) * (B/(A+B)) = B := by field_simp [hp'.ne']
      change (A+B) * ((1-B/(A+B))*surv P (u.tiltFirst w0 w h0 hw)+
        (B/(A+B))*surv P (v.tiltFirst w0 w h0 hw)) = _
      rw [mul_add, ← mul_assoc, ← mul_assoc, ha, hb, ← hu, ← hv]
      unfold A B
      ring
    · rename_i hp
      have hb := (Word.mix p u v).firstWeightedSurv_bounds h0 hw P
      have hm := (Word.mix p u v).firstMass_nonneg h0 hw
      simp only [Word.firstMass, Word.firstWeightedSurv] at hb hm
      have he : (1-p.val)*u.firstMass w0 w+p.val*v.firstMass w0 w = 0 :=
        le_antisymm (le_of_not_gt hp) hm
      rw [he, zero_mul]
      linarith [hb.1,hb.2]

end OneExponent

namespace OneExponent

theorem Word.firstWeightedSurv_lower {n : ℕ} {w0 c : ℝ} {w : Fin n → ℝ}
    (h0 : c ≤ w0) (P : Fin n → Prop)
    (hw : ∀ i, P i → c ≤ w i) (q : Word n) :
    c * surv P q ≤ q.firstWeightedSurv w0 w P := by
  classical
  induction q with
  | stop => simpa [surv, Word.firstWeightedSurv] using h0
  | emit i t ih =>
    simp only [Word.firstWeightedSurv]
    by_cases h : P i
    · exact mul_le_mul_of_nonneg_right (hw i h) (surv_bounds _ _).1
    · simp [surv, h]
  | mix p u v hu hv =>
    simp only [surv, Word.firstWeightedSurv]
    rw [mul_add, mul_left_comm c, mul_left_comm c]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left hv p.property.1)

theorem Word.firstMass_direction_affine {n : ℕ} (d : Fin n → Bool) (a b : ℝ) (q : Word n) :
    q.firstMass ((a+b)/2) (fun i => if d i then a else b) =
      a*(q.firstMass (1/2) (fun i => if d i then 1 else 0)) +
      b*(1-q.firstMass (1/2) (fun i => if d i then 1 else 0)) := by
  induction q with
  | stop => simp [Word.firstMass]; ring
  | emit i q ih => cases e : d i <;> simp [Word.firstMass, e]
  | mix p u v hu hv =>
    simp only [Word.firstMass]
    rw [hu,hv]
    ring

/-- Concrete U1 local marking on a word: next direction is read through
initial mixes, reweighted, and kept hidden from the current output. Termination
is split equally before the mark, so it costs at most a factor two in survival. -/
theorem Word.balanced_tilt_keeps_two_sides {n : ℕ} (d : Fin n → Bool) (q : Word n)
    (P Q : Fin n → Prop) (hP : ∀ i, P i → d i = true)
    (hQ : ∀ i, Q i → d i = false)
    (u : ℝ) (hu : 0 < u) (hv : 0 < 1-u)
    (hd : q.firstMass (1/2) (fun i => if d i then 1 else 0) = u) :
    ∃ q' : Word n,
      surv P q / (4*u) ≤ surv P q' ∧
      surv Q q / (4*(1-u)) ≤ surv Q q' := by
  let b := min u (1-u)
  let a := b/u
  let c := b/(1-u)
  have hb : 0 < b := lt_min hu hv
  have ha : 0 ≤ a := div_nonneg hb.le hu.le
  have hc : 0 ≤ c := div_nonneg hb.le hv.le
  let w : Fin n → ℝ := fun i => if d i then a else c
  have hW (i : Fin n) : 0 ≤ w i := by unfold w; split <;> assumption
  have h0 : 0 ≤ (a+c)/2 := by positivity
  let q' := q.tiltFirst ((a+c)/2) w h0 hW
  have hmass : q.firstMass ((a+c)/2) w = 2*b := by
    unfold w
    rw [Word.firstMass_direction_affine, hd]
    dsimp [a,c]
    rw [div_mul_cancel₀ _ hu.ne', div_mul_cancel₀ _ hv.ne']
    ring
  have h₁ := q.tiltFirst_survival h0 hW P
  have h₂ := q.tiltFirst_survival h0 hW Q
  rw [hmass] at h₁ h₂
  change (2*b)*surv P q' = _ at h₁
  change (2*b)*surv Q q' = _ at h₂
  have hPmass := q.firstWeightedSurv_lower (c := a/2) (w := w)
    (show a/2 ≤ (a+c)/2 by linarith) P
    (fun i hi => by unfold w; rw [if_pos (hP i hi)]; linarith)
  have hQmass := q.firstWeightedSurv_lower (c := c/2) (w := w)
    (show c/2 ≤ (a+c)/2 by linarith) Q
    (fun i hi => by unfold w; rw [hQ i hi]; simp; linarith)
  rw [← h₁] at hPmass
  rw [← h₂] at hQmass
  refine ⟨q', ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < 4*u)]
    apply le_of_mul_le_mul_left _ (show 0 < b/(2*u) by positivity)
    convert hPmass using 1 <;> dsimp [a] <;> field_simp [hu.ne'] <;> first | (left <;> ring) | ring
  · rw [div_le_iff₀ (by positivity : 0 < 4*(1-u))]
    apply le_of_mul_le_mul_left _ (show 0 < b/(2*(1-u)) by positivity)
    convert hQmass using 1 <;> dsimp [c] <;> field_simp [hv.ne'] <;> first | (left <;> ring) | ring

end OneExponent

namespace OneExponent

/-- Exact signed run counter: restart on a sign change. -/
def markedRunStep (x : ℤ) (d : Bool) : ℤ :=
  if d then max x 0 + 1 else min x 0 - 1

theorem markedRunStep_up (x : ℤ) : x < markedRunStep x true := by
  simp only [markedRunStep, Bool.true_eq, if_true]
  have h := le_max_left x (0:ℤ)
  omega

theorem markedRunStep_down (x : ℤ) : markedRunStep x false < x := by
  simp only [markedRunStep, Bool.false_eq_true, if_false]
  have h := min_le_left x (0:ℤ)
  omega

/-- Integer version of the lifted ordered alphabet. -/
def markedRunCode {n : ℕ} (K : ℕ) (r : Fin n) (c : ℤ) : ℤ :=
  (r.val:ℤ)*(2*(K:ℤ)+1)+c+(K:ℤ)

theorem markedRunCode_bounds {n : ℕ} (K : ℕ) (r : Fin n) (c : ℤ)
    (hc : |c| ≤ (K:ℤ)) : 0 ≤ markedRunCode K r c ∧
    markedRunCode K r c < (n:ℤ)*(2*(K:ℤ)+1) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  have hr : (0:ℤ) ≤ r.val := by positivity
  have hn : (r.val:ℤ)+1 ≤ n := by exact_mod_cast r.isLt
  have hk : (0:ℤ) ≤ K := by positivity
  unfold markedRunCode
  constructor <;> nlinarith only [hl,hu,mul_nonneg hr (show 0 ≤ 2*(K:ℤ)+1 by omega),
    mul_le_mul_of_nonneg_right hn (show 0 ≤ 2*(K:ℤ)+1 by omega)]

def markedRunFin {n : ℕ} (K : ℕ) (r : Fin n) (c : ℤ) (hc : |c| ≤ (K:ℤ)) :
    Fin (n*(2*K+1)) :=
  ⟨(markedRunCode K r c).toNat, by
    have h := markedRunCode_bounds K r c hc
    have he : ((markedRunCode K r c).toNat:ℤ) = markedRunCode K r c := Int.toNat_of_nonneg h.1
    exact_mod_cast (by simpa [he] using h.2 :
      ((markedRunCode K r c).toNat:ℤ) < ((n*(2*K+1):ℕ):ℤ))⟩

theorem markedRunCode_order {n : ℕ} (K : ℕ) (i j : Fin n) (a b : ℤ)
    (ha : |a| ≤ (K:ℤ)) (hb : |b| ≤ (K:ℤ))
    (h : i < j ∨ i = j ∧ a < b) :
    markedRunCode K i a < markedRunCode K j b := by
  rcases h with hij | ⟨rfl,hlt⟩
  · have hi : (i.val:ℤ)+1 ≤ j.val := by exact_mod_cast hij
    have hk : (0:ℤ) ≤ K := by positivity
    have hsep := mul_le_mul_of_nonneg_right hi (show 0 ≤ 2*(K:ℤ)+1 by omega)
    have ua := (abs_le.mp ha).2
    have lb := (abs_le.mp hb).1
    unfold markedRunCode
    nlinarith only [hsep,ua,lb]
  · unfold markedRunCode
    linarith

theorem markedRunFin_order {n : ℕ} (K : ℕ) (i j : Fin n) (a b : ℤ)
    (ha : |a| ≤ (K:ℤ)) (hb : |b| ≤ (K:ℤ))
    (h : i < j ∨ i = j ∧ a < b) :
    markedRunFin K i a ha < markedRunFin K j b hb := by
  have hi := (markedRunCode_bounds K i a ha).1
  have hj := (markedRunCode_bounds K j b hb).1
  change (markedRunCode K i a).toNat < (markedRunCode K j b).toNat
  have h' : ((markedRunCode K i a).toNat:ℤ) < ((markedRunCode K j b).toNat:ℤ) := by
    rw [Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hj]
    exact markedRunCode_order K i j a b ha hb h
  exact_mod_cast h'
end OneExponent

namespace OneExponent

structure MarkObservation (n : ℕ) where
  rank : Fin n
  marked : Bool
  direction : Bool

/-- Process fully disclosed retrospective marks; emit the pre-update coordinate.
The probabilistic transformation must schedule disclosure after the anchored
output, so this stage operates only on the continuation behind that anchor. -/
def markedRunAdvance {n : ℕ} (K : ℕ) (st : Fin n → ℤ) (o : MarkObservation n) :
    Option ((Fin n → ℤ) × Option (Fin (n*(2*K+1)))) :=
  if o.marked then
    if hc : |st o.rank| ≤ (K:ℤ) then
      some (fun r => if r = o.rank then markedRunStep (st r) o.direction else st r,
        some (markedRunFin K o.rank (st o.rank) hc))
    else none
  else some (st, none)

theorem marked_run_up_suffix {m n : ℕ} (decode : Fin m → MarkObservation n)
    (K : ℕ) (i : Fin n) (a : ℤ) (ha : |a| ≤ (K:ℤ)) (w : Word m)
    (st : Fin n → ℤ) (hinv : a < st i) :
    surv (fun j => i ≤ (decode j).rank ∧
      ((decode j).rank = i → (decode j).marked = true → (decode j).direction = true)) w ≤
    surv (fun j => markedRunFin K i a ha < j)
      (w.processChronological (fun s j => markedRunAdvance K s (decode j)) st) := by
  apply Word.surv_le_chronological _ _ _ (fun s => a < s i) _ _ _ hinv
  intro s j s' o hs hp h
  let z := decode j
  change i ≤ z.rank ∧ (z.rank = i → z.marked = true → z.direction = true) at hp
  by_cases hmarked : z.marked = true
  · by_cases hcap : |s z.rank| ≤ (K:ℤ)
    · change markedRunAdvance K s z = some (s',o) at h
      simp only [markedRunAdvance, if_pos hmarked, dif_pos hcap, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rcases (le_iff_eq_or_lt.mp hp.1) with he | hlt
      · have hd := hp.2 he.symm hmarked
        refine ⟨?_, ?_⟩
        · change a < (if i = z.rank then markedRunStep (s i) z.direction else s i)
          rw [if_pos he, hd]
          exact hs.trans (markedRunStep_up _)
        · intro j hj
          have hje := Option.some.inj hj
          subst j
          exact markedRunFin_order K i z.rank a (s z.rank) ha hcap
            (Or.inr ⟨he, by simpa [← he] using hs⟩)
      · refine ⟨?_, ?_⟩
        · change a < (if i = z.rank then markedRunStep (s i) z.direction else s i)
          rw [if_neg hlt.ne]
          exact hs
        · intro j hj
          have hje := Option.some.inj hj
          subst j
          exact markedRunFin_order K i z.rank a (s z.rank) ha hcap (Or.inl hlt)
    · change markedRunAdvance K s z = some (s',o) at h
      simp [markedRunAdvance, hmarked, hcap] at h
  · change markedRunAdvance K s z = some (s',o) at h
    simp only [markedRunAdvance, if_neg hmarked, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hs, by simp⟩

theorem marked_run_down_suffix {m n : ℕ} (decode : Fin m → MarkObservation n)
    (K : ℕ) (i : Fin n) (a : ℤ) (ha : |a| ≤ (K:ℤ)) (w : Word m)
    (st : Fin n → ℤ) (hinv : st i < a) :
    surv (fun j => (decode j).rank ≤ i ∧
      ((decode j).rank = i → (decode j).marked = true → (decode j).direction = false)) w ≤
    surv (fun j => j < markedRunFin K i a ha)
      (w.processChronological (fun s j => markedRunAdvance K s (decode j)) st) := by
  apply Word.surv_le_chronological _ _ _ (fun s => s i < a) _ _ _ hinv
  intro s j s' o hs hp h
  let z := decode j
  change z.rank ≤ i ∧ (z.rank = i → z.marked = true → z.direction = false) at hp
  by_cases hmarked : z.marked = true
  · by_cases hcap : |s z.rank| ≤ (K:ℤ)
    · change markedRunAdvance K s z = some (s',o) at h
      simp only [markedRunAdvance, if_pos hmarked, dif_pos hcap, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rcases (le_iff_eq_or_lt.mp hp.1) with he | hlt
      · have hd := hp.2 he hmarked
        refine ⟨?_, ?_⟩
        · change (if i = z.rank then markedRunStep (s i) z.direction else s i) < a
          rw [if_pos he.symm, hd]
          exact (markedRunStep_down _).trans hs
        · intro j hj
          have hje := Option.some.inj hj
          subst j
          exact markedRunFin_order K z.rank i (s z.rank) a hcap ha
            (Or.inr ⟨he, by simpa [he] using hs⟩)
      · refine ⟨?_, ?_⟩
        · change (if i = z.rank then markedRunStep (s i) z.direction else s i) < a
          rw [if_neg hlt.ne.symm]
          exact hs
        · intro j hj
          have hje := Option.some.inj hj
          subst j
          exact markedRunFin_order K z.rank i (s z.rank) a hcap ha (Or.inl hlt)
    · change markedRunAdvance K s z = some (s',o) at h
      simp [markedRunAdvance, hmarked, hcap] at h
  · change markedRunAdvance K s z = some (s',o) at h
    simp only [markedRunAdvance, if_neg hmarked, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hs, by simp⟩

end OneExponent

namespace OneExponent

/-- Each node either presents a fresh fair departure at an already identified
marked rank, discloses ordinary history, or terminates. Future marked ranks
may depend on arbitrary earlier departures. -/
inductive FairMarkTree (ι : Type) where
  | stop
  | reveal (p : Price) (left right : FairMarkTree ι)
  | mark (rank : ι) (left right : FairMarkTree ι)

/-- Probability the next k marks at rank i all have the prescribed direction.
Ending early is failure when k is positive. -/
def FairMarkTree.runChance {ι : Type} [DecidableEq ι]
    (i : ι) (right : Bool) : FairMarkTree ι → ℕ → ℝ
  | _, 0 => 1
  | .stop, _+1 => 0
  | .reveal p u v, k+1 =>
    (1-p.val)*u.runChance i right (k+1)+p.val*v.runChance i right (k+1)
  | .mark j u v, k+1 =>
    if j=i then (if right then v.runChance i right k else u.runChance i right k)/2
    else (u.runChance i right (k+1)+v.runChance i right (k+1))/2

theorem FairMarkTree.runChance_le {ι : Type} [DecidableEq ι]
    (i : ι) (d : Bool) (w : FairMarkTree ι) (k : ℕ) :
    w.runChance i d k ≤ (1/2:ℝ)^k := by
  induction w generalizing k with
  | stop => cases k <;> simp [FairMarkTree.runChance]
  | reveal p u v hu hv =>
    cases k with
    | zero => simp [FairMarkTree.runChance]
    | succ k =>
      change (1-p.val)*u.runChance i d (k+1)+p.val*v.runChance i d (k+1) ≤ _
      have h := add_le_add (mul_le_mul_of_nonneg_left (hu (k+1)) (sub_nonneg.mpr p.property.2))
        (mul_le_mul_of_nonneg_left (hv (k+1)) p.property.1)
      linarith
  | mark j u v hu hv =>
    cases k with
    | zero => simp [FairMarkTree.runChance]
    | succ k =>
      rw [FairMarkTree.runChance]
      split
      · rw [pow_succ]
        cases d <;> simp only [Bool.false_eq_true, if_false, Bool.true_eq, if_true] <;>
          linarith [hu k, hv k]
      · linarith [hu (k+1), hv (k+1)]

def FairMarkTree.markDepth {ι : Type} : FairMarkTree ι → ℕ
  | .stop => 0
  | .reveal _ u v => max u.markDepth v.markDepth
  | .mark _ u v => 1+max u.markDepth v.markDepth

/-- Expected sum of all possible starting-run indicators. Overlapping runs
may be counted multiple times, so this is a union-budget rather than an
independence assertion between candidate starts. -/
def FairMarkTree.runCharge {ι : Type} [DecidableEq ι] (d : Bool) (k : ℕ) :
    FairMarkTree ι → ℝ
  | .stop => 0
  | .reveal p u v => (1-p.val)*u.runCharge d k + p.val*v.runCharge d k
  | .mark j u v => (FairMarkTree.mark j u v).runChance j d k +
      (u.runCharge d k + v.runCharge d k)/2

theorem FairMarkTree.runCharge_le {ι : Type} [DecidableEq ι]
    (d : Bool) (k : ℕ) (w : FairMarkTree ι) :
    w.runCharge d k ≤ (w.markDepth:ℝ)*(1/2:ℝ)^k := by
  induction w with
  | stop => simp [FairMarkTree.runCharge, FairMarkTree.markDepth]
  | reveal p u v hu hv =>
    let c := (1/2:ℝ)^k
    have hc : 0 ≤ c := by positivity
    let m := ((max u.markDepth v.markDepth:ℕ):ℝ)
    have h₁ : (u.markDepth:ℝ) ≤ m := by dsimp [m]; exact_mod_cast (le_max_left u.markDepth v.markDepth)
    have h₂ : (v.markDepth:ℝ) ≤ m := by dsimp [m]; exact_mod_cast (le_max_right u.markDepth v.markDepth)
    have hh := add_le_add (mul_le_mul_of_nonneg_left
        (hu.trans (mul_le_mul_of_nonneg_right h₁ hc)) (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right h₂ hc)) p.property.1)
    change (1-p.val)*u.runCharge d k+p.val*v.runCharge d k ≤ m*c
    linarith
  | mark j u v hu hv =>
    let c := (1/2:ℝ)^k
    have hc : 0 ≤ c := by positivity
    let m := ((max u.markDepth v.markDepth:ℕ):ℝ)
    have h₁ : (u.markDepth:ℝ) ≤ m := by dsimp [m]; exact_mod_cast (le_max_left u.markDepth v.markDepth)
    have h₂ : (v.markDepth:ℝ) ≤ m := by dsimp [m]; exact_mod_cast (le_max_right u.markDepth v.markDepth)
    have h₃ := hu.trans (mul_le_mul_of_nonneg_right h₁ hc)
    have h₄ := hv.trans (mul_le_mul_of_nonneg_right h₂ hc)
    have hh := (FairMarkTree.mark j u v).runChance_le j d k
    change (FairMarkTree.mark j u v).runChance j d k+(u.runCharge d k+v.runCharge d k)/2 ≤ _
    rw [FairMarkTree.markDepth, Nat.cast_add, Nat.cast_one]
    change _ ≤ (1+m)*c
    linarith

end OneExponent

namespace OneExponent

theorem Word.firstMass_one {n : ℕ} (w : Word n) :
    w.firstMass 1 (fun _ => 1) = 1 := by
  induction w with
  | stop => rfl
  | emit j t ih => rfl
  | mix p u v hu hv => simp [Word.firstMass, hu, hv]

theorem Word.firstMass_bounds {n : ℕ} {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (h01 : w0 ≤ 1) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (q : Word n) : 0 ≤ q.firstMass w0 w ∧ q.firstMass w0 w ≤ 1 := by
  refine ⟨q.firstMass_nonneg h0 hw, ?_⟩
  induction q with
  | stop => exact h01
  | emit i v hv => exact hw1 i
  | mix p u v hu hv =>
    simp only [Word.firstMass]
    have hh := add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left hv p.property.1)
    linarith

/-- Height in original reveal nodes and emits, not the number of leaves. -/
def Word.nodeDepth {n : ℕ} : Word n → ℕ
  | .stop => 0
  | .emit _ q => 1+q.nodeDepth
  | .mix _ u v => 1+max u.nodeDepth v.nodeDepth

theorem Word.tiltFirst_depth_le {n : ℕ} {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (q : Word n) :
    (q.tiltFirst w0 w h0 hw).nodeDepth ≤ q.nodeDepth := by
  induction q with
  | stop => rfl
  | emit i w hw => rfl
  | mix p u v hu hv =>
    simp only [Word.tiltFirst]
    split
    · simp only [Word.nodeDepth]
      exact Nat.add_le_add_left (max_le_max hu hv) 1
    · simp [Word.nodeDepth]

/-- Enriched sampler: unmarked raw outputs are still observed, a mark's rank
is disclosed before its fresh fair departure, and generic reveals keep their
original mixture semantics. -/
inductive CensoredWord (n : ℕ) where
  | stop
  | skip (i : Fin n) (tail : CensoredWord n)
  | mark (i : Fin n) (down up : CensoredWord n)
  | reveal (p : Price) (left right : CensoredWord n)

/-- Exactly the one-item lookahead construction; fuel decreases at every
original reveal or raw arrival. The tilted tails never increase nodeDepth. -/
def Word.censorSampler {n : ℕ} : ℕ → Word n → CensoredWord n
  | 0, _ => .stop
  | _+1, .stop => .stop
  | k+1, .mix p u v => .reveal p (u.censorSampler k) (v.censorSampler k)
  | k+1, .emit i q =>
    let d : Fin n → Bool := fun j => decide (i < j)
    let r := q.firstMass (1/2) (fun j => if d j then 1 else 0)
    if h : 0 < r ∧ 0 < 1-r then
      let b := min r (1-r)
      let t := b/r
      let f := b/(1-r)
      have hb : 0 ≤ b := le_min h.1.le h.2.le
      have ht : t ≤ 1 := (div_le_one h.1).mpr (min_le_left _ _)
      have hf : f ≤ 1 := (div_le_one h.2).mpr (min_le_right _ _)
      have h2b : 2*b ≤ 1 := by
        have h1 := min_le_left r (1-r)
        have h2 := min_le_right r (1-r)
        dsimp [b]
        linarith
      let u := q.tiltFirst (1/2) (fun j => if d j then 1 else 0) (by norm_num)
        (fun j => by dsimp only; split <;> norm_num)
      let v := q.tiltFirst (1/2) (fun j => if d j then 0 else 1) (by norm_num)
        (fun j => by dsimp only; split <;> norm_num)
      let miss := q.tiltFirst (1-(t+f)/2)
        (fun j => if d j then 1-t else 1-f) (by linarith)
        (fun j => by dsimp only; split; exact sub_nonneg.mpr ht; exact sub_nonneg.mpr hf)
      .reveal ⟨2*b, by positivity, h2b⟩ (.skip i (miss.censorSampler k))
        (.mark i (v.censorSampler k) (u.censorSampler k))
    else .skip i (q.censorSampler k)

def Word.fullCensorSampler {n : ℕ} (w : Word n) : CensoredWord n :=
  w.censorSampler w.nodeDepth

def CensoredWord.fairTree {n : ℕ} : CensoredWord n → FairMarkTree (Fin n)
  | .stop => .stop
  | .skip _ q => q.fairTree
  | .mark i u v => .mark i u.fairTree v.fairTree
  | .reveal p u v => .reveal p u.fairTree v.fairTree

/-- Lift before learning the fair direction; update only within the
corresponding successor. Overflow stops, rather than dropping a bad mark. -/
def CensoredWord.lift {n : ℕ} (K : ℕ) (st : Fin n → ℤ) :
    CensoredWord n → Word (n*(2*K+1))
  | .stop => .stop
  | .skip _ q => q.lift K st
  | .reveal p u v => .mix p (u.lift K st) (v.lift K st)
  | .mark i u v =>
    if hc : |st i| ≤ (K:ℤ) then
      .emit (markedRunFin K i (st i) hc)
        (.mix halfPrice
          (u.lift K (fun j => if j=i then markedRunStep (st j) false else st j))
          (v.lift K (fun j => if j=i then markedRunStep (st j) true else st j)))
    else .stop

end OneExponent

namespace OneExponent

theorem Word.tiltFirst_pathLength_le {n : ℕ} {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (q : Word n) :
    (q.tiltFirst w0 w h0 hw).pathLength ≤ q.pathLength := by
  induction q with
  | stop => rfl
  | emit i w hw => rfl
  | mix p u v hu hv =>
    simp only [Word.tiltFirst]
    split
    · simp only [Word.pathLength]
      exact max_le_max hu hv
    · simp [Word.pathLength]

theorem Word.censorSampler_markDepth_le {n : ℕ} (k : ℕ) (q : Word n) :
    (q.censorSampler k).fairTree.markDepth ≤ q.pathLength := by
  induction k generalizing q with
  | zero => simp [Word.censorSampler, CensoredWord.fairTree, FairMarkTree.markDepth]
  | succ k ih =>
    cases q with
    | stop => rfl
    | mix p u v =>
      simpa [Word.censorSampler, CensoredWord.fairTree, FairMarkTree.markDepth, Word.pathLength]
        using max_le_max (ih u) (ih v)
    | emit i q =>
      simp only [Word.censorSampler]
      split
      · simp only [CensoredWord.fairTree, FairMarkTree.markDepth, Word.pathLength]
        apply max_le
        · exact (ih _).trans ((Word.tiltFirst_pathLength_le _ _ _).trans (by omega))
        · apply Nat.add_le_add_left
          exact max_le ((ih _).trans (Word.tiltFirst_pathLength_le _ _ _))
            ((ih _).trans (Word.tiltFirst_pathLength_le _ _ _))
      · exact (ih q).trans (by change q.pathLength ≤ 1+q.pathLength; omega)

/-- For the concrete marked sampler, an upper bound on the union charge
multiplied by the maximum input score gives the U1 one-unit overflow budget.
This theorem bounds the run charge, not yet the event that screening suppresses
an input contribution. -/
theorem Word.censorSampler_runCharge_budget {n : ℕ} (q : Word n)
    (k m : ℕ) (hm : q.pathLength ≤ m) :
    (m:ℝ)*((q.censorSampler k).fairTree.runCharge true (overflowDepth m) +
      (q.censorSampler k).fairTree.runCharge false (overflowDepth m)) ≤ 1 := by
  let W := (q.censorSampler k).fairTree
  have hm' : (W.markDepth:ℝ) ≤ (m:ℝ) := by
    exact_mod_cast (q.censorSampler_markDepth_le k).trans hm
  have hnon : 0 ≤ (1/2:ℝ)^overflowDepth m := by positivity
  have hb := mul_le_mul_of_nonneg_right hm' hnon
  have ht := (W.runCharge_le true (overflowDepth m)).trans hb
  have hf := (W.runCharge_le false (overflowDepth m)).trans hb
  have ho := overflow_budget m
  rw [div_eq_mul_inv, one_mul, inv_pow] at ht hf
  have hh := mul_le_mul_of_nonneg_left (add_le_add ht hf) (Nat.cast_nonneg m)
  change (m:ℝ)*(W.runCharge true (overflowDepth m)+W.runCharge false (overflowDepth m)) ≤ 1
  apply hh.trans
  convert ho using 1; ring

end OneExponent

namespace OneExponent

/-- Expectation over the emitted word, erasing history signals in the output.
Signals remain nodes of the tree used to compute this expectation. -/
def Word.emittedExpectation {n : ℕ} : Word n → (List (Fin n) → ℝ) → ℝ
  | .stop, f => f []
  | .emit i q, f => q.emittedExpectation (fun s => f (i::s))
  | .mix p u v, f => (1-p.val)*u.emittedExpectation f+p.val*v.emittedExpectation f

def Word.firstWeightedExpectation {n : ℕ} (w0 : ℝ) (w : Fin n → ℝ)
    (f : List (Fin n) → ℝ) : Word n → ℝ
  | .stop => w0*f []
  | .emit i q => w i * (Word.emit i q).emittedExpectation f
  | .mix p u v => (1-p.val)*u.firstWeightedExpectation w0 w f +
      p.val*v.firstWeightedExpectation w0 w f

theorem Word.firstWeightedExpectation_zero {n : ℕ} {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (f : List (Fin n) → ℝ) (q : Word n)
    (hz : q.firstMass w0 w = 0) :
    q.firstWeightedExpectation w0 w f = 0 := by
  induction q with
  | stop => simp [Word.firstMass] at hz; simp [Word.firstWeightedExpectation, hz]
  | emit i q h =>
    have hi : w i = 0 := hz
    simp [Word.firstWeightedExpectation, hi]
  | mix p u v hu hv =>
    change (1-p.val)*u.firstMass w0 w + p.val*v.firstMass w0 w = 0 at hz
    have hA := mul_nonneg (sub_nonneg.mpr p.property.2) (u.firstMass_nonneg h0 hw)
    have hB := mul_nonneg p.property.1 (v.firstMass_nonneg h0 hw)
    have heA : (1-p.val)*u.firstMass w0 w = 0 := by linarith
    have heB : p.val*v.firstMass w0 w = 0 := by linarith
    have eA : (1-p.val)*u.firstWeightedExpectation w0 w f = 0 :=
      (mul_eq_zero.mpr ((mul_eq_zero.mp heA).imp id hu))
    have eB : p.val*v.firstWeightedExpectation w0 w f = 0 :=
      (mul_eq_zero.mpr ((mul_eq_zero.mp heB).imp id hv))
    rw [Word.firstWeightedExpectation, eA, eB, add_zero]

theorem Word.tiltFirst_emittedExpectation {n : ℕ} {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (f : List (Fin n) → ℝ) (q : Word n) :
    q.firstMass w0 w * (q.tiltFirst w0 w h0 hw).emittedExpectation f =
      q.firstWeightedExpectation w0 w f := by
  induction q with
  | stop => rfl
  | emit i q ih => rfl
  | mix p u v hu hv =>
    simp only [Word.tiltFirst, Word.firstMass, Word.firstWeightedExpectation]
    split
    · rename_i hp
      let A := (1-p.val)*u.firstMass w0 w
      let B := p.val*v.firstMass w0 w
      have hp' : 0 < A+B := hp
      have ha : (A+B) * (1-B/(A+B)) = A := by field_simp [hp'.ne']
      have hb : (A+B) * (B/(A+B)) = B := by field_simp [hp'.ne']
      change (A+B) * ((1-B/(A+B))*(u.tiltFirst w0 w h0 hw).emittedExpectation f+
        (B/(A+B))*(v.tiltFirst w0 w h0 hw).emittedExpectation f) = _
      rw [mul_add, ← mul_assoc, ← mul_assoc, ha, hb, ← hu, ← hv]
      unfold A B
      ring
    · rename_i hp
      have hm := (Word.mix p u v).firstMass_nonneg h0 hw
      have hz : (Word.mix p u v).firstMass w0 w = 0 := le_antisymm (le_of_not_gt hp) hm
      change (Word.mix p u v).firstMass w0 w * (Word.stop : Word n).emittedExpectation f =
        (Word.mix p u v).firstWeightedExpectation w0 w f
      rw [hz, zero_mul, Word.firstWeightedExpectation_zero h0 hw f _ hz]

theorem Word.firstWeightedExpectation_partition {n : ℕ} (d : Fin n → Bool) (a b : ℝ)
    (f : List (Fin n) → ℝ) (q : Word n) :
    q.firstWeightedExpectation (1-(a+b)/2) (fun i => if d i then 1-a else 1-b) f +
      a*q.firstWeightedExpectation (1/2) (fun i => if d i then 1 else 0) f +
      b*q.firstWeightedExpectation (1/2) (fun i => if d i then 0 else 1) f =
      q.emittedExpectation f := by
  induction q with
  | stop => simp [Word.firstWeightedExpectation, Word.emittedExpectation]; ring
  | emit i q ih =>
    cases e : d i <;>
      simp [Word.firstWeightedExpectation, Word.emittedExpectation,e] <;> ring
  | mix p u v hu hv =>
    simp only [Word.firstWeightedExpectation, Word.emittedExpectation]
    rw [← hu, ← hv]
    ring

def CensoredWord.rawProjection {n : ℕ} : CensoredWord n → Word n
  | .stop => .stop
  | .skip i q => .emit i q.rawProjection
  | .mark i u v => .emit i (.mix halfPrice u.rawProjection v.rawProjection)
  | .reveal p u v => .mix p u.rawProjection v.rawProjection

end OneExponent

namespace OneExponent

/-- The local three-stratum acceptance law conserves every raw-word
observable, even if the rejection mass is zero. -/
theorem Word.censor_sampler_expectation_step {n : ℕ} (q : Word n) (d : Fin n → Bool)
    (g : List (Fin n) → ℝ) (r : ℝ) (hr : 0 < r) (hs : 0 < 1-r)
    (hd : q.firstMass (1/2) (fun j => if d j then 1 else 0) = r)
    (b : ℝ) (_ht : 0 ≤ b) (ht₁ : b ≤ r) (ht₂ : b ≤ 1-r) :
    let a := b/r
    let c := b/(1-r)
    let hu : ∀ j, 0 ≤ (if d j then 1 else 0 : ℝ) := by intro j; split <;> norm_num
    let hv : ∀ j, 0 ≤ (if d j then 0 else 1 : ℝ) := by intro j; split <;> norm_num
    let hw : ∀ j, 0 ≤ (if d j then 1-a else 1-c) := by
      intro j; split
      · exact sub_nonneg.mpr ((div_le_one hr).mpr ht₁)
      · exact sub_nonneg.mpr ((div_le_one hs).mpr ht₂)
    let h0 : 0 ≤ 1-(a+c)/2 := by
      have h₁ := (div_le_one hr).mpr ht₁
      have h₂ := (div_le_one hs).mpr ht₂
      dsimp [a,c]; linarith
    let p := q.tiltFirst (1/2) (fun j => if d j then 1 else 0) (by norm_num) hu
    let m := q.tiltFirst (1/2) (fun j => if d j then 0 else 1) (by norm_num) hv
    let miss := q.tiltFirst (1-(a+c)/2) (fun j => if d j then 1-a else 1-c) h0 hw
    (1-2*b)*miss.emittedExpectation g +
      b*p.emittedExpectation g + b*m.emittedExpectation g = q.emittedExpectation g := by
  dsimp only
  have hmP : q.firstMass (1/2) (fun j => if d j then 1 else 0) = r := hd
  have hmM := q.firstMass_direction_affine d 0 1
  have hmM : q.firstMass (1/2) (fun j => if d j then 0 else 1) = 1-r := by
    simpa only [zero_mul, one_mul, zero_add, hd] using hmM
  have hmMiss : q.firstMass (1-(b/r+b/(1-r))/2)
      (fun j => if d j then 1-b/r else 1-b/(1-r)) = 1-2*b := by
    rw [show 1-(b/r+b/(1-r))/2 = ((1-b/r)+(1-b/(1-r)))/2 by ring,
      Word.firstMass_direction_affine, hd, sub_mul, sub_mul,
      div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hs.ne']
    ring
  have hP := q.tiltFirst_emittedExpectation
    (w := fun j => if d j then 1 else 0) (show (0:ℝ) ≤ 1/2 by norm_num)
    (fun j => by dsimp only; split <;> norm_num) g
  have hM := q.tiltFirst_emittedExpectation
    (w := fun j => if d j then 0 else 1) (show (0:ℝ) ≤ 1/2 by norm_num)
    (fun j => by dsimp only; split <;> norm_num) g
  have hMiss := q.tiltFirst_emittedExpectation
    (w := fun j => if d j then 1-b/r else 1-b/(1-r))
    (show 0 ≤ 1-(b/r+b/(1-r))/2 by
      linarith [(div_le_one hr).mpr ht₁,(div_le_one hs).mpr ht₂])
    (fun j => by dsimp only; split
                 · exact sub_nonneg.mpr ((div_le_one hr).mpr ht₁)
                 · exact sub_nonneg.mpr ((div_le_one hs).mpr ht₂)) g
  rw [hmP] at hP
  rw [hmM] at hM
  rw [hmMiss] at hMiss
  rw [hMiss]
  have hpart := q.firstWeightedExpectation_partition d (b/r) (b/(1-r)) g
  rw [← hP, ← hM, ← mul_assoc, div_mul_cancel₀ _ hr.ne',
    ← mul_assoc, div_mul_cancel₀ _ hs.ne'] at hpart
  exact hpart
end OneExponent

namespace OneExponent

/-- The full raw output law is unchanged by inserting all censoring marks,
when fuel covers the bounded original history tree. -/
theorem Word.censorSampler_rawExpectation {n : ℕ} (k : ℕ) (w : Word n)
    (g : List (Fin n) → ℝ) (hk : w.nodeDepth ≤ k) :
    (w.censorSampler k).rawProjection.emittedExpectation g = w.emittedExpectation g := by
  induction k generalizing w g with
  | zero =>
    cases w with
    | stop => rfl
    | emit j w => simp [Word.nodeDepth] at hk
    | mix p u v => simp [Word.nodeDepth] at hk
  | succ k ih =>
    cases w with
    | stop => rfl
    | mix p u v =>
      have hk' : max u.nodeDepth v.nodeDepth ≤ k := by
        change 1+max u.nodeDepth v.nodeDepth ≤ k+1 at hk
        omega
      simp only [Word.censorSampler, CensoredWord.rawProjection, Word.emittedExpectation]
      rw [ih _ _ ((le_max_left _ _).trans hk'), ih _ _ ((le_max_right _ _).trans hk')]
    | emit i q =>
      have hk' : q.nodeDepth ≤ k := by
        change 1+q.nodeDepth ≤ k+1 at hk
        omega
      simp only [Word.censorSampler]
      split
      · rename_i hh
        simp only [CensoredWord.rawProjection, Word.emittedExpectation]
        let d : Fin n → Bool := fun j => decide (i < j)
        let r := q.firstMass (1/2) (fun j => if d j then 1 else 0)
        let b := min r (1-r)
        have hr : 0 < r := hh.1
        have hv : 0 < 1-r := hh.2
        have hb : 0 ≤ b := le_min hr.le hv.le
        have hstep := q.censor_sampler_expectation_step d (fun s => g (i::s))
          r hr hv rfl b hb (min_le_left _ _) (min_le_right _ _)
        simp only [halfPrice, show (1:ℝ)-(1/2) = 1/2 by norm_num]
        rw [ih _ _ ((Word.tiltFirst_depth_le _ _ _).trans hk'),
          ih _ _ ((Word.tiltFirst_depth_le _ _ _).trans hk'),
          ih _ _ ((Word.tiltFirst_depth_le _ _ _).trans hk')]
        dsimp only at hstep
        convert hstep using 1; ring
      · simpa only [CensoredWord.rawProjection, Word.emittedExpectation] using
          ih q (fun s => g (i::s)) hk'

theorem Word.fullCensorSampler_rawExpectation {n : ℕ} (w : Word n)
    (g : List (Fin n) → ℝ) :
    w.fullCensorSampler.rawProjection.emittedExpectation g = w.emittedExpectation g :=
  w.censorSampler_rawExpectation w.nodeDepth g le_rfl
end OneExponent

namespace OneExponent

/-- Directional property of the next raw output, excluding termination and
ignoring exactly zero probability reveals. -/
def CensoredWord.nextSatisfies {n : ℕ} (P : Fin n → Prop) : CensoredWord n → Prop
  | .stop => True
  | .skip i _ => P i
  | .mark i _ _ => P i
  | .reveal p l r => (0 < 1-p.val → l.nextSatisfies P) ∧
      (0 < p.val → r.nextSatisfies P)

/-- The invariant of an ideal censored run source. Its children follow the
strict original departure direction unless they terminate. -/
def CensoredWord.directional {n : ℕ} : CensoredWord n → Prop
  | .stop => True
  | .skip _ t => t.directional
  | .mark i u v => u.nextSatisfies (· < i) ∧ v.nextSatisfies (i < ·) ∧
      u.directional ∧ v.directional
  | .reveal _ u v => u.directional ∧ v.directional

theorem CensoredWord.rawSurv_eq_empty {n : ℕ} {P Q : Fin n → Prop}
    (w : CensoredWord n) (hp : w.nextSatisfies Q) (hdisj : ∀ i, Q i → ¬P i) :
    surv P w.rawProjection = surv (fun _ => False) w.rawProjection := by
  classical
  induction w with
  | stop => rfl
  | skip i w ih =>
    change Q i at hp
    simp [CensoredWord.rawProjection, surv, hdisj i hp]
  | mark i u v hu hv =>
    change Q i at hp
    simp [CensoredWord.rawProjection, surv, hdisj i hp]
  | reveal p u v hu hv =>
    obtain ⟨hu',hv'⟩ := hp
    simp only [CensoredWord.rawProjection, surv]
    congr 1
    · by_cases h : 0 < 1-p.val
      · rw [hu (hu' h)]
      · have he : 1-p.val = 0 := le_antisymm (le_of_not_gt h) (sub_nonneg.mpr p.property.2)
        rw [he,zero_mul,zero_mul]
    · by_cases h : 0 < p.val
      · rw [hv (hv' h)]
      · have he : p.val = 0 := le_antisymm (le_of_not_gt h) p.property.1
        rw [he,zero_mul,zero_mul]

/-- An empty raw suffix has no marked outputs, independent of counters. -/
theorem CensoredWord.empty_le_lift {n : ℕ} {K : ℕ} (w : CensoredWord n)
    (st : Fin n → ℤ) (P : Fin (n*(2*K+1)) → Prop) :
    surv (fun _ => False) w.rawProjection ≤ surv P (w.lift K st) := by
  classical
  induction w generalizing st with
  | stop => rfl
  | skip i q ih =>
    simp only [CensoredWord.rawProjection,CensoredWord.lift,surv,if_false]
    exact (surv_bounds _ _).1
  | mark i u v hu hv =>
    simp only [CensoredWord.rawProjection,surv,if_false]
    exact (surv_bounds _ _).1
  | reveal p u v hu hv =>
    simp only [CensoredWord.rawProjection,CensoredWord.lift,surv]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu st) (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (hv st) p.property.1)

theorem CensoredWord.weak_up_le_lift {n : ℕ} (K : ℕ) (i : Fin n) (a : ℤ)
    (ha : |a| ≤ (K:ℤ)) (w : CensoredWord n) (hd : w.directional)
    (st : Fin n → ℤ) (hinv : a < st i) :
    surv (fun j => i ≤ j) w.rawProjection ≤
      surv (fun j => markedRunFin K i a ha < j) (w.lift K st) := by
  classical
  induction w generalizing st with
  | stop => rfl
  | skip j w ih =>
    simp only [CensoredWord.rawProjection, CensoredWord.lift, surv]
    split
    · exact ih hd st hinv
    · exact (surv_bounds _ _).1
  | reveal p u v hu hv =>
    obtain ⟨hdu,hdv⟩ := hd
    simp only [CensoredWord.rawProjection, CensoredWord.lift, surv]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu hdu st hinv) (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (hv hdv st hinv) p.property.1)
  | mark j u v hu hv =>
    obtain ⟨hdu,hdv,hud,hvd⟩ := hd
    simp only [CensoredWord.rawProjection, CensoredWord.lift]
    rw [surv]
    by_cases hij : i ≤ j
    · rw [if_pos hij]
      split
      · rename_i hc
        have hstrict : markedRunFin K i a ha < markedRunFin K j (st j) hc := by
          rcases le_iff_eq_or_lt.mp hij with h | h
          · subst j
            exact markedRunFin_order K i i a (st i) ha hc (Or.inr ⟨rfl,hinv⟩)
          · exact markedRunFin_order K i j a (st j) ha hc (Or.inl h)
        rw [surv, if_pos hstrict, surv, surv]
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr halfPrice.property.2)
          by_cases h : i = j
          · subst j
            rw [u.rawSurv_eq_empty hdu (fun j hj => not_le.mpr hj)]
            exact u.empty_le_lift _ _
          · exact hu hud _ (by simpa [h] using hinv)
        · apply mul_le_mul_of_nonneg_left _ halfPrice.property.1
          apply hv hvd
          by_cases h : i = j
          · subst j; simpa using hinv.trans (markedRunStep_up (st i))
          · simpa [h] using hinv
      · exact (surv_bounds _ _).2
    · rw [if_neg hij]
      exact (surv_bounds _ _).1

end OneExponent

namespace OneExponent

theorem CensoredWord.weak_down_le_lift {n : ℕ} (K : ℕ) (i : Fin n) (a : ℤ)
    (ha : |a| ≤ (K:ℤ)) (w : CensoredWord n) (hd : w.directional)
    (st : Fin n → ℤ) (hinv : st i < a) :
    surv (fun j => j ≤ i) w.rawProjection ≤
      surv (fun j => j < markedRunFin K i a ha) (w.lift K st) := by
  classical
  induction w generalizing st with
  | stop => rfl
  | skip j w ih =>
    simp only [CensoredWord.rawProjection, CensoredWord.lift, surv]
    split
    · exact ih hd st hinv
    · exact (surv_bounds _ _).1
  | reveal p u v hu hv =>
    obtain ⟨hdu,hdv⟩ := hd
    simp only [CensoredWord.rawProjection, CensoredWord.lift, surv]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu hdu st hinv) (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (hv hdv st hinv) p.property.1)
  | mark j u v hu hv =>
    obtain ⟨hdu,hdv,hud,hvd⟩ := hd
    simp only [CensoredWord.rawProjection, CensoredWord.lift]
    rw [surv]
    by_cases hij : j ≤ i
    · rw [if_pos hij]
      split
      · rename_i hc
        have hstrict : markedRunFin K j (st j) hc < markedRunFin K i a ha := by
          rcases le_iff_eq_or_lt.mp hij with h | h
          · subst j
            exact markedRunFin_order K i i (st i) a hc ha (Or.inr ⟨rfl,hinv⟩)
          · exact markedRunFin_order K j i (st j) a hc ha (Or.inl h)
        rw [surv, if_pos hstrict, surv, surv]
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr halfPrice.property.2)
          apply hu hud
          by_cases h : i = j
          · subst j; simpa using (markedRunStep_down (st i)).trans hinv
          · simpa [h] using hinv
        · apply mul_le_mul_of_nonneg_left _ halfPrice.property.1
          by_cases h : i = j
          · subst j
            rw [v.rawSurv_eq_empty hdv (fun j hj => not_le.mpr hj)]
            exact v.empty_le_lift _ _
          · exact hv hvd _ (by simpa [h] using hinv)
      · exact (surv_bounds _ _).2
    · rw [if_neg hij]
      exact (surv_bounds _ _).1

/-- A fresh-start proof test for the full raw next-output law. -/
def Word.nextSatisfies {n : ℕ} (P : Fin n → Prop) : Word n → Prop
  | .stop => True
  | .emit i _ => P i
  | .mix p u v => (0 < 1-p.val → u.nextSatisfies P) ∧ (0 < p.val → v.nextSatisfies P)

theorem Word.nextSatisfies_iff_zero_firstMass {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (w : Word n) :
    w.nextSatisfies P ↔ w.firstMass 0 (fun j => if P j then 0 else 1) = 0 := by
  induction w with
  | stop => simp [Word.nextSatisfies, Word.firstMass]
  | emit i q ih =>
    by_cases h : P i <;> simp [Word.nextSatisfies, Word.firstMass,h]
  | mix p u v hu hv =>
    simp only [Word.nextSatisfies, Word.firstMass]
    rw [hu,hv]
    let a := u.firstMass 0 (fun j => if P j then 0 else 1)
    let b := v.firstMass 0 (fun j => if P j then 0 else 1)
    have ha : 0 ≤ a := u.firstMass_nonneg le_rfl (fun i => by split <;> norm_num)
    have hb : 0 ≤ b := v.firstMass_nonneg le_rfl (fun i => by split <;> norm_num)
    change ((0 < 1-p.val → a=0) ∧ (0 < p.val → b=0)) ↔ (1-p.val)*a+p.val*b=0
    have q0 := sub_nonneg.mpr p.property.2
    have q1 := p.property.1
    constructor
    · rintro ⟨h,g⟩
      have H : (1-p.val)*a=0 :=
        if e : 0 < 1-p.val then mul_eq_zero.mpr (Or.inr (h e))
        else mul_eq_zero.mpr (Or.inl (le_antisymm (le_of_not_gt e) q0))
      have G : p.val*b=0 :=
        if e : 0 < p.val then mul_eq_zero.mpr (Or.inr (g e))
        else mul_eq_zero.mpr (Or.inl (le_antisymm (le_of_not_gt e) q1))
      rw [H,G,add_zero]
    · intro e
      have ha' : (1-p.val)*a=0 := by linarith [mul_nonneg q1 hb,mul_nonneg q0 ha]
      have hb' : p.val*b=0 := by linarith [mul_nonneg q1 hb,mul_nonneg q0 ha]
      exact ⟨fun h => (mul_eq_zero.mp ha').resolve_left h.ne',
        fun h => (mul_eq_zero.mp hb').resolve_left h.ne'⟩

theorem CensoredWord.nextSatisfies_rawProjection {n : ℕ} (P : Fin n → Prop)
    (w : CensoredWord n) : w.rawProjection.nextSatisfies P ↔ w.nextSatisfies P := by
  induction w with
  | stop => rfl
  | skip i q ih => rfl
  | mark i u v hu hv => rfl
  | reveal p u v hu hv =>
    simp only [CensoredWord.rawProjection, Word.nextSatisfies, CensoredWord.nextSatisfies]
    rw [hu,hv]

theorem Word.firstMass_as_observable {n : ℕ} (w0 : ℝ) (f : Fin n → ℝ) (w : Word n) :
    w.firstMass w0 f = w.emittedExpectation (fun ys =>
      match ys with | [] => w0 | y::_ => f y) := by
  induction w with
  | stop => rfl
  | emit i w ih =>
    simp only [Word.firstMass, Word.emittedExpectation]
    -- A first-output probe is constant once that output has occurred.
    have hc : ∀ q : Word n, q.emittedExpectation (fun _ => f i) = f i := by
      intro q
      induction q with
      | stop => rfl
      | emit j v hj => exact hj
      | mix p u v hu hv => simp only [Word.emittedExpectation,hu,hv]; ring
    exact (hc w).symm
  | mix p u v hu hv =>
    simp only [Word.firstMass,Word.emittedExpectation]
    rw [hu,hv]

theorem Word.censorSampler_nextSatisfies {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (k : ℕ) (w : Word n) (hk : w.nodeDepth ≤ k) :
    (w.censorSampler k).nextSatisfies P ↔ w.nextSatisfies P := by
  rw [← CensoredWord.nextSatisfies_rawProjection,
    Word.nextSatisfies_iff_zero_firstMass, Word.nextSatisfies_iff_zero_firstMass,
    Word.firstMass_as_observable, Word.firstMass_as_observable,
    Word.censorSampler_rawExpectation k w _ hk]
end OneExponent

namespace OneExponent

theorem Word.tiltFirst_nextRestriction {n : ℕ} (P Q : Fin n → Prop)
    {w0 : ℝ} {w : Fin n → ℝ} (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i)
    (hRestrict : ∀ i, Q i → 0 < w i → P i) (q : Word n)
    (hQ : q.nextSatisfies Q) (hMass : 0 < q.firstMass w0 w) :
    (q.tiltFirst w0 w h0 hw).nextSatisfies P := by
  induction q with
  | stop => trivial
  | emit i q ih => exact hRestrict i hQ hMass
  | mix p u v hu hv =>
    change (0 < 1-p.val → u.nextSatisfies Q) ∧ (0 < p.val → v.nextSatisfies Q) at hQ
    let A := (1-p.val)*u.firstMass w0 w
    let B := p.val*v.firstMass w0 w
    have hp : 0 < A+B := hMass
    simp only [Word.tiltFirst]
    split
    · change (0 < 1-B/(A+B) → (u.tiltFirst w0 w h0 hw).nextSatisfies P) ∧
        (0 < B/(A+B) → (v.tiltFirst w0 w h0 hw).nextSatisfies P)
      constructor
      · intro H
        have hA : 0 < A := by
          rw [sub_pos, div_lt_one hp] at H
          linarith
        have hA' : 0 < (1-p.val)*u.firstMass w0 w := hA
        have h₁ : 0 < 1-p.val := by
          by_contra! h; exact (not_lt_of_ge
            (mul_nonpos_of_nonpos_of_nonneg h (u.firstMass_nonneg h0 hw))) hA'
        have h₂ : 0 < u.firstMass w0 w := by
          by_contra! h; exact (not_lt_of_ge
            (mul_nonpos_of_nonneg_of_nonpos h₁.le h)) hA'
        exact hu (hQ.1 h₁) h₂
      · intro H
        have hB : 0 < B := by
          have t := mul_pos H hp
          rw [div_mul_cancel₀ _ hp.ne'] at t
          exact t
        have hB' : 0 < p.val*v.firstMass w0 w := hB
        have h₁ : 0 < p.val := by
          by_contra! h; exact (not_lt_of_ge
            (mul_nonpos_of_nonpos_of_nonneg h (v.firstMass_nonneg h0 hw))) hB'
        have h₂ : 0 < v.firstMass w0 w := by
          by_contra! h; exact (not_lt_of_ge
            (mul_nonpos_of_nonneg_of_nonpos h₁.le h)) hB'
        exact hv (hQ.2 h₁) h₂
    · trivial

theorem Word.tiltFirst_nextPreserved {n : ℕ} (P : Fin n → Prop)
    {w0 : ℝ} {w : Fin n → ℝ} (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i)
    (q : Word n) (hQ : q.nextSatisfies P) :
    (q.tiltFirst w0 w h0 hw).nextSatisfies P := by
  by_cases hM : 0 < q.firstMass w0 w
  · exact q.tiltFirst_nextRestriction P P h0 hw (fun _ h _ => h) hQ hM
  · cases q with
    | stop => trivial
    | emit i q => exact hQ
    | mix p u v =>
      simp only [Word.firstMass] at hM
      simp [Word.tiltFirst,hM,Word.nextSatisfies]

/-- A no-equal-neighbor source. The recursion tracks the original revealed
continuation at each emitted rank, not just a realized list. -/
def Word.distinctNeighbors {n : ℕ} : Word n → Prop
  | .stop => True
  | .emit i q => q.nextSatisfies (· ≠ i) ∧ q.distinctNeighbors
  | .mix _ u v => u.distinctNeighbors ∧ v.distinctNeighbors

theorem Word.tiltFirst_distinctNeighbors {n : ℕ} {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (q : Word n) (hq : q.distinctNeighbors) :
    (q.tiltFirst w0 w h0 hw).distinctNeighbors := by
  induction q with
  | stop => trivial
  | emit i q ih => exact hq
  | mix p u v hu hv =>
    simp only [Word.tiltFirst]
    split
    · exact ⟨hu hq.1,hv hq.2⟩
    · trivial

end OneExponent

namespace OneExponent

theorem Word.censorSampler_directional {n : ℕ} (k : ℕ) (w : Word n)
    (hk : w.nodeDepth ≤ k) (hd : w.distinctNeighbors) :
    (w.censorSampler k).directional := by
  induction k generalizing w with
  | zero =>
    cases w with
    | stop => trivial
    | emit i q => simp [Word.nodeDepth] at hk
    | mix p u v => simp [Word.nodeDepth] at hk
  | succ k ih =>
    cases w with
    | stop => trivial
    | mix p u v =>
      have hk' : max u.nodeDepth v.nodeDepth ≤ k := by
        change 1+max u.nodeDepth v.nodeDepth ≤ k+1 at hk
        omega
      exact ⟨ih u ((le_max_left _ _).trans hk') hd.1,
        ih v ((le_max_right _ _).trans hk') hd.2⟩
    | emit i q =>
      have hk' : q.nodeDepth ≤ k := by
        change 1+q.nodeDepth ≤ k+1 at hk
        omega
      obtain ⟨hNext,hDist⟩ := hd
      simp only [Word.censorSampler]
      split
      · rename_i hh
        simp only [CensoredWord.directional]
        refine ⟨ih _ ((Word.tiltFirst_depth_le _ _ _).trans hk')
                  (Word.tiltFirst_distinctNeighbors _ _ _ hDist), ?_, ?_, ?_, ?_⟩
        · apply (Word.censorSampler_nextSatisfies _ k _
            ((Word.tiltFirst_depth_le _ _ _).trans hk')).2
          apply Word.tiltFirst_nextRestriction (· < i) (· ≠ i) _ _ _ _ hNext
          swap
          · intro j hji hweight
            by_contra! hh'
            have hij : i < j := lt_of_le_of_ne hh' hji.symm
            simp [hij] at hweight
          · let d : Fin n → Bool := fun j => decide (i < j)
            have hA := q.firstMass_direction_affine d 0 1
            simp only [zero_mul,one_mul,zero_add] at hA
            change 0 < q.firstMass (1/2) (fun j => if d j then 0 else 1)
            exact (lt_of_lt_of_eq hh.2 hA.symm)
        · apply (Word.censorSampler_nextSatisfies _ k _
            ((Word.tiltFirst_depth_le _ _ _).trans hk')).2
          apply Word.tiltFirst_nextRestriction (i < ·) (· ≠ i) _ _ _ _ hNext
          swap
          · intro j hji hweight
            by_contra! hij
            have hh' : ¬ i < j := not_lt_of_ge hij
            simp [hh'] at hweight
          · exact hh.1
        · exact ih _ ((Word.tiltFirst_depth_le _ _ _).trans hk')
            (Word.tiltFirst_distinctNeighbors _ _ _ hDist)
        · exact ih _ ((Word.tiltFirst_depth_le _ _ _).trans hk')
            (Word.tiltFirst_distinctNeighbors _ _ _ hDist)
      · exact ih q hk' hDist

theorem Word.fullCensorSampler_directional {n : ℕ} (w : Word n) (hd : w.distinctNeighbors) :
    w.fullCensorSampler.directional :=
  w.censorSampler_directional w.nodeDepth le_rfl hd

end OneExponent

namespace OneExponent

/-- A retained marked rank carries the weak upper-survival of its actual raw
conditional continuation into strict survival for the corresponding lifted
rank. The earlier claim is unaffected by stopping the lift later. -/
theorem CensoredWord.anchor_up {n : ℕ} (K : ℕ) (i : Fin n) (st : Fin n → ℤ)
    (hc : |st i| ≤ (K:ℤ)) (u v : CensoredWord n)
    (hLeft : u.nextSatisfies (· < i)) (hRight : v.directional) :
    surv (fun j => i ≤ j) (.mix halfPrice u.rawProjection v.rawProjection) ≤
      up (markedRunFin K i (st i) hc) (.mix halfPrice
        (u.lift K (fun j => if j=i then markedRunStep (st j) false else st j))
        (v.lift K (fun j => if j=i then markedRunStep (st j) true else st j))) := by
  unfold up
  simp only [surv]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr halfPrice.property.2)
    rw [u.rawSurv_eq_empty hLeft (fun j hj => not_le.mpr hj)]
    exact u.empty_le_lift _ _
  · apply mul_le_mul_of_nonneg_left _ halfPrice.property.1
    apply v.weak_up_le_lift _ _ _ hc hRight
    simp only [if_pos rfl]
    exact markedRunStep_up _

theorem CensoredWord.anchor_down {n : ℕ} (K : ℕ) (i : Fin n) (st : Fin n → ℤ)
    (hc : |st i| ≤ (K:ℤ)) (u v : CensoredWord n)
    (hRight : v.nextSatisfies (i < ·)) (hLeft : u.directional) :
    surv (fun j => j ≤ i) (.mix halfPrice u.rawProjection v.rawProjection) ≤
      down (markedRunFin K i (st i) hc) (.mix halfPrice
        (u.lift K (fun j => if j=i then markedRunStep (st j) false else st j))
        (v.lift K (fun j => if j=i then markedRunStep (st j) true else st j))) := by
  unfold down
  simp only [surv]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr halfPrice.property.2)
    apply u.weak_down_le_lift _ _ _ hc hLeft
    simp only [if_pos rfl]
    exact markedRunStep_down _
  · apply mul_le_mul_of_nonneg_left _ halfPrice.property.1
    rw [v.rawSurv_eq_empty hRight (fun j hj => not_le.mpr hj)]
    exact v.empty_le_lift _ _

theorem Word.firstWeightedSurv_lower_on_next {n : ℕ} {w0 c : ℝ} {w : Fin n → ℝ}
    (h0 : c ≤ w0) (P Q : Fin n → Prop)
    (hw : ∀ i, P i → Q i → c ≤ w i) (q : Word n) (hQ : q.nextSatisfies Q) :
    c * surv P q ≤ q.firstWeightedSurv w0 w P := by
  classical
  induction q with
  | stop => simpa [surv, Word.firstWeightedSurv] using h0
  | emit i t ih =>
    simp only [Word.firstWeightedSurv]
    by_cases h : P i
    · exact mul_le_mul_of_nonneg_right (hw i h hQ) (surv_bounds _ _).1
    · simp [surv,h]
  | mix p u v hu hv =>
    obtain ⟨hL,hR⟩ := hQ
    simp only [surv, Word.firstWeightedSurv]
    rw [mul_add, mul_left_comm c, mul_left_comm c]
    apply add_le_add
    · by_cases h : 0 < 1-p.val
      · exact mul_le_mul_of_nonneg_left (hu (hL h)) h.le
      · have he := le_antisymm (le_of_not_gt h) (sub_nonneg.mpr p.property.2)
        rw [he,zero_mul,zero_mul]
    · by_cases h : 0 < p.val
      · exact mul_le_mul_of_nonneg_left (hv (hR h)) h.le
      · have he := le_antisymm (le_of_not_gt h) p.property.1
        rw [he,zero_mul,zero_mul]

theorem Word.surv_as_observable {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (w : Word n) :
    surv P w = w.emittedExpectation (fun ys => if ∀ y ∈ ys, P y then 1 else 0) := by
  classical
  induction w with
  | stop => simp [surv, Word.emittedExpectation]
  | emit i q ih =>
    by_cases h : P i
    · simpa [surv, Word.emittedExpectation, h] using ih
    · suffices hc : ∀ w : Word n, w.emittedExpectation (fun _ => 0) = 0 by
        simpa [surv, Word.emittedExpectation, h] using (hc q).symm
      intro w
      induction w with
      | stop => rfl
      | emit j q ih => exact ih
      | mix p u v hu hv => simp [Word.emittedExpectation,hu,hv]
  | mix p u v hu hv =>
    rw [surv, Word.emittedExpectation, hu, hv]

theorem Word.censorSampler_rawSurv {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (k : ℕ) (w : Word n) (hk : w.nodeDepth ≤ k) :
    surv P (w.censorSampler k).rawProjection = surv P w := by
  rw [Word.surv_as_observable, Word.surv_as_observable,
    Word.censorSampler_rawExpectation k w _ hk]
end OneExponent

namespace OneExponent
open Real

/-- A one-direction conditional tail retains at least half of its original
one-side survival mass (half is only needed for termination). -/
theorem Word.direction_tilt_weak_lower {n : ℕ} (P Q : Fin n → Prop)
    (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ j, P j → Q j → 1 ≤ v j)
    (q : Word n) (hQ : q.nextSatisfies Q) {r : ℝ} (hr : 0 < r)
    (hMass : q.firstMass (1/2) v = r) :
    surv P q / (2*r) ≤ surv P (q.tiltFirst (1/2) v (by norm_num) hv) := by
  have hm := q.firstWeightedSurv_lower_on_next
    (c := (1/2:ℝ)) (w := v) le_rfl P Q (fun j hP hQ => (by norm_num : (1:ℝ)/2 ≤ 1).trans
      (hp j hP hQ)) hQ
  have h := q.tiltFirst_survival (by norm_num : (0:ℝ) ≤ 1/2) hv P
  rw [hMass] at h
  rw [← h] at hm
  rw [div_le_iff₀ (by positivity : 0 < 2*r)]
  linarith

/-- The conditional survival of an actual weighted branch of the censoring
sampler; this compares the mark's fair pair to the original source. -/
theorem Word.censor_fair_weak_bounds {n : ℕ} (i : Fin n) (q : Word n) (k : ℕ)
    (hk : q.nodeDepth ≤ k) (hne : q.nextSatisfies (· ≠ i))
    (r : ℝ) (hr : 0 < r) (hs : 0 < 1-r)
    (hm : q.firstMass (1/2) (fun j => if i < j then 1 else 0) = r) :
    let u := q.tiltFirst (1/2) (fun j => if i < j then 1 else 0) (by norm_num)
      (by intro j; dsimp only; split <;> norm_num)
    let v := q.tiltFirst (1/2) (fun j => if i < j then 0 else 1) (by norm_num)
      (by intro j; dsimp only; split <;> norm_num)
    let z := Word.mix halfPrice (v.censorSampler k).rawProjection (u.censorSampler k).rawProjection
    surv (fun j => i ≤ j) q/(4*r) ≤ surv (fun j => i ≤ j) z ∧
    surv (fun j => j ≤ i) q/(4*(1-r)) ≤ surv (fun j => j ≤ i) z := by
  dsimp only
  have hneg := q.firstMass_direction_affine (fun j => decide (i < j)) 0 1
  simp only [decide_eq_true_eq, zero_add, zero_mul, one_mul] at hneg
  rw [hm] at hneg
  simp only [surv, halfPrice, show (1:ℝ)-1/2=1/2 by norm_num]
  constructor
  · have hp := q.direction_tilt_weak_lower (i ≤ ·) (· ≠ i)
      (fun j => if i < j then 1 else 0) (by intro j; dsimp only; split <;> norm_num)
      (fun j h₁ h₂ => by dsimp only; rw [if_pos (lt_of_le_of_ne h₁ h₂.symm)]) hne hr hm
    rw [Word.censorSampler_rawSurv _ _ _ ((Word.tiltFirst_depth_le _ _ _).trans hk)]
    rw [Word.censorSampler_rawSurv _ _ _ ((Word.tiltFirst_depth_le _ _ _).trans hk)]
    have hp' := (div_le_iff₀ (show 0 < 2*r by positivity)).mp hp
    have hn := (surv_bounds (i ≤ ·)
      (q.tiltFirst (1/2) (fun j => if i < j then 0 else 1) (by norm_num)
        (by intro j; dsimp only; split <;> norm_num))).1
    rw [div_le_iff₀ (by positivity : 0 < 4*r)]
    nlinarith [mul_nonneg hr.le hn]
  · have hp := q.direction_tilt_weak_lower (· ≤ i) (· ≠ i)
      (fun j => if i < j then 0 else 1) (by intro j; dsimp only; split <;> norm_num)
      (fun j h₁ _h₂ => by dsimp only; rw [if_neg (not_lt.mpr h₁)]) hne hs hneg
    rw [Word.censorSampler_rawSurv _ _ _ ((Word.tiltFirst_depth_le _ _ _).trans hk)]
    rw [Word.censorSampler_rawSurv _ _ _ ((Word.tiltFirst_depth_le _ _ _).trans hk)]
    have hp' := (div_le_iff₀ (show 0 < 2*(1-r) by positivity)).mp hp
    have hn := (surv_bounds (· ≤ i)
      (q.tiltFirst (1/2) (fun j => if i < j then 1 else 0) (by norm_num)
        (by intro j; dsimp only; split <;> norm_num))).1
    rw [div_le_iff₀ (by positivity : 0 < 4*(1-r))]
    nlinarith [mul_nonneg hs.le hn]
end OneExponent

namespace OneExponent
open Real

/-- Sum of conditional raw weak products, only at the actual retained marks. -/
def CensoredWord.markPressure {n : ℕ} (a : ℝ) : CensoredWord n → ℝ
  | .stop => 0
  | .skip _ q => q.markPressure a
  | .reveal p u v => (1-p.val)*u.markPressure a+p.val*v.markPressure a
  | .mark i u v =>
    let q := Word.mix halfPrice u.rawProjection v.rawProjection
    (surv (i ≤ ·) q * surv (· ≤ i) q)^a + (u.markPressure a+v.markPressure a)/2

theorem CensoredWord.markPressure_bound {n : ℕ} (a : ℝ) (ha : 0 ≤ a) (w : CensoredWord n) :
    w.markPressure a ≤ w.fairTree.markDepth := by
  induction w with
  | stop => simp [CensoredWord.markPressure,CensoredWord.fairTree,FairMarkTree.markDepth]
  | skip i q hq => exact hq
  | reveal p u v hu hv =>
    have h₁ : (u.fairTree.markDepth:ℝ) ≤ max u.fairTree.markDepth v.fairTree.markDepth := by
      exact_mod_cast (le_max_left u.fairTree.markDepth v.fairTree.markDepth)
    have h₂ : (v.fairTree.markDepth:ℝ) ≤ max u.fairTree.markDepth v.fairTree.markDepth := by
      exact_mod_cast (le_max_right u.fairTree.markDepth v.fairTree.markDepth)
    have hh := add_le_add
      (mul_le_mul_of_nonneg_left (hu.trans h₁) (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (hv.trans h₂) p.property.1)
    simp only [CensoredWord.markPressure,CensoredWord.fairTree,FairMarkTree.markDepth]
    linarith
  | mark i u v hu hv =>
    let q := Word.mix halfPrice u.rawProjection v.rawProjection
    have hp : (surv (i ≤ ·) q * surv (· ≤ i) q)^a ≤ 1 :=
      Real.rpow_le_one (mul_nonneg (surv_bounds _ _).1 (surv_bounds _ _).1)
        (mul_le_one₀ (surv_bounds _ _).2 (surv_bounds _ _).1 (surv_bounds _ _).2) ha
    have h₁ : (u.fairTree.markDepth:ℝ) ≤ max u.fairTree.markDepth v.fairTree.markDepth := by
      exact_mod_cast (le_max_left u.fairTree.markDepth v.fairTree.markDepth)
    have h₂ : (v.fairTree.markDepth:ℝ) ≤ max u.fairTree.markDepth v.fairTree.markDepth := by
      exact_mod_cast (le_max_right u.fairTree.markDepth v.fairTree.markDepth)
    have hu' := hu.trans h₁
    have hv' := hv.trans h₂
    simp only [CensoredWord.markPressure,CensoredWord.fairTree,FairMarkTree.markDepth,Nat.cast_add,Nat.cast_one]
    change (surv (i ≤ ·) q * surv (· ≤ i) q)^a + _ ≤ _
    linarith

def CensoredWord.overflowChance {n : ℕ} (K : ℕ) (st : Fin n → ℤ) : CensoredWord n → ℝ
  | .stop => 0
  | .skip _ w => w.overflowChance K st
  | .mark i u v =>
    if |st i| ≤ (K:ℤ) then
      (u.overflowChance K (fun j => if j=i then markedRunStep (st j) false else st j) +
      v.overflowChance K (fun j => if j=i then markedRunStep (st j) true else st j))/2
    else 1
  | .reveal p u v => (1-p.val)*u.overflowChance K st+p.val*v.overflowChance K st

/-- Comparison for the concrete lifted Word. The actual omitted contributions
are charged at the first overflow, while earlier marks retain their survival
on stopped tails. -/
theorem CensoredWord.markPressure_le_lift_add_overflow {n : ℕ} (s : ℝ) (hs : 0 ≤ s)
    (K m : ℕ) (w : CensoredWord n) (hd : w.directional) (hm : w.fairTree.markDepth ≤ m)
    (st : Fin n → ℤ) :
    w.markPressure (1+s/2) ≤ Z s (w.lift K st) + (m:ℝ)*w.overflowChance K st := by
  induction w generalizing st with
  | stop => simp [CensoredWord.markPressure,CensoredWord.lift,CensoredWord.overflowChance,Z,score]
  | skip i q hq => exact hq hd hm st
  | reveal p u v hu hv =>
    have hm' : max u.fairTree.markDepth v.fairTree.markDepth ≤ m := hm
    have h₁ := hu hd.1 ((le_max_left _ _).trans hm') st
    have h₂ := hv hd.2 ((le_max_right _ _).trans hm') st
    have hh := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left h₂ p.property.1)
    simp only [CensoredWord.markPressure,CensoredWord.lift,CensoredWord.overflowChance]
    change _ ≤ (1-p.val)*Z s (u.lift K st)+p.val*Z s (v.lift K st)+_
    linarith
  | mark i u v hu hv =>
    obtain ⟨hdu,hdv,hud,hvd⟩ := hd
    have hm' : 1+max u.fairTree.markDepth v.fairTree.markDepth ≤ m := hm
    have hmax : max u.fairTree.markDepth v.fairTree.markDepth ≤ m := by omega
    have hm₁ : u.fairTree.markDepth ≤ m := (le_max_left _ _).trans hmax
    have hm₂ : v.fairTree.markDepth ≤ m := (le_max_right _ _).trans hmax
    by_cases hc : |st i| ≤ (K:ℤ)
    · let U := u.lift K (fun j => if j=i then markedRunStep (st j) false else st j)
      let V := v.lift K (fun j => if j=i then markedRunStep (st j) true else st j)
      let r := markedRunFin K i (st i) hc
      let q := Word.mix halfPrice u.rawProjection v.rawProjection
      have hup := CensoredWord.anchor_up K i st hc u v hdu hvd
      have hdown := CensoredWord.anchor_down K i st hc u v hdv hud
      have hprod := mul_le_mul hup hdown (surv_bounds _ _).1 (surv_bounds _ _).1
      have hp := Real.rpow_le_rpow (mul_nonneg (surv_bounds _ _).1 (surv_bounds _ _).1)
        hprod (show 0 ≤ 1+s/2 by linarith)
      have h₁ := hu hud hm₁ (fun j => if j=i then markedRunStep (st j) false else st j)
      have h₂ := hv hvd hm₂ (fun j => if j=i then markedRunStep (st j) true else st j)
      simp only [CensoredWord.markPressure,CensoredWord.lift,CensoredWord.overflowChance, dif_pos hc, if_pos hc]
      change (surv (i ≤ ·) q * surv (· ≤ i) q)^(1+s/2) +
        (u.markPressure (1+s/2)+v.markPressure (1+s/2))/2 ≤
        Z s (.emit r (.mix halfPrice U V)) + _
      have hZ : Z s (.emit r (.mix halfPrice U V)) =
        (up r (.mix halfPrice U V)*down r (.mix halfPrice U V))^(1+s/2) +
          (Z s U+Z s V)/2 := by
        simp only [Z, score, product, halfPrice]; ring
      rw [hZ]
      linarith
    · simp only [CensoredWord.lift,CensoredWord.overflowChance,dif_neg hc,if_neg hc,mul_one]
      change _ ≤ (0:ℝ)+(m:ℝ)
      rw [zero_add]
      exact (CensoredWord.markPressure_bound _ (by linarith) _).trans (by exact_mod_cast hm)

end OneExponent

namespace OneExponent
open Real

/-- Weak directional pressure on unrepeated-adjacency source words. -/
def Word.weakPressure {n : ℕ} (a : ℝ) : Word n → ℝ
  | .stop => 0
  | .emit i q => (surv (i ≤ ·) q*surv (· ≤ i) q)^a + q.weakPressure a
  | .mix p u v => (1-p.val)*u.weakPressure a + p.val*v.weakPressure a

def Word.firstWeightedWeakPressure {n : ℕ} (a : ℝ) (w : Fin n → ℝ) : Word n → ℝ
  | .stop => 0
  | .emit i q => w i * (Word.emit i q).weakPressure a
  | .mix p u v => (1-p.val)*u.firstWeightedWeakPressure a w +
      p.val*v.firstWeightedWeakPressure a w

theorem Word.firstWeightedWeakPressure_zero {n : ℕ} (a : ℝ) {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (q : Word n) (hz : q.firstMass w0 w = 0) :
    q.firstWeightedWeakPressure a w = 0 := by
  induction q with
  | stop => rfl
  | emit i q h =>
    have hi : w i = 0 := hz
    simp [Word.firstWeightedWeakPressure, hi]
  | mix p u v hu hv =>
    change (1-p.val)*u.firstMass w0 w + p.val*v.firstMass w0 w = 0 at hz
    have hA := mul_nonneg (sub_nonneg.mpr p.property.2) (u.firstMass_nonneg h0 hw)
    have hB := mul_nonneg p.property.1 (v.firstMass_nonneg h0 hw)
    have heA : (1-p.val)*u.firstMass w0 w = 0 := by linarith
    have heB : p.val*v.firstMass w0 w = 0 := by linarith
    have eA : (1-p.val)*u.firstWeightedWeakPressure a w = 0 :=
      (mul_eq_zero.mpr ((mul_eq_zero.mp heA).imp id hu))
    have eB : p.val*v.firstWeightedWeakPressure a w = 0 :=
      (mul_eq_zero.mpr ((mul_eq_zero.mp heB).imp id hv))
    rw [Word.firstWeightedWeakPressure, eA, eB, add_zero]

theorem Word.tiltFirst_weakPressure {n : ℕ} (a : ℝ) {w0 : ℝ} {w : Fin n → ℝ}
    (h0 : 0 ≤ w0) (hw : ∀ i, 0 ≤ w i) (q : Word n) :
    q.firstMass w0 w * (q.tiltFirst w0 w h0 hw).weakPressure a =
      q.firstWeightedWeakPressure a w := by
  induction q with
  | stop => simp [Word.firstMass,Word.firstWeightedWeakPressure,Word.tiltFirst,Word.weakPressure]
  | emit i q ih => rfl
  | mix p u v hu hv =>
    simp only [Word.tiltFirst, Word.firstMass, Word.firstWeightedWeakPressure]
    split
    · rename_i hp
      let A := (1-p.val)*u.firstMass w0 w
      let B := p.val*v.firstMass w0 w
      have hp' : 0 < A+B := hp
      have ha : (A+B) * (1-B/(A+B)) = A := by field_simp [hp'.ne']
      have hb : (A+B) * (B/(A+B)) = B := by field_simp [hp'.ne']
      change (A+B) * ((1-B/(A+B))*(u.tiltFirst w0 w h0 hw).weakPressure a+
        (B/(A+B))*(v.tiltFirst w0 w h0 hw).weakPressure a) = _
      rw [mul_add, ← mul_assoc, ← mul_assoc, ha, hb, ← hu, ← hv]
      unfold A B
      ring
    · rename_i hp
      have hm := (Word.mix p u v).firstMass_nonneg h0 hw
      have hz : (Word.mix p u v).firstMass w0 w = 0 := le_antisymm (le_of_not_gt hp) hm
      change (Word.mix p u v).firstMass w0 w * (Word.stop : Word n).weakPressure a =
        (Word.mix p u v).firstWeightedWeakPressure a w
      rw [hz, zero_mul, Word.firstWeightedWeakPressure_zero a h0 hw _ hz]

theorem Word.weakPressure_first_partition {n : ℕ} (g c a : ℝ)
    (d : Fin n → Bool) (w : Word n) :
    w.firstWeightedWeakPressure a (fun j => if d j then 1-g else 1-c) +
      g*w.firstWeightedWeakPressure a (fun j => if d j then 1 else 0) +
      c*w.firstWeightedWeakPressure a (fun j => if d j then 0 else 1) = w.weakPressure a := by
  induction w with
  | stop => simp [Word.firstWeightedWeakPressure, Word.weakPressure]
  | emit i q ih =>
    cases e : d i <;> simp only [Word.firstWeightedWeakPressure,e, Bool.false_eq_true, Bool.true_eq,
      if_false,if_true] <;> ring
  | mix p u v hu hv =>
    simp only [Word.firstWeightedWeakPressure, Word.weakPressure]
    rw [← hu,← hv]
    ring

end OneExponent

namespace OneExponent
open Real

theorem Word.censor_sampler_weakPressure_step {n : ℕ} (x : ℝ) (q : Word n)
    (d : Fin n → Bool) (r : ℝ) (hr : 0 < r) (hs : 0 < 1-r)
    (hd : q.firstMass (1/2) (fun j => if d j then 1 else 0) = r)
    (b : ℝ) (_ht : 0 ≤ b) (ht₁ : b ≤ r) (ht₂ : b ≤ 1-r) :
    let a := b/r
    let c := b/(1-r)
    let hu : ∀ j, 0 ≤ (if d j then 1 else 0 : ℝ) := by intro j; split <;> norm_num
    let hv : ∀ j, 0 ≤ (if d j then 0 else 1 : ℝ) := by intro j; split <;> norm_num
    let hw : ∀ j, 0 ≤ (if d j then 1-a else 1-c) := by
      intro j; split
      · exact sub_nonneg.mpr ((div_le_one hr).mpr ht₁)
      · exact sub_nonneg.mpr ((div_le_one hs).mpr ht₂)
    let h0 : 0 ≤ 1-(a+c)/2 := by
      have h₁ := (div_le_one hr).mpr ht₁
      have h₂ := (div_le_one hs).mpr ht₂
      dsimp [a,c]; linarith
    let p := q.tiltFirst (1/2) (fun j => if d j then 1 else 0) (by norm_num) hu
    let m := q.tiltFirst (1/2) (fun j => if d j then 0 else 1) (by norm_num) hv
    let miss := q.tiltFirst (1-(a+c)/2) (fun j => if d j then 1-a else 1-c) h0 hw
    (1-2*b)*miss.weakPressure x +
      b*p.weakPressure x + b*m.weakPressure x = q.weakPressure x := by
  dsimp only
  have hmM := q.firstMass_direction_affine d 0 1
  have hmM : q.firstMass (1/2) (fun j => if d j then 0 else 1) = 1-r := by
    simpa only [zero_mul, one_mul, zero_add, hd] using hmM
  have hmMiss : q.firstMass (1-(b/r+b/(1-r))/2)
      (fun j => if d j then 1-b/r else 1-b/(1-r)) = 1-2*b := by
    rw [show 1-(b/r+b/(1-r))/2 = ((1-b/r)+(1-b/(1-r)))/2 by ring,
      Word.firstMass_direction_affine, hd, sub_mul, sub_mul,
      div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hs.ne']
    ring
  have hP := q.tiltFirst_weakPressure x
    (w := fun j => if d j then 1 else 0) (show (0:ℝ) ≤ 1/2 by norm_num)
    (fun j => by dsimp only; split <;> norm_num)
  have hM := q.tiltFirst_weakPressure x
    (w := fun j => if d j then 0 else 1) (show (0:ℝ) ≤ 1/2 by norm_num)
    (fun j => by dsimp only; split <;> norm_num)
  have hMiss := q.tiltFirst_weakPressure x
    (w := fun j => if d j then 1-b/r else 1-b/(1-r))
    (show 0 ≤ 1-(b/r+b/(1-r))/2 by
      linarith [(div_le_one hr).mpr ht₁,(div_le_one hs).mpr ht₂])
    (fun j => by dsimp only; split
                 · exact sub_nonneg.mpr ((div_le_one hr).mpr ht₁)
                 · exact sub_nonneg.mpr ((div_le_one hs).mpr ht₂))
  rw [hd] at hP
  rw [hmM] at hM
  rw [hmMiss] at hMiss
  rw [hMiss]
  have hpart := q.weakPressure_first_partition (b/r) (b/(1-r)) x d
  rw [← hP, ← hM, ← mul_assoc, div_mul_cancel₀ _ hr.ne',
    ← mul_assoc, div_mul_cancel₀ _ hs.ne'] at hpart
  exact hpart

theorem Word.weak_surv_le_twice_firstMass {n : ℕ} (P Q : Fin n → Prop)
    (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hp : ∀ j, P j → Q j → 1 ≤ v j) (q : Word n) (hQ : q.nextSatisfies Q) :
    surv P q ≤ 2*q.firstMass (1/2) v := by
  have hm := q.firstWeightedSurv_lower_on_next (c := (1/2:ℝ)) (w := v) le_rfl P Q
    (fun j hP hQ => (by norm_num : (1:ℝ)/2 ≤ 1).trans (hp j hP hQ)) hQ
  have hb := (q.firstWeightedSurv_bounds (by norm_num : (0:ℝ) ≤ 1/2) hv P).2
  linarith

end OneExponent

namespace OneExponent
open Real

set_option maxHeartbeats 3000000 in
/-- The concrete marked sampler captures the original weak pressure, before
the signed-counter overflow screen. -/
theorem Word.weakPressure_le_markPressure {n : ℕ} (a : ℝ) (ha : 1 ≤ a)
    (k : ℕ) (w : Word n) (hk : w.nodeDepth ≤ k) (hD : w.distinctNeighbors) :
    ((16:ℝ)^a)⁻¹ * w.weakPressure a ≤ (w.censorSampler k).markPressure a := by
  let c := ((16:ℝ)^a)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  change c * _ ≤ _
  induction k generalizing w with
  | zero =>
    cases w with
    | stop => simp [Word.weakPressure,Word.censorSampler,CensoredWord.markPressure]
    | emit i q => simp [Word.nodeDepth] at hk
    | mix p u v => simp [Word.nodeDepth] at hk
  | succ k ih =>
    cases w with
    | stop => simp [Word.weakPressure,Word.censorSampler,CensoredWord.markPressure]
    | mix p u v =>
      have hk' : max u.nodeDepth v.nodeDepth ≤ k := by
        change 1+max u.nodeDepth v.nodeDepth ≤ k+1 at hk
        omega
      have hU := ih u ((le_max_left _ _).trans hk') hD.1
      have hV := ih v ((le_max_right _ _).trans hk') hD.2
      have h := add_le_add (mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr p.property.2))
        (mul_le_mul_of_nonneg_left hV p.property.1)
      simp only [Word.censorSampler, Word.weakPressure, CensoredWord.markPressure]
      linarith
    | emit i q =>
      have hk' : q.nodeDepth ≤ k := by
        change 1+q.nodeDepth ≤ k+1 at hk
        omega
      obtain ⟨hNext,hDist⟩ := hD
      let d : Fin n → Bool := fun j => decide (i < j)
      let r := q.firstMass (1/2) (fun j => if d j then 1 else 0)
      simp only [Word.censorSampler]
      split
      · rename_i hh
        let b := min r (1-r)
        have hR : 0 < r := hh.1
        have hS : 0 < 1-r := hh.2
        have hB : 0 ≤ b := le_min hR.le hS.le
        have hbt : b ≤ r := min_le_left _ _
        have hbf : b ≤ 1-r := min_le_right _ _
        have h2b : 0 ≤ 1-2*b := by linarith
        let t := b/r
        let f := b/(1-r)
        have ht : t ≤ 1 := (div_le_one hR).mpr hbt
        have hf : f ≤ 1 := (div_le_one hS).mpr hbf
        let U := q.tiltFirst (1/2) (fun j => if d j then 1 else 0) (by norm_num)
          (fun j => by dsimp only; split <;> norm_num)
        let V := q.tiltFirst (1/2) (fun j => if d j then 0 else 1) (by norm_num)
          (fun j => by dsimp only; split <;> norm_num)
        let M := q.tiltFirst (1-(t+f)/2) (fun j => if d j then 1-t else 1-f)
          (by linarith) (fun j => by dsimp only; split; exact sub_nonneg.mpr ht; exact sub_nonneg.mpr hf)
        let Q := Word.mix halfPrice (V.censorSampler k).rawProjection (U.censorSampler k).rawProjection
        have hU := ih U ((Word.tiltFirst_depth_le _ _ _).trans hk')
          (Word.tiltFirst_distinctNeighbors _ _ _ hDist)
        have hV := ih V ((Word.tiltFirst_depth_le _ _ _).trans hk')
          (Word.tiltFirst_distinctNeighbors _ _ _ hDist)
        have hM := ih M ((Word.tiltFirst_depth_le _ _ _).trans hk')
          (Word.tiltFirst_distinctNeighbors _ _ _ hDist)
        have hstep : (1-2*b)*M.weakPressure a+b*U.weakPressure a+b*V.weakPressure a =
          q.weakPressure a := q.censor_sampler_weakPressure_step a d r hR hS rfl b hB hbt hbf
        have hbound :
            surv (i ≤ ·) q/(4*r) ≤ surv (i ≤ ·) Q ∧
            surv (· ≤ i) q/(4*(1-r)) ≤ surv (· ≤ i) Q := by
          have hval : q.firstMass (1/2) (fun j => if i < j then 1 else 0)=r := by simp [r,d]
          simpa only [Q,U,V,d,decide_eq_true_eq] using q.censor_fair_weak_bounds i k hk' hNext r hR hS hval
        have hlocal := balanced_mark_pressure hR hS (show r+(1-r)=1 by ring)
          (surv_bounds (i ≤ ·) q).1 (surv_bounds (· ≤ i) q).1 hbound.1 hbound.2 ha
        rw [Real.div_rpow (mul_nonneg (surv_bounds _ _).1 (surv_bounds _ _).1) (by norm_num)] at hlocal
        have hlocal' : c*(surv (i ≤ ·) q*surv (· ≤ i) q)^a ≤
            (2*b)*(surv (i ≤ ·) Q*surv (· ≤ i) Q)^a := by
          rw [mul_comm c]
          simpa only [div_eq_mul_inv] using hlocal
        have hT := add_le_add (mul_le_mul_of_nonneg_left hM h2b)
          (add_le_add (mul_le_mul_of_nonneg_left hU hB) (mul_le_mul_of_nonneg_left hV hB))
        simp only [Word.weakPressure, CensoredWord.markPressure]
        change c*((surv (i ≤ ·) q*surv (· ≤ i) q)^a+q.weakPressure a) ≤
          (1-2*b)*(M.censorSampler k).markPressure a+
          (2*b)*((surv (i ≤ ·) Q*surv (· ≤ i) Q)^a+
            ((V.censorSampler k).markPressure a+(U.censorSampler k).markPressure a)/2)
        nlinarith only [hT,hstep,hlocal',congrArg (fun x => c*x) hstep]
      · rename_i hh
        have hh' : ¬(0 < r ∧ 0 < 1-r) := hh
        have hR := q.firstMass_bounds (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1)
          (w := fun j => if d j then 1 else 0)
          (fun j => by dsimp only; split <;> norm_num)
          (fun j => by dsimp only; split <;> norm_num)
        have hR' : 0 ≤ r ∧ r ≤ 1 := hR
        have he : r=0 ∨ r=1 := by
          by_contra! h
          exact hh' ⟨lt_of_le_of_ne hR'.1 h.1.symm,
            sub_pos.mpr (lt_of_le_of_ne hR'.2 h.2)⟩
        have hz : surv (i ≤ ·) q*surv (· ≤ i) q = 0 := by
          rcases he with he | he
          · have hp := q.weak_surv_le_twice_firstMass (i ≤ ·) (· ≠ i)
              (fun j => if i < j then 1 else 0) (by intro j; dsimp only; split <;> norm_num)
              (fun j h₁ h₂ => by dsimp only; rw [if_pos (lt_of_le_of_ne h₁ h₂.symm)]) hNext
            have h0 : surv (i ≤ ·) q = 0 := by
              have he' : q.firstMass (1/2) (fun j => if i < j then 1 else 0) = r := by simp [r,d]
              rw [he',he,mul_zero] at hp
              exact le_antisymm hp (surv_bounds _ _).1
            rw [h0,zero_mul]
          · have hp := q.weak_surv_le_twice_firstMass (· ≤ i) (· ≠ i)
              (fun j => if i < j then 0 else 1) (by intro j; dsimp only; split <;> norm_num)
              (fun j h₁ _ => by dsimp only; rw [if_neg (not_lt.mpr h₁)]) hNext
            have hE := q.firstMass_direction_affine d 0 1
            simp only [zero_mul,one_mul,zero_add,d,decide_eq_true_eq] at hE
            have he' : q.firstMass (1/2) (fun j => if i < j then 1 else 0) = r := by simp [r,d]
            rw [hE,he',he,sub_self,mul_zero] at hp
            have h0 : surv (· ≤ i) q = 0 := le_antisymm hp (surv_bounds _ _).1
            rw [h0,mul_zero]
        simp only [Word.weakPressure,CensoredWord.markPressure,hz,Real.zero_rpow (by linarith : a≠0),zero_add]
        exact ih q hk' hDist

end OneExponent

namespace OneExponent
open Finset

theorem FairMarkTree.runChance_nonneg {ι : Type} [DecidableEq ι]
    (i : ι) (d : Bool) (w : FairMarkTree ι) (k : ℕ) :
    0 ≤ w.runChance i d k := by
  induction w generalizing k with
  | stop => cases k <;> simp [FairMarkTree.runChance]
  | reveal p u v hu hv =>
    cases k with
    | zero => simp [FairMarkTree.runChance]
    | succ k =>
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.property.2) (hu (k+1)))
        (mul_nonneg p.property.1 (hv (k+1)))
  | mark j u v hu hv =>
    cases k with
    | zero => simp [FairMarkTree.runChance]
    | succ k =>
      rw [FairMarkTree.runChance]
      split
      · cases d
        · exact div_nonneg (hu k) (by norm_num)
        · exact div_nonneg (hv k) (by norm_num)
      · exact div_nonneg (add_nonneg (hu (k+1)) (hv (k+1))) (by norm_num)

theorem FairMarkTree.runCharge_nonneg {ι : Type} [DecidableEq ι]
    (d : Bool) (k : ℕ) (w : FairMarkTree ι) : 0 ≤ w.runCharge d k := by
  induction w with
  | stop => rfl
  | reveal p u v hu hv =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.property.2) hu) (mul_nonneg p.property.1 hv)
  | mark j u v hu hv =>
    exact add_nonneg ((FairMarkTree.mark j u v).runChance_nonneg j d k)
      (div_nonneg (add_nonneg hu hv) (by norm_num))

/-- Unfinished run at a given rank; its remaining run length is charged
conditionally at the current revealed history. -/
def FairMarkTree.counterCredit {ι : Type} [DecidableEq ι]
    (w : FairMarkTree ι) (i : ι) (K : ℕ) (x : ℤ) : ℝ :=
  if x = 0 then 0 else w.runChance i (decide (0 < x)) (K-x.natAbs)

theorem FairMarkTree.counterCredit_nonneg {ι : Type} [DecidableEq ι]
    (w : FairMarkTree ι) (i : ι) (K : ℕ) (x : ℤ) : 0 ≤ w.counterCredit i K x := by
  by_cases hx : x=0
  · simp [FairMarkTree.counterCredit,hx]
  · simpa only [FairMarkTree.counterCredit,if_neg hx] using w.runChance_nonneg i (decide (0 < x)) (K-x.natAbs)

theorem FairMarkTree.counterCredit_le_one {ι : Type} [DecidableEq ι]
    (w : FairMarkTree ι) (i : ι) (K : ℕ) (x : ℤ) : w.counterCredit i K x ≤ 1 := by
  unfold FairMarkTree.counterCredit
  split
  · norm_num
  · exact (w.runChance_le i _ _).trans (pow_le_one₀ (by norm_num) (by norm_num))

theorem FairMarkTree.runChance_skipRank {ι : Type} [DecidableEq ι]
    (i j : ι) (h : j ≠ i) (d : Bool) (K : ℕ) (u v : FairMarkTree ι) :
    (FairMarkTree.mark j u v).runChance i d K =
      (u.runChance i d K+v.runChance i d K)/2 := by
  cases K <;> simp [FairMarkTree.runChance,h]

theorem FairMarkTree.counterCredit_skipRank {ι : Type} [DecidableEq ι]
    (i j : ι) (h : j ≠ i) (K : ℕ) (x : ℤ) (u v : FairMarkTree ι) :
    (FairMarkTree.mark j u v).counterCredit i K x =
      (u.counterCredit i K x+v.counterCredit i K x)/2 := by
  by_cases hx : x=0
  · simp [FairMarkTree.counterCredit,hx]
  · simp only [FairMarkTree.counterCredit,if_neg hx]
    exact FairMarkTree.runChance_skipRank i j h _ _ _ _

theorem FairMarkTree.counterCredit_reveal {ι : Type} [DecidableEq ι]
    (p : Price) (i : ι) (K : ℕ) (x : ℤ) (u v : FairMarkTree ι) :
    (FairMarkTree.reveal p u v).counterCredit i K x =
      (1-p.val)*u.counterCredit i K x+p.val*v.counterCredit i K x := by
  by_cases hx : x=0
  · simp [FairMarkTree.counterCredit,hx]
  · simp only [FairMarkTree.counterCredit,if_neg hx]
    cases K-x.natAbs with
    | zero => simp [FairMarkTree.runChance]
    | succ k => rfl

end OneExponent

namespace OneExponent

theorem FairMarkTree.runChance_at_mark {ι : Type} [DecidableEq ι]
    (j : ι) (K : ℕ) (hK : 0 < K) (u v : FairMarkTree ι) :
    (FairMarkTree.mark j u v).runChance j false K = u.counterCredit j K (-1) / 2 ∧
    (FairMarkTree.mark j u v).runChance j true K = v.counterCredit j K 1 / 2 := by
  cases K with
  | zero => omega
  | succ K => simp [FairMarkTree.runChance,FairMarkTree.counterCredit]

/-- Local charging identity/inequality: an unfinished run either continues,
or the sign change starts a fresh run. No assumption on the subtree's schedule. -/
theorem FairMarkTree.counterCredit_mark {ι : Type} [DecidableEq ι]
    (j : ι) (K : ℕ) (hK : 0 < K) (x : ℤ) (u v : FairMarkTree ι) :
    (u.counterCredit j K (markedRunStep x false) +
      v.counterCredit j K (markedRunStep x true))/2 ≤
    (FairMarkTree.mark j u v).counterCredit j K x +
      (FairMarkTree.mark j u v).runChance j false K +
      (FairMarkTree.mark j u v).runChance j true K := by
  let W := FairMarkTree.mark j u v
  change _ ≤ W.counterCredit j K x+W.runChance j false K+W.runChance j true K
  have hroot := FairMarkTree.runChance_at_mark j K hK u v
  have hf := W.runChance_nonneg j false K
  have ht := W.runChance_nonneg j true K
  by_cases h0 : x=0
  · subst x
    simp only [markedRunStep, Bool.false_eq_true, if_false, min_self, zero_sub, Bool.true_eq,
      if_true, max_self, zero_add, FairMarkTree.counterCredit, if_pos rfl]
    change _ ≤ W.runChance j false K+W.runChance j true K
    rw [hroot.1,hroot.2]
    ring_nf
    rfl
  by_cases hbig : K ≤ x.natAbs
  · have he : W.counterCredit j K x = 1 := by
      simp [FairMarkTree.counterCredit,h0,Nat.sub_eq_zero_of_le hbig,FairMarkTree.runChance]
    rw [he]
    linarith [u.counterCredit_le_one j K (markedRunStep x false),
      v.counterCredit_le_one j K (markedRunStep x true)]
  have hSmall : x.natAbs < K := lt_of_not_ge hbig
  have hlen : K-x.natAbs = (K-(x.natAbs+1))+1 := by omega
  by_cases hp : 0 < x
  · have hstepF : markedRunStep x false = -1 := by simp [markedRunStep,min_eq_right hp.le]
    have hstepT : markedRunStep x true = x+1 := by simp [markedRunStep,max_eq_left hp.le]
    have habs := Int.natAbs_add_of_nonneg hp.le (show (0:ℤ) ≤ 1 by decide)
    norm_num only [Int.natAbs_ofNat] at habs
    have hpos : 0 < x+1 := by omega
    have he : W.counterCredit j K x = v.counterCredit j K (x+1)/2 := by
      dsimp [W]
      rw [FairMarkTree.counterCredit, FairMarkTree.counterCredit, if_neg h0, if_neg hpos.ne',
        decide_eq_true hp, decide_eq_true hpos, habs, hlen, FairMarkTree.runChance]
      simp
    rw [hstepF,hstepT,he,hroot.1]
    linarith
  · have hn : x < 0 := lt_of_le_of_ne (le_of_not_gt hp) h0
    have hstepF : markedRunStep x false = x-1 := by simp [markedRunStep,min_eq_left hn.le]
    have hstepT : markedRunStep x true = 1 := by simp [markedRunStep,max_eq_right hn.le]
    have habs : (x-1).natAbs = x.natAbs+1 := by
      rw [sub_eq_add_neg,Int.natAbs_add_of_nonpos hn.le (by decide : (-1:ℤ) ≤ 0)]
      rfl
    have hneg : x-1 < 0 := by omega
    have he : W.counterCredit j K x = u.counterCredit j K (x-1)/2 := by
      dsimp [W]
      rw [FairMarkTree.counterCredit, FairMarkTree.counterCredit, if_neg h0, if_neg hneg.ne,
        decide_eq_false hp, decide_eq_false (not_lt.mpr hneg.le), habs, hlen, FairMarkTree.runChance]
      simp
    rw [hstepF,hstepT,he,hroot.2]
    linarith

end OneExponent

namespace OneExponent
open Finset Real

def FairMarkTree.totalCredit {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : FairMarkTree ι) (K : ℕ) (st : ι → ℤ) : ℝ :=
  ∑ j, q.counterCredit j K (st j)

theorem FairMarkTree.totalCredit_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : FairMarkTree ι) (K : ℕ) (st : ι → ℤ) : 0 ≤ q.totalCredit K st :=
  sum_nonneg (fun j _ => q.counterCredit_nonneg j K (st j))

theorem FairMarkTree.totalCredit_reveal {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Price) (K : ℕ) (st : ι → ℤ) (u v : FairMarkTree ι) :
    (FairMarkTree.reveal p u v).totalCredit K st =
      (1-p.val)*u.totalCredit K st+p.val*v.totalCredit K st := by
  unfold FairMarkTree.totalCredit
  simp_rw [FairMarkTree.counterCredit_reveal, sum_add_distrib, ← mul_sum]

theorem FairMarkTree.totalCredit_mark {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (K : ℕ) (hK : 0 < K) (st : ι → ℤ) (u v : FairMarkTree ι) :
    (u.totalCredit K (fun j => if j=i then markedRunStep (st j) false else st j)+
      v.totalCredit K (fun j => if j=i then markedRunStep (st j) true else st j))/2 ≤
    (FairMarkTree.mark i u v).totalCredit K st +
      (FairMarkTree.mark i u v).runChance i false K +
      (FairMarkTree.mark i u v).runChance i true K := by
  let W := FairMarkTree.mark i u v
  let E := W.runChance i false K + W.runChance i true K
  have hlocal (j : ι) :
      (u.counterCredit j K (if j=i then markedRunStep (st j) false else st j)+
       v.counterCredit j K (if j=i then markedRunStep (st j) true else st j))/2 ≤
      W.counterCredit j K (st j)+(if j=i then E else 0) := by
    by_cases h : j=i
    · subst j
      simp only [if_pos rfl]
      dsimp [W,E]
      exact (FairMarkTree.counterCredit_mark i K hK (st i) u v).trans_eq (by ring)
    · simp only [if_neg h,add_zero]
      exact le_of_eq (FairMarkTree.counterCredit_skipRank j i (Ne.symm h) K (st j) u v).symm
  have h := sum_le_sum (s := univ) (fun j _ => hlocal j)
  simp only [sum_div, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at h
  dsimp only [FairMarkTree.totalCredit, W, E] at h ⊢
  rw [← sum_add_distrib]
  simpa only [sum_div, add_assoc] using h

theorem FairMarkTree.totalCredit_ge_one_on_overflow {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (st : ι → ℤ) (w : FairMarkTree ι) (i : ι) (h : (K:ℤ) < |st i|) :
    1 ≤ w.totalCredit K st := by
  have hx : st i ≠ 0 := by
    intro hx
    rw [hx,abs_zero] at h
    exact (not_lt_of_ge (Int.natCast_nonneg K)) h
  have hab : (K:ℤ) < (st i).natAbs := by simpa only [Int.natCast_natAbs] using h
  have hnat : K ≤ (st i).natAbs := Nat.le_of_lt (by exact_mod_cast hab)
  have he : w.counterCredit i K (st i) = 1 := by
    simp [FairMarkTree.counterCredit,hx,Nat.sub_eq_zero_of_le hnat,FairMarkTree.runChance]
  rw [← he]
  exact single_le_sum (fun j _ => w.counterCredit_nonneg j K (st j)) (mem_univ i)

/-- The real stopping probability is bounded by the already opened runs'
conditional credits plus the expected newly opened run-start charges. -/
theorem CensoredWord.overflowChance_le_credit {n : ℕ} (K : ℕ) (hK : 0 < K)
    (w : CensoredWord n) (st : Fin n → ℤ) :
    w.overflowChance K st ≤ w.fairTree.totalCredit K st +
      w.fairTree.runCharge false K + w.fairTree.runCharge true K := by
  induction w generalizing st with
  | stop =>
    simp only [CensoredWord.overflowChance,CensoredWord.fairTree,FairMarkTree.runCharge,add_zero]
    exact FairMarkTree.totalCredit_nonneg _ _ _
  | skip i w hw => exact hw st
  | reveal p u v hu hv =>
    have h := add_le_add (mul_le_mul_of_nonneg_left (hu st) (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (hv st) p.property.1)
    simp only [CensoredWord.overflowChance,CensoredWord.fairTree,
      FairMarkTree.totalCredit_reveal,FairMarkTree.runCharge]
    linarith
  | mark i u v hu hv =>
    let U := u.fairTree
    let V := v.fairTree
    let W := FairMarkTree.mark i U V
    by_cases hc : |st i| ≤ (K:ℤ)
    · let stU := fun j => if j=i then markedRunStep (st j) false else st j
      let stV := fun j => if j=i then markedRunStep (st j) true else st j
      have h₁ := hu stU
      have h₂ := hv stV
      have h₃ := FairMarkTree.totalCredit_mark i K hK st U V
      simp only [CensoredWord.overflowChance, if_pos hc,CensoredWord.fairTree,FairMarkTree.runCharge]
      change (u.overflowChance K stU+v.overflowChance K stV)/2 ≤ _
      linarith
    · have h := W.totalCredit_ge_one_on_overflow K st i (lt_of_not_ge hc)
      have h₁ := W.runCharge_nonneg false K
      have h₂ := W.runCharge_nonneg true K
      simp only [CensoredWord.overflowChance, if_neg hc,CensoredWord.fairTree]
      change 1 ≤ W.totalCredit K st+W.runCharge false K+W.runCharge true K
      linarith

theorem CensoredWord.overflowChance_zeroStart {n : ℕ} (K : ℕ) (hK : 0 < K)
    (w : CensoredWord n) :
    w.overflowChance K (fun _ => 0) ≤
      w.fairTree.runCharge false K+w.fairTree.runCharge true K := by
  have h := w.overflowChance_le_credit K hK (fun _ => 0)
  simpa [FairMarkTree.totalCredit,FairMarkTree.counterCredit] using h

end OneExponent

namespace OneExponent
open Real

/-- Appendix B U1 with a uniform additive constant inside the factor 16^a.
The actual sampler is defined above and neither the pressure nor overflow
estimates are hypotheses. This does not establish U2–U4. -/
theorem weak_pressure_censoring_u1 {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (m : ℕ) (q : Word n) (hLen : q.pathLength ≤ m) (hDist : q.distinctNeighbors) :
    ((16:ℝ)^(1+s/2))⁻¹ * q.weakPressure (1+s/2) ≤
      D s (n*(2*overflowDepth m+1)) + 1 := by
  let K := overflowDepth m
  let W := q.fullCensorSampler
  have hK : 0 < K := by unfold K overflowDepth; omega
  have ha : 1 ≤ 1+s/2 := by linarith
  have h₁ := q.weakPressure_le_markPressure (1+s/2) ha q.nodeDepth le_rfl hDist
  have hDepth := (q.censorSampler_markDepth_le q.nodeDepth).trans hLen
  have h₂ := W.markPressure_le_lift_add_overflow s hs K m (q.fullCensorSampler_directional hDist)
    hDepth (fun _ => 0)
  have h₃ := W.overflowChance_zeroStart K hK
  have h₄ := q.censorSampler_runCharge_budget q.nodeDepth m hLen
  have h₅ := (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg m)).trans
    ((by rw [add_comm]; exact h₄) :
      (m:ℝ)*(W.fairTree.runCharge false K+W.fairTree.runCharge true K) ≤ 1)
  have h₆ := Z_le_D (s := s) (by linarith) (W.lift K (fun _ => 0))
  exact h₁.trans (h₂.trans (add_le_add h₆ h₅))

theorem weak_pressure_censoring_u1_of_pass {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hp : Pass s) (hn : 2 ≤ n) (m : ℕ) (q : Word n) (hLen : q.pathLength ≤ m)
    (hDist : q.distinctNeighbors) :
    q.weakPressure (1+s/2) ≤ (16:ℝ)^(1+s/2) *
      ((((n*(2*overflowDepth m+1):ℕ):ℝ)^s)+1) := by
  let N := n*(2*overflowDepth m+1)
  have hN : 2 ≤ N := hn.trans (by dsimp [N]; nlinarith)
  have h := (weak_pressure_censoring_u1 hs m q hLen hDist).trans (add_le_add_right (hp N hN) 1)
  have hpos : 0 < (16:ℝ)^(1+s/2) := by positivity
  rw [← div_eq_inv_mul, div_le_iff₀ hpos] at h
  simpa [N,mul_comm] using h
end OneExponent

namespace OneExponent
open Finset

section DecoratedMinimax

variable {T H A Y : Type} [Fintype T] [Fintype H] [Fintype Y]
variable (history : T → Y → H) (legal : T → H → A → Prop)

/-- A policy uses only the request history, not the hidden coupon or future
word. Choices at impossible histories can be arbitrary legal labels. -/
abbrev CouponPolicy := ∀ t h, {a : A // legal t h a}

def couponCellPay (μ : Law Y) (pay : T → Y → A → ℝ) (t : T) (h : H)
    [DecidableEq H] (a : A) : ℝ :=
  ∑ y ∈ univ.filter (fun y => history t y = h), μ.prob y * pay t y a

def couponPolicyPay (pay : T → Y → A → ℝ) (π : CouponPolicy legal) (y : Y) : ℝ :=
  ∑ t, pay t y (π t (history t y)).val

theorem coupon_policy_pay_reassemble [DecidableEq H] (μ : Law Y) (pay : T → Y → A → ℝ)
    (π : CouponPolicy legal) :
    μ.ev (couponPolicyPay history legal pay π) =
      ∑ t, ∑ h, couponCellPay history μ pay t h (π t h).val := by
  unfold Law.ev couponPolicyPay couponCellPay
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_fiberwise univ (history t) (fun y => μ.prob y * pay t y (π t (history t y)).val)]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro y hy
  rw [(mem_filter.mp hy).2]

/-- The finite decorated-law minimax bridge. The witness is a lottery over
legal history policies; its marginals are a fractional request policy. -/
theorem coupon_request_minimax [Fintype A] [DecidableEq H]
    (nonempty : ∀ t h, Nonempty {a : A // legal t h a})
    (pay : T → Y → A → ℝ) {b b' : ℝ} (hbb : b < b')
    (hprior : ∀ μ : Law Y, ∃ π : CouponPolicy legal,
      ∑ t, ∑ h, couponCellPay history μ pay t h (π t h).val ≤ b) :
    ∃ Q : Lottery (CouponPolicy legal), ∀ y,
      Q.avg (fun π => couponPolicyPay history legal pay π y) < b' := by
  classical
  letI : Nonempty (CouponPolicy legal) := ⟨fun t h => Classical.choice (nonempty t h)⟩
  apply finite_minimax (couponPolicyPay history legal pay) hbb
  intro μ c hc
  obtain ⟨π,hπ⟩ := hprior μ
  exact (hc π).trans ((coupon_policy_pay_reassemble history legal μ pay π).trans_le hπ)

end DecoratedMinimax

/-- The coupon feasibility inequality at the finer failed cell. -/
theorem finer_coupon_forced {R h γ p v : ℝ} (hh : 0 < h) (hγ : 0 < γ)
    (hv : v < R/h) (hprice : R ≤ (h/2)*v + γ*p/(h/2)) :
    R*h/(4*γ) ≤ p := by
  have hp := (lt_div_iff₀ hh).1 hv
  have hh₂ : 0 < h/2 := by positivity
  have hmain : R/2 ≤ γ*p/(h/2) := by linarith
  have hmain := (le_div_iff₀ hh₂).1 hmain
  rw [div_le_iff₀ (show 0 < 4*γ by positivity)]
  nlinarith

/-- Mod-eight parent separation holds for every choice of the two finer
half-cells, not only for centers or equal half-offsets. -/
theorem finer_cells_strictly_ordered {a b u v : ℤ}
    (hab : a < b) (hcolor : a%8=b%8)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    2*a+u+3 < 2*b+v := by
  have h := (modulo_eight_separation hcolor hab.ne).1
  rw [abs_of_nonpos (by omega : a-b ≤ 0)] at h
  omega

end OneExponent

namespace OneExponent
open Finset

/-- A finite signed cell label, including its level. -/
abbrev DyadicCouponLabel (depth : ℕ) := Σ l : Fin (depth+1), Fin (2^l.val) × Bool

/-- Fully decorated input with at most one actual coupon per signed cell. -/
structure DecoratedCouponWord (T depth : ℕ) where
  request : Fin T → Fin (2^depth)
  coupon : Fin T → Option (DyadicCouponLabel depth)
  coupon_unique : ∀ i j l, coupon i = some l → coupon j = some l → i=j

def dyadicCell {depth : ℕ} (l : Fin (depth+1)) (x : Fin (2^depth)) : Fin (2^l.val) :=
  ⟨x.val / 2^(depth-l.val), by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    rw [← Nat.pow_add]
    have h : l.val + (depth-l.val) = depth := by have := l.isLt; omega
    rw [h]
    exact x.isLt⟩

theorem dyadicCell_next_parent {depth : ℕ} (l : Fin (depth+1)) (h : l.val < depth)
    (x : Fin (2^depth)) :
    (dyadicCell ⟨l.val+1, by omega⟩ x).val / 2 = (dyadicCell l x).val := by
  change x.val / 2^(depth-(l.val+1)) / 2 = x.val/2^(depth-l.val)
  rw [Nat.div_div_eq_div_mul]
  have H : depth-l.val = depth-(l.val+1)+1 := by omega
  rw [H, pow_succ]

theorem dyadicCell_fine_index {depth : ℕ} (l : Fin (depth+1)) (h : l.val < depth)
    (x : Fin (2^depth)) :
    ∃ δ : ℤ, 0 ≤ δ ∧ δ ≤ 1 ∧
      ((dyadicCell ⟨l.val+1, by omega⟩ x).val:ℤ) = 2*(dyadicCell l x).val+δ := by
  let y := (dyadicCell ⟨l.val+1, by omega⟩ x).val
  have he := dyadicCell_next_parent l h x
  change y/2 = (dyadicCell l x).val at he
  refine ⟨(y%2:ℕ), by positivity, ?_, ?_⟩
  · exact_mod_cast (show y%2 ≤ 1 by omega)
  · exact_mod_cast (show y = 2*(dyadicCell l x).val+y%2 by omega)

def DecoratedCouponWord.legalAt {T depth : ℕ} (w : DecoratedCouponWord T depth)
    (t : Fin T) (l : DyadicCouponLabel depth) : Prop :=
  l.2.1 = dyadicCell l.1 (w.request t)

def DecoratedCouponWord.directionSurvives {T depth : ℕ} (w : DecoratedCouponWord T depth)
    (t : Fin T) (l : DyadicCouponLabel depth) : Prop :=
  ∀ j, t < j →
    if l.2.2 then (l.2.1.val:ℤ) - 3 ≤ (dyadicCell l.1 (w.request j)).val
    else ((dyadicCell l.1 (w.request j)).val:ℤ) ≤ l.2.1.val + 3

noncomputable def DecoratedCouponWord.payAt {T depth : ℕ} (w : DecoratedCouponWord T depth)
    (γ : ℝ) (t : Fin T) (l : DyadicCouponLabel depth) : ℝ := by
  classical
  let h := ((2:ℝ)^l.1.val)⁻¹
  exact (if w.directionSurvives t l then h else 0) +
    (if w.coupon t = some l then γ/h else 0)

theorem dyadic_finer_survival_obstruction {T depth : ℕ}
    (w : DecoratedCouponWord T depth) (t j : Fin T) (ht : t < j)
    (l : Fin (depth+1)) (hl : l.val < depth)
    (hord : (dyadicCell l (w.request t)).val < (dyadicCell l (w.request j)).val)
    (hcolor : ((dyadicCell l (w.request t)).val:ℤ)%8 =
      ((dyadicCell l (w.request j)).val:ℤ)%8) :
    ¬ w.directionSurvives t ⟨⟨l.val+1,by omega⟩,
        dyadicCell ⟨l.val+1,by omega⟩ (w.request t), false⟩ := by
  intro hs
  have h := hs j ht
  simp only [Bool.false_eq_true,if_false] at h
  have ⟨u,hu₁,hu₂,hu⟩ := dyadicCell_fine_index l hl (w.request t)
  have ⟨v,hv₁,hv₂,hv⟩ := dyadicCell_fine_index l hl (w.request j)
  rw [hu,hv] at h
  have hh := finer_cells_strictly_ordered (by exact_mod_cast hord) hcolor ⟨hu₁,hu₂⟩ ⟨hv₁,hv₂⟩
  omega

/-- Stop at the first revealed prefix with posterior mean at least cut.
The result tracks probability and terminal weighted value of the hit, not
just a Markov inequality on the unconditional mean. -/
def Lottery.firstCrossing (cut : ℝ) (Q : Lottery ℝ) : ℝ × ℝ :=
  if cut ≤ Q.avg id then (1,Q.avg id)
  else match Q with
    | .pure _ => (0,0)
    | .mix p u v =>
      ((1-p.val)*(u.firstCrossing cut).1+p.val*(v.firstCrossing cut).1,
        (1-p.val)*(u.firstCrossing cut).2+p.val*(v.firstCrossing cut).2)

theorem Lottery.firstCrossing_budget (cut : ℝ) (Q : Lottery ℝ) :
    cut*(Q.firstCrossing cut).1 ≤ (Q.firstCrossing cut).2 := by
  induction Q with
  | pure x => by_cases h : cut ≤ x <;> simp [Lottery.firstCrossing,Lottery.avg,h]
  | mix p u v hu hv =>
    rw [Lottery.firstCrossing]
    split
    · simpa
    · simp only
      have h := add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr p.property.2))
        (mul_le_mul_of_nonneg_left hv p.property.1)
      linarith

end OneExponent

namespace OneExponent
open Finset

/-- Only the two half-cells and two signs can spend coupons in a fixed
parent run. The premise is uniqueness of the actual decorated coupon,
not uniqueness of candidate locations or histories. -/
theorem decorated_parent_coupon_limit {T depth : ℕ} (w : DecoratedCouponWord T depth)
    (S : Finset (Fin T)) (l : Fin (depth+1)) (parent : ℕ)
    (C : Fin T → DyadicCouponLabel depth)
    (hC : ∀ t ∈ S, w.coupon t = some (C t))
    (hL : ∀ t ∈ S, (C t).1 = l)
    (hP : ∀ t ∈ S, (C t).2.1.val/2 = parent) :
    S.card ≤ 4 := by
  let f : (↑S : Type) → Fin 2 × Bool := fun t =>
    (⟨(C t.val).2.1.val%2, Nat.mod_lt _ (by decide)⟩,(C t.val).2.2)
  have hf : Function.Injective f := by
    intro x y hxy
    have h₁ : (C x.val).2.1.val%2 = (C y.val).2.1.val%2 :=
      congrArg (fun p : Fin 2 × Bool => p.1.val) hxy
    have h₂ : (C x.val).2.2 = (C y.val).2.2 := congrArg Prod.snd hxy
    have h₃ : (C x.val).2.1.val = (C y.val).2.1.val := by
      have hx := hP x x.property
      have hy := hP y y.property
      omega
    have he : C x.val = C y.val := by
      cases ha : C x.val with
      | mk a A =>
        cases hb : C y.val with
        | mk b B =>
          have hi := (hL x x.property).trans (hL y y.property).symm
          rw [ha,hb] at h₃ h₂ hi
          change a=b at hi
          subst b
          have heA : A.1 = B.1 := Fin.ext h₃
          exact congrArg (Sigma.mk a) (Prod.ext heA h₂)
    apply Subtype.ext
    exact w.coupon_unique x y (C x) (hC x x.property) (by rw [he]; exact hC y y.property)
  have h := Fintype.card_le_of_injective f hf
  simpa using h

/-- Four-coupon bound specialized to actual legal labels at a common parent. -/
theorem decorated_run_finer_limit {T depth : ℕ} (w : DecoratedCouponWord T depth)
    (S : Finset (Fin T)) (l : Fin (depth+1)) (hl : l.val < depth) (parent : ℕ)
    (C : Fin T → DyadicCouponLabel depth)
    (hC : ∀ t ∈ S, w.coupon t = some (C t))
    (hL : ∀ t ∈ S, (C t).1 = ⟨l.val+1,by omega⟩)
    (hLeg : ∀ t ∈ S, w.legalAt t (C t))
    (hP : ∀ t ∈ S, (dyadicCell l (w.request t)).val = parent) :
    S.card ≤ 4 := by
  apply decorated_parent_coupon_limit w S _ parent C hC hL
  intro t ht
  have h := congrArg Fin.val (hLeg t ht)
  rw [h, hL t ht, dyadicCell_next_parent l hl, hP t ht]

end OneExponent

namespace OneExponent
open Finset Real

/-- Conditional coupon implication. Only the price coefficient is predictable;
the coupon can use the complete decorated continuation and need not be
independent of any later request. -/
theorem conditional_coupon_weighted {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (μ : Law Y) (hist : Y → H) (R : H → ℝ) (coupon : Y → ℝ)
    {s k : ℝ} (hs : 0 ≤ s) (hR : ∀ h, 0 ≤ R h)
    (hPay : ∀ h,
      ∑ y ∈ univ.filter (fun y => hist y=h), μ.prob y * R h ≤
        k * ∑ y ∈ univ.filter (fun y => hist y=h), μ.prob y * coupon y) :
    μ.ev (fun y => (R (hist y))^(2+s)) ≤
      k * μ.ev (fun y => (R (hist y))^(1+s)*coupon y) := by
  change (∑ y, μ.prob y*(R (hist y))^(2+s)) ≤ k*∑ y, μ.prob y*((R (hist y))^(1+s)*coupon y)
  rw [← sum_fiberwise univ hist (fun y => μ.prob y*(R (hist y))^(2+s)),
    ← sum_fiberwise univ hist (fun y => μ.prob y*((R (hist y))^(1+s)*coupon y)), mul_sum]
  apply sum_le_sum
  intro h _
  let S := univ.filter (fun y => hist y=h)
  change ∑ y ∈ S, μ.prob y*(R (hist y))^(2+s) ≤
    k*∑ y ∈ S, μ.prob y*((R (hist y))^(1+s)*coupon y)
  have hL : (∑ y ∈ S, μ.prob y*(R (hist y))^(2+s)) =
      (R h)^(1+s)*∑ y ∈ S, μ.prob y*R h := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y hy
    have he := (mem_filter.mp hy).2
    rw [he, show (2+s:ℝ) = 1+(1+s) by ring, Real.rpow_add' (hR h) (by linarith),
      Real.rpow_one]
    ring
  have hB : (∑ y ∈ S, μ.prob y*((R (hist y))^(1+s)*coupon y)) =
      (R h)^(1+s)*∑ y ∈ S, μ.prob y*coupon y := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
    ring
  rw [hL,hB, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hPay h) (rpow_nonneg (hR h) _)

/-- U2's conditional charge summed across all fixed chronological candidate
slots of a run. Run membership may be encoded at the current history by
zero cost; the coupon indicators are terminal data. -/
theorem conditional_run_coupon_charge {J Y H : Type} [Fintype J] [Fintype Y]
    [Fintype H] [DecidableEq H] (μ : Law Y) (hist : J → Y → H)
    (R : J → H → ℝ) (coupon : J → Y → ℝ) (M E : Y → ℝ)
    {s k : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ k) (hR : ∀ t h, 0 ≤ R t h)
    (hM : ∀ y, 0 ≤ M y) (hC : ∀ t y, 0 ≤ coupon t y)
    (hUpper : ∀ t y, R t (hist t y) ≤ M y)
    (hBud : ∀ y, ∑ t, coupon t y ≤ E y)
    (hPay : ∀ t h,
      ∑ y ∈ univ.filter (fun y => hist t y=h), μ.prob y * R t h ≤
        k * ∑ y ∈ univ.filter (fun y => hist t y=h), μ.prob y * coupon t y) :
    μ.ev (fun y => ∑ t, (R t (hist t y))^(2+s)) ≤
      k * μ.ev (fun y => (M y)^(1+s)*E y) := by
  have houter (F : J → Y → ℝ) : μ.ev (fun y => ∑ t, F t y) = ∑ t, μ.ev (F t) := by
    unfold Law.ev
    simp_rw [mul_sum]
    exact sum_comm
  rw [houter]
  calc
    _ ≤ ∑ t, k * μ.ev (fun y => (R t (hist t y))^(1+s)*coupon t y) :=
      sum_le_sum fun t _ => conditional_coupon_weighted μ (hist t) (R t) (coupon t) hs (hR t) (hPay t)
    _ ≤ _ := by
      rw [← mul_sum, ← houter]
      apply mul_le_mul_of_nonneg_left _ hk
      apply ev_mono
      intro y
      calc
        _ ≤ ∑ t, (M y)^(1+s)*coupon t y :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hR t _) (hUpper t y) (by linarith)) (hC t y)
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hBud y) (rpow_nonneg (hM y) _)

end OneExponent

namespace OneExponent

/-- Retain the first arrival of each consecutive run, retaining all revealed
branching signals, including signals while the same rank is recurring. -/
def Word.compressRuns {n : ℕ} (p : Option (Fin n)) : Word n → Word n
  | .stop => .stop
  | .emit i q => if p = some i then q.compressRuns p
      else .emit i (q.compressRuns (some i))
  | .mix w u v => .mix w (u.compressRuns p) (v.compressRuns p)

theorem Word.compressRuns_next {n : ℕ} (p : Option (Fin n)) (w : Word n) :
    (w.compressRuns p).nextSatisfies (fun j => p ≠ some j) := by
  induction w generalizing p with
  | stop => trivial
  | emit i q ih =>
    simp only [Word.compressRuns]
    split
    · exact ih p
    · assumption
  | mix r u v hu hv =>
    exact ⟨fun _ => hu p, fun _ => hv p⟩

theorem Word.compressRuns_distinct {n : ℕ} (p : Option (Fin n)) (w : Word n) :
    (w.compressRuns p).distinctNeighbors := by
  induction w generalizing p with
  | stop => trivial
  | emit i q ih =>
    simp only [Word.compressRuns]
    split
    · exact ih p
    · refine ⟨?_,ih (some i)⟩
      have h := q.compressRuns_next (some i)
      have hf : (fun j : Fin n => some i ≠ some j) = (· ≠ i) := by
        funext j
        simp [ne_comm]
      rwa [hf] at h
  | mix r u v hu hv =>
    exact ⟨hu p,hv p⟩

theorem Word.compressRuns_pathLength {n : ℕ} (p : Option (Fin n)) (w : Word n) :
    (w.compressRuns p).pathLength ≤ w.pathLength := by
  induction w generalizing p with
  | stop => rfl
  | emit i q ih =>
    simp only [Word.compressRuns,Word.pathLength]
    split
    · exact (ih p).trans (by omega)
    · exact Nat.add_le_add_left (ih (some i)) 1
  | mix r u v hu hv => exact max_le_max (hu p) (hv p)

theorem Word.compressRuns_preserve_surv {n : ℕ} (P : Fin n → Prop)
    (p : Option (Fin n)) (w : Word n) : surv P w ≤ surv P (w.compressRuns p) := by
  classical
  induction w generalizing p with
  | stop => rfl
  | emit i q ih =>
    by_cases hp : p=some i
    · rw [Word.compressRuns,if_pos hp,surv]
      by_cases h : P i
      · simpa only [if_pos h] using ih p
      · rw [if_neg h]
        exact (surv_bounds _ _).1
    · rw [Word.compressRuns,if_neg hp,surv,surv]
      by_cases h : P i
      · simpa only [if_pos h] using ih (some i)
      · simp only [if_neg h,le_refl]
  | mix r u v hu hv =>
    exact add_le_add (mul_le_mul_of_nonneg_left (hu p) (sub_nonneg.mpr r.property.2))
      (mul_le_mul_of_nonneg_left (hv p) r.property.1)

/-- Thus the checked U1 accepts the actual bounded run-compressed word. -/
theorem compressed_run_pressure_of_pass {n : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hp : Pass s) (hn : 2 ≤ n) (m : ℕ) (q : Word n) (hLen : q.pathLength ≤ m) :
    (q.compressRuns none).weakPressure (1+s/2) ≤ (16:ℝ)^(1+s/2) *
      ((((n*(2*overflowDepth m+1):ℕ):ℝ)^s)+1) :=
  weak_pressure_censoring_u1_of_pass hs hp hn m _
    ((q.compressRuns_pathLength none).trans hLen) (q.compressRuns_distinct none)

end OneExponent

namespace OneExponent
open Finset Real

/-- Exact finite weighted Hölder, including zero weights. This sums over
time and a probability space at once, so T—not the number of histories—
appears in U4. -/
theorem weighted_coupon_holder {ι : Type} (S : Finset ι) (w x : ι → ℝ)
    {p : ℝ} (hp : 1 < p) (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, 0 ≤ x i) :
    ∑ i ∈ S, w i*x i ≤ (∑ i ∈ S, w i)^(1-p⁻¹) * (∑ i ∈ S, w i*(x i)^p)^p⁻¹ := by
  let q := Real.conjExponent p
  have hPQ : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let A := fun i => (w i)^p⁻¹ * x i
  let B := fun i => (w i)^q⁻¹
  have nonnegA (i : ι) (hi : i ∈ S) : 0 ≤ A i := mul_nonneg (Real.rpow_nonneg (hw i hi) _) (hx i hi)
  have nonnegB (i : ι) (hi : i ∈ S) : 0 ≤ B i := Real.rpow_nonneg (hw i hi) _
  have h₁ : ∑ i ∈ S, A i*B i = ∑ i ∈ S, w i*x i := by
    apply sum_congr rfl
    intro i hi
    dsimp [A,B]
    rw [mul_right_comm, ← Real.rpow_add_of_nonneg (hw i hi) (inv_nonneg.mpr hPQ.pos.le) (inv_nonneg.mpr hPQ.symm.pos.le),
      hPQ.inv_add_inv_eq_one, Real.rpow_one]
  have h₂ : ∑ i ∈ S, |A i|^p = ∑ i ∈ S, w i*(x i)^p := by
    apply sum_congr rfl
    intro i hi
    rw [abs_of_nonneg (nonnegA i hi)]
    dsimp [A]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i hi) _) (hx i hi), Real.rpow_inv_rpow (hw i hi) hPQ.pos.ne']
  have h₃ : ∑ i ∈ S, |B i|^q = ∑ i ∈ S, w i := by
    apply sum_congr rfl
    intro i hi
    rw [abs_of_nonneg (nonnegB i hi)]
    dsimp [B]
    rw [Real.rpow_inv_rpow (hw i hi) hPQ.symm.pos.ne']
  have hh := Real.inner_le_Lp_mul_Lq S A B hPQ
  rw [h₁,h₂,h₃,one_div,one_div,← hPQ.one_sub_inv, mul_comm] at hh
  exact hh

theorem coupon_u4_moment_to_sum {T Y : Type} [Fintype T] [Fintype Y]
    (μ : Law Y) (R : T → Y → ℝ) {s B : ℝ} (hs : 0 ≤ s) (_hB : 0 ≤ B)
    (hn : ∀ t y, 0 ≤ R t y) (hb : μ.ev (fun y => ∑ t, (R t y)^(2+s)) ≤ B) :
    μ.ev (fun y => ∑ t, R t y) ≤ (Fintype.card T:ℝ)^g_of_s_real s * B^(1/(2+s)) := by
  let p := 2+s
  have hp : 1 < p := by dsimp [p]; linarith
  have hm := weighted_coupon_holder (univ : Finset (Y × T))
    (fun z => μ.prob z.1) (fun z => R z.2 z.1) hp
    (fun z _ => μ.nonneg z.1) (fun z _ => hn z.2 z.1)
  have hsExp : 1-p⁻¹ = g_of_s_real s := by
    dsimp [p,g_of_s_real]
    field_simp [show 2+s ≠ 0 by linarith]
    ring
  rw [hsExp] at hm
  simp only [Fintype.sum_prod_type, ← mul_sum, Law.ev, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, μ.total, one_mul,mul_one] at hm
  refine hm.trans ?_
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by positivity) _)
  rw [one_div]
  exact Real.rpow_le_rpow (sum_nonneg (fun y _ => mul_nonneg (μ.nonneg y)
    (sum_nonneg (fun t _ => Real.rpow_nonneg (hn t y) _)))) hb (by positivity)

end OneExponent

namespace OneExponent
open Real Set MeasureTheory intervalIntegral

/-- Finite Hardy tail cell: the decreasing negative power is integrated
exactly; each interval has its own capacity, not an equal-weight surrogate. -/
theorem hardy_tail_interval {p x y : ℝ} (hp : 1 < p) (hx : 0 < x) (hxy : x ≤ y) :
    (y-x)*y^(-p) ≤ (x^(1-p)-y^(1-p))/(p-1) := by
  have hy := hx.trans_le hxy
  have hf : ContinuousOn (fun z : ℝ => z ^ (-p)) (uIcc x y) := by
    apply continuousOn_of_forall_continuousAt
    intro z hz
    have hz0 : 0 < z := by
      rw [uIcc_of_le hxy] at hz
      exact hx.trans_le hz.1
    exact (continuousAt_id.rpow_const (Or.inl hz0.ne'))
  have h := intervalIntegral.integral_mono_on (μ := volume) hxy
    (_root_.intervalIntegrable_const (c := y^(-p))) hf.intervalIntegrable
    (fun z hz => Real.rpow_le_rpow_of_nonpos (hx.trans_le hz.1) hz.2 (by linarith))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [uIcc_of_le hxy]
    exact fun h => (not_le_of_gt hx) h.1⟩ : -1 < -p ∨ -p ≠ -1 ∧ (0:ℝ) ∉ (uIcc x y))] at h
  convert h using 1
  rw [show -p+1=1-p by ring]
  field_simp [show p-1 ≠ 0 by linarith, show 1-p ≠ 0 by linarith]
  ring

/-- Bounded increment of the positive power, including a zero start. -/
theorem hardy_rpow_increment {p x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y^p-x^p ≤ p*(y-x)*y^(p-1) := by
  have hy := hx.trans hxy
  have hf : ContinuousOn (fun z : ℝ => z^(p-1)) (uIcc x y) :=
    (continuous_rpow_const (by linarith : 0 ≤ p-1)).continuousOn
  have h := intervalIntegral.integral_mono_on (μ := volume) hxy hf.intervalIntegrable
    (_root_.intervalIntegrable_const (c := y^(p-1)))
    (fun z hz => Real.rpow_le_rpow (hx.trans hz.1) hz.2 (by linarith))
  rw [intervalIntegral.integral_const, smul_eq_mul, integral_rpow (Or.inl (by linarith : -1 < p-1))] at h
  rw [show p-1+1=p by ring] at h
  have hh := (div_le_iff₀ (show 0 < p by linarith)).mp h
  linarith
end OneExponent

namespace OneExponent
open Real

/-- Exact finite telescoping Hardy increment. Cumulative raw mass x and
cumulative signal A precede a new bin with mass w and value f. -/
theorem hardy_weighted_step_core {p x A w f : ℝ} (hp : 1 < p) (hx : 0 ≤ x)
    (hA : 0 ≤ A) (hw : 0 < w) (hf : 0 ≤ f) (hzero : x=0 → A=0) :
    let y := x+w
    let B := A+w*f
    (p-1)*w*(B/y)^p + B^p*y^(1-p) ≤
      A^p*x^(1-p) + p^2*w*f*(B/y)^(p-1) := by
  intro y B
  have hy : 0 < y := by dsimp [y]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAB : A ≤ B := by dsimp [B]; linarith [mul_nonneg hw.le hf]
  have hp0 : 0 < p := by linarith
  have hP : 0 < p-1 := by linarith
  have hAp := Real.rpow_nonneg hA p
  have hDiff : 0 ≤ B^p-A^p := sub_nonneg.mpr (Real.rpow_le_rpow hA hAB hp0.le)
  let z := y^(1-p)
  let d := w*y^(-p)
  have hD : d ≤ z := by
    have h := mul_le_mul_of_nonneg_right (show w ≤ y by dsimp [y]; linarith)
      (Real.rpow_nonneg hy.le (-p))
    dsimp [d,z]
    nth_rw 2 [← Real.rpow_one y] at h
    rw [← Real.rpow_add hy] at h
    exact h
  have htail : A^p*((p-1)*d) ≤ A^p*(x^(1-p)-z) := by
    by_cases h : x=0
    · simp [hzero h,Real.zero_rpow hp0.ne']
    · have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
      have hh := hardy_tail_interval hp hx' (show x ≤ y by dsimp [y]; linarith)
      rw [le_div_iff₀ hP] at hh
      have hdif : y-x=w := by dsimp [y]; ring
      rw [hdif, mul_comm] at hh
      exact mul_le_mul_of_nonneg_left hh hAp
  have hdif' := hardy_rpow_increment hp hA hAB
  have he : B-A = w*f := by dsimp [B]; ring
  rw [he] at hdif'
  have hDZ := mul_le_mul_of_nonneg_left hD hP.le
  have hm := mul_le_mul_of_nonneg_left hDZ hDiff
  have hz : 0 ≤ z := Real.rpow_nonneg hy.le _
  have hpz : 0 ≤ p*z := mul_nonneg hp0.le hz
  have hc := mul_le_mul_of_nonneg_left hdif' hpz
  have hRat₁ : w*(B/y)^p = B^p*d := by
    rw [Real.div_rpow hB hy.le, div_eq_mul_inv]
    dsimp [d]
    rw [Real.rpow_neg hy.le]
    ring
  have hRat₂ : (B/y)^(p-1) = B^(p-1)*z := by
    rw [Real.div_rpow hB hy.le,div_eq_mul_inv]
    dsimp [z]
    rw [show 1-p= -(p-1) by ring, Real.rpow_neg hy.le]
  rw [mul_assoc,hRat₁,hRat₂]
  change (p-1)*(B^p*d)+B^p*z ≤ _
  nlinarith only [htail,hm,hc]

end OneExponent

namespace OneExponent
open Finset Real

def hardyPrefixMass (w : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, w i
def hardyPrefixLoad (w f : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, w i * f i
def hardyWeightedAverage (w f : ℕ → ℝ) (k : ℕ) : ℝ :=
  hardyPrefixLoad w f k / hardyPrefixMass w k

theorem hardyWeightedAverage_nonneg (w f : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (hf : ∀ i, 0 ≤ f i) (k : ℕ) : 0 ≤ hardyWeightedAverage w f k :=
  div_nonneg (sum_nonneg (fun i _ => mul_nonneg (hw i).le (hf i)))
    (sum_nonneg (fun i _ => (hw i).le))

/-- The exact weighted finite Hardy telescoping ledger, independent of the
number of bins or their masses. -/
theorem hardy_weighted_telescoping {p : ℝ} (hp : 1 < p) (w f : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hf : ∀ i, 0 ≤ f i) (N : ℕ) :
    (p-1)*(∑ i ∈ range N, w i*(hardyWeightedAverage w f (i+1))^p) +
      (hardyPrefixLoad w f N)^p*(hardyPrefixMass w N)^(1-p) ≤
      p^2 * ∑ i ∈ range N, w i*f i*(hardyWeightedAverage w f (i+1))^(p-1) := by
  induction N with
  | zero => simp [hardyPrefixLoad,hardyPrefixMass,Real.zero_rpow (show p≠0 by linarith)]
  | succ n ih =>
    have hx : 0 ≤ hardyPrefixMass w n := sum_nonneg (fun i _ => (hw i).le)
    have hA : 0 ≤ hardyPrefixLoad w f n := sum_nonneg (fun i _ => mul_nonneg (hw i).le (hf i))
    have hZ : hardyPrefixMass w n = 0 → hardyPrefixLoad w f n = 0 := by
      intro hn
      unfold hardyPrefixLoad
      apply sum_eq_zero
      intro i hi
      have h := single_le_sum (s := range n) (fun j _ => (hw j).le) hi
      change w i ≤ hardyPrefixMass w n at h
      rw [hn] at h
      exact False.elim ((not_le_of_gt (hw i)) h)
    have step := hardy_weighted_step_core hp hx hA (hw n) (hf n) hZ
    have hX : hardyPrefixMass w (n+1) = hardyPrefixMass w n+w n := sum_range_succ _ _
    have hF : hardyPrefixLoad w f (n+1) = hardyPrefixLoad w f n+w n*f n := sum_range_succ _ _
    dsimp only at step
    rw [← hX, ← hF] at step
    change (p-1)*w n*(hardyWeightedAverage w f (n+1))^p+_≤_ at step
    rw [sum_range_succ,sum_range_succ]
    simp only [hardyWeightedAverage] at ih step ⊢
    linarith

theorem hardy_weighted_sum_core {p : ℝ} (hp : 1 < p) (w f : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hf : ∀ i, 0 ≤ f i) (N : ℕ) :
    ∑ i ∈ range N, w i*(hardyWeightedAverage w f (i+1))^p ≤
      (p^2/(p-1)) * ∑ i ∈ range N, w i*f i*(hardyWeightedAverage w f (i+1))^(p-1) := by
  have h := hardy_weighted_telescoping hp w f hw hf N
  have hA : 0 ≤ hardyPrefixLoad w f N := sum_nonneg (fun i _ => mul_nonneg (hw i).le (hf i))
  have hx : 0 ≤ hardyPrefixMass w N := sum_nonneg (fun i _ => (hw i).le)
  have hPotential := mul_nonneg (Real.rpow_nonneg hA p) (Real.rpow_nonneg hx (1-p))
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < p-1 by linarith), mul_comm _ (p-1)]
  linarith

end OneExponent

namespace OneExponent

section PriorProtocol

variable {T : ℕ} {I : Type} [Fintype I]

/-- Conditional next-bit mean under a law on complete adaptive reply
vectors for a fixed public price dictionary. -/
def dictionaryPriorMean (r : I → Price)
    (μ : Law (Reply (toPrices T r))) (f : Node T → I) (t : Fin T) : Node T → Price :=
  conditionalMean μ (fun Y => entry (Y.val f) t) (fun Y => Y.val f t)

theorem dictionaryPriorMean_prefix (r : I → Price)
    (μ : Law (Reply (toPrices T r))) (f g : Node T → I) (t : Fin T)
    (h : ∀ x : Node T, x.1 < t → g x = f x) :
    dictionaryPriorMean r μ f t = dictionaryPriorMean r μ g t := by
  have hr (Y : Reply (toPrices T r)) : ∀ j ≤ t, Y.val g j=Y.val f j := by
    obtain ⟨y,A,rfl⟩ := Y
    apply opponent_prefix A (P := toPrices T r g) (Q := toPrices T r f)
    intro x hx
    simp only [toPrices,Function.comp_apply,h x hx]
  have he : (fun Y : Reply (toPrices T r) => entry (Y.val f) t) =
      (fun Y : Reply (toPrices T r) => entry (Y.val g) t) := by
    funext Y
    exact (prefix_entry (t := t) (fun j hj => hr Y j hj.le)).symm
  have hb : (fun Y : Reply (toPrices T r) => Y.val f t) =
      (fun Y : Reply (toPrices T r) => Y.val g t) := by
    funext Y
    exact (hr Y t le_rfl).symm
  unfold dictionaryPriorMean
  rw [he,hb]

/-- Build a full finite plan satisfying any stateful, prefix-causal decision
rule, with means computed under that plan's actual adaptive reply law.
This applies to request/removal state machines once their causal invariant
and payoff bound have been supplied. -/
theorem dictionary_prior_causal_plan [Nonempty I] (r : I → Price)
    (μ : Law (Reply (toPrices T r)))
    (choose : Node T → (Node T → I) → Price → I)
    (causal : ∀ x f g, (∀ y : Node T, y.1 < x.1 → g y = f y) →
      ∀ e, choose x g e = choose x f e) :
    ∃ f : Node T → I, ∀ x, f x = choose x f (dictionaryPriorMean r μ f x.1 x) := by
  classical
  have build (k : ℕ) (hk : k ≤ T) :
      ∃ f : Node T → I, ∀ x : Node T, x.1.val < k →
        f x = choose x f (dictionaryPriorMean r μ f x.1 x) := by
    induction k with
    | zero => exact ⟨fun _ => Classical.choice inferInstance, fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨f,hf⟩ := ih (by omega)
      let t : Fin T := ⟨k,hk⟩
      let g : Node T → I := fun x => if x.1=t then
        choose x f (dictionaryPriorMean r μ f t x) else f x
      have hgt (x : Node T) (hx : x.1 < t) : g x = f x := if_neg hx.ne
      refine ⟨g,?_⟩
      intro x hx
      by_cases h : x.1=t
      · have hp : ∀ y : Node T, y.1 < x.1 → g y = f y := by
          intro y hy; apply hgt; simpa [h] using hy
        have hm := dictionaryPriorMean_prefix r μ f g x.1 hp
        rw [causal x f g hp, ← hm]
        change (if x.1=t then choose x f (dictionaryPriorMean r μ f t x) else f x) = _
        rw [if_pos h,h]
      · have hlt : x.1 < t := by
          have he : x.1.val ≠ k := fun e => h (Fin.ext e)
          change x.1.val < k
          omega
        have hp : ∀ y : Node T, y.1 < x.1 → g y = f y := fun y hy => hgt y (hy.trans hlt)
        rw [hgt x hlt, causal x f g hp, ← dictionaryPriorMean_prefix r μ f g x.1 hp]
        exact hf x hlt
  obtain ⟨f,hf⟩ := build T le_rfl
  exact ⟨f,fun x => hf x x.1.isLt⟩

end PriorProtocol
end OneExponent

namespace OneExponent
open Finset Real

/-- Full weighted discrete Hardy bound on arbitrary finite partitions, with
right-end averages and a conservative p-dependent constant. For the continuous
version a refinement/limit argument is still required. -/
theorem hardy_weighted_finite {p : ℝ} (hp : 1 < p) :
    ∃ C > (0:ℝ), ∀ (w f : ℕ → ℝ) (_hw : ∀ i, 0 < w i) (_hf : ∀ i, 0 ≤ f i)
      (N : ℕ),
      ∑ i ∈ range N, w i*(hardyWeightedAverage w f (i+1))^p ≤
        C*∑ i ∈ range N, w i*(f i)^p := by
  let q := Real.conjExponent p
  let B := p^2/(p-1)
  have hPQ : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hB : 0 < B := by dsimp [B]; exact div_pos (by positivity) (by linarith)
  have hq : 0 < q := hPQ.symm.pos
  have hp0 := hPQ.pos
  let D := (2*B/q)^q⁻¹
  have hBase : 0 < 2*B/q := by positivity
  have hD : 0 < D := Real.rpow_pos_of_pos hBase _
  have hDpow : D^q = 2*B/q := Real.rpow_inv_rpow hBase.le hq.ne'
  have hpq : (p-1)*q=p := by
    dsimp [q,Real.conjExponent]
    field_simp [show p-1≠0 by linarith]
  refine ⟨2*B*(D^p/p), by positivity, ?_⟩
  intro w f hw hf N
  let H := fun i => hardyWeightedAverage w f (i+1)
  have hH : ∀ i, 0 ≤ H i := fun i => hardyWeightedAverage_nonneg w f hw hf (i+1)
  have hstep (i : ℕ) :
      f i*(H i)^(p-1) ≤ (D^p/p)*(f i)^p + (H i)^p/(2*B) := by
    have hu := Real.young_inequality_of_nonneg (mul_nonneg hD.le (hf i))
      (div_nonneg (rpow_nonneg (hH i) (p-1)) hD.le) hPQ
    rw [show (D*f i)*((H i)^(p-1)/D) = f i*(H i)^(p-1) by
        field_simp [hD.ne']; ring,
      Real.mul_rpow hD.le (hf i),
      Real.div_rpow (rpow_nonneg (hH i) _) hD.le, ← Real.rpow_mul (hH i),
      hpq,hDpow] at hu
    have he : (H i)^p/(2*B/q)/q = (H i)^p/(2*B) := by
      field_simp [hB.ne',hq.ne']; ring
    rw [he] at hu
    convert hu using 1; ring
  have hsum := sum_le_sum (s := range N) (fun i _ =>
    mul_le_mul_of_nonneg_left (hstep i) (hw i).le)
  have hsum' :
     (∑ i ∈ range N, w i*f i*(H i)^(p-1)) ≤
       (D^p/p)*(∑ i ∈ range N, w i*(f i)^p) +
         (∑ i ∈ range N, w i*(H i)^p)/(2*B) := by
    simp only [mul_add,sum_add_distrib,← mul_div_assoc] at hsum
    rw [sum_div]
    convert hsum using 1
    · apply sum_congr rfl
      intro i hi
      ring
    · rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      ring
  have hh := hardy_weighted_sum_core hp w f hw hf N
  change ∑ i ∈ range N, w i*(H i)^p ≤ B*∑ i ∈ range N, w i*f i*(H i)^(p-1) at hh
  have hmul := mul_le_mul_of_nonneg_left hsum' hB.le
  let S := ∑ i ∈ range N, w i*(H i)^p
  have he : B*(S/(2*B))=S/2 := by field_simp [hB.ne']; ring
  rw [mul_add] at hmul
  change _ ≤ B*((D^p/p)*∑ i ∈ range N, w i*(f i)^p)+B*(S/(2*B)) at hmul
  rw [he] at hmul
  change S ≤ _
  linarith only [hh,hmul]

end OneExponent

namespace OneExponent
open Real Set MeasureTheory intervalIntegral Finset

def atomicHardySegment (x A f t : ℝ) : ℝ :=
  if t=0 then f else (A+f*(t-x))/t

theorem two_sum_rpow_le {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^p ≤ (2:ℝ)^(p-1)*(x^p+y^p) := by
  let f : Fin 2 → ℝ := fun i => if i=0 then x else y
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (univ : Finset (Fin 2)) (f := f) hp
    (by intro i _; dsimp [f]; split <;> assumption)
  simpa [Fin.sum_univ_two,f] using h

/-- On a bin, integrate the atom's constant component and the preceding
cumulative load's inverse power. No right-end approximation is needed. -/
theorem hardy_atomic_segment_bound {p x A w f : ℝ} (hp : 1 < p) (hx : 0 ≤ x)
    (hA : 0 ≤ A) (hw : 0 < w) (hf : 0 ≤ f) (hzero : x=0 → A=0) :
    (∫ t in x..x+w, (atomicHardySegment x A f t)^p) ≤
      (2:ℝ)^(p-1)*(w*f^p + A^p*(x^(1-p)-(x+w)^(1-p))/(p-1)) := by
  by_cases h : x=0
  · have hA' := hzero h
    subst x
    subst A
    have he : atomicHardySegment 0 0 f = (fun _ => f) := by
      funext t
      by_cases ht : t=0
      · simp [atomicHardySegment,ht]
      · simp [atomicHardySegment,ht,mul_div_cancel_right₀]
    rw [he]
    simp only [zero_add,zero_rpow (show p≠0 by linarith),zero_mul,zero_div,add_zero,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    exact le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (by norm_num) (by linarith))
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  have hxy : x ≤ x+w := by linarith
  have hpow : ContinuousOn (fun t : ℝ => t^(-p)) (uIcc x (x+w)) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact continuousAt_id.rpow_const (Or.inl (hx'.trans_le ht.1).ne')
  have hH : ContinuousOn (fun t => atomicHardySegment x A f t) (uIcc x (x+w)) := by
    apply ContinuousOn.congr (f := fun t => (A+f*(t-x))/t)
    · refine (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).div
        continuousOn_id ?_
      intro t ht
      rw [uIcc_of_le hxy] at ht
      exact (hx'.trans_le ht.1).ne'
    · intro t ht
      rw [uIcc_of_le hxy] at ht
      simp [atomicHardySegment,(hx'.trans_le ht.1).ne']
  have hHp : ContinuousOn (fun t => (atomicHardySegment x A f t)^p) (uIcc x (x+w)) :=
    (continuous_rpow_const (by linarith : 0 ≤ p)).comp_continuousOn hH
  have hG : ContinuousOn (fun t => (2:ℝ)^(p-1)*(f^p+A^p*t^(-p))) (uIcc x (x+w)) :=
    continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hpow))
  have hM := intervalIntegral.integral_mono_on (μ := volume) hxy hHp.intervalIntegrable
    hG.intervalIntegrable (fun t ht => by
      have ht' := hx'.trans_le ht.1
      have htN : 0 ≤ t-x := sub_nonneg.mpr ht.1
      unfold atomicHardySegment
      rw [if_neg ht'.ne']
      have hn : 0 ≤ (A+f*(t-x))/t := by positivity
      have hb : (A+f*(t-x))/t ≤ f + A/t := by
        rw [div_le_iff₀ ht']
        field_simp [ht'.ne']
        nlinarith [mul_nonneg hf hx]
      apply (Real.rpow_le_rpow hn hb (by linarith)).trans
      have h' := two_sum_rpow_le (by linarith : 1 ≤ p) hf (div_nonneg hA ht'.le)
      rw [Real.div_rpow hA ht'.le] at h'
      simp only [div_eq_mul_inv,Real.rpow_neg ht'.le] at h' ⊢
      exact h')
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (_root_.intervalIntegrable_const (c := f^p)) (hpow.intervalIntegrable.const_mul (A^p)),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hM
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [uIcc_of_le hxy]
    exact fun h => (not_le_of_gt hx') h.1⟩ : -1 < -p ∨ -p ≠ -1 ∧ (0:ℝ) ∉ uIcc x (x+w))] at hM
  have hwt : x+w-x=w := by ring
  rw [hwt,show -p+1=1-p by ring] at hM
  convert hM using 1
  field_simp [show p-1≠0 by linarith,show 1-p≠0 by linarith]
  ring

end OneExponent

namespace OneExponent
open Finset Real MeasureTheory intervalIntegral

/-- Hardy Lp power of the linearly integrated cumulative load on a sequence
of arbitrary positive-width atoms. -/
noncomputable def atomicHardyNorm (p : ℝ) (w f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N,
    ∫ t in hardyPrefixMass w i..hardyPrefixMass w (i+1),
      (atomicHardySegment (hardyPrefixMass w i) (hardyPrefixLoad w f i) (f i) t)^p

theorem atomic_hardy_telescoping {p : ℝ} (hp : 1 < p) (w f : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hf : ∀ i, 0 ≤ f i) (N : ℕ) :
    atomicHardyNorm p w f N + (2:ℝ)^(p-1)/(p-1) *
      ((hardyPrefixLoad w f N)^p*(hardyPrefixMass w N)^(1-p)) ≤
      (2:ℝ)^(p-1) * (∑ i ∈ range N, w i*(f i)^p) +
      ((2:ℝ)^(p-1)*p/(p-1)) *
        ∑ i ∈ range N, w i*f i*(hardyWeightedAverage w f (i+1))^(p-1) := by
  induction N with
  | zero => simp [atomicHardyNorm,hardyPrefixLoad,hardyPrefixMass,Real.zero_rpow (show p≠0 by linarith)]
  | succ n ih =>
    let x := hardyPrefixMass w n
    let y := hardyPrefixMass w (n+1)
    let A := hardyPrefixLoad w f n
    let B := hardyPrefixLoad w f (n+1)
    have hx : 0 ≤ x := sum_nonneg (fun i _ => (hw i).le)
    have hA : 0 ≤ A := sum_nonneg (fun i _ => mul_nonneg (hw i).le (hf i))
    have hZ : x = 0 → A = 0 := by
      intro hn
      dsimp [A,hardyPrefixLoad]
      apply sum_eq_zero
      intro i hi
      have h := single_le_sum (s := range n) (fun j _ => (hw j).le) hi
      change w i ≤ x at h
      rw [hn] at h
      exact False.elim ((not_le_of_gt (hw i)) h)
    have hX : y=x+w n := sum_range_succ _ _
    have hB : B=A+w n*f n := sum_range_succ _ _
    have hy : 0 < y := by rw [hX]; linarith [hw n]
    have hAB : A ≤ B := by rw [hB]; linarith [mul_nonneg (hw n).le (hf n)]
    have hy0 : 0 ≤ B := hA.trans hAB
    have hs := hardy_atomic_segment_bound hp hx hA (hw n) (hf n) hZ
    rw [← hX] at hs
    have hstep := hardy_rpow_increment hp hA hAB
    have HB : B-A = w n*f n := by rw [hB]; ring
    rw [HB] at hstep
    have hRat : (B/y)^(p-1)=B^(p-1)*y^(1-p) := by
      rw [Real.div_rpow hy0 hy.le,div_eq_mul_inv,show 1-p= -(p-1) by ring,Real.rpow_neg hy.le]
    have hcoef : 0 ≤ (2:ℝ)^(p-1)/(p-1) * y^(1-p) :=
      mul_nonneg (div_nonneg (rpow_nonneg (by norm_num) _) (by linarith)) (rpow_nonneg hy.le _)
    have hh := mul_le_mul_of_nonneg_left hstep hcoef
    unfold atomicHardyNorm at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    change (∑ i ∈ range n, _) + (∫ t in x..y, (atomicHardySegment x A (f n) t)^p) +
      (2:ℝ)^(p-1)/(p-1)*(B^p*y^(1-p)) ≤
      (2:ℝ)^(p-1)*((∑ i ∈ range n, _) + w n*(f n)^p) +
      ((2:ℝ)^(p-1)*p/(p-1))*((∑ i ∈ range n, _) + w n*f n*(B/y)^(p-1))
    rw [hRat]
    change (∑ i ∈ range n, _) + (2:ℝ)^(p-1)/(p-1)*(A^p*x^(1-p)) ≤ _ at ih
    simp only [div_eq_mul_inv] at ih hs hh ⊢
    nlinarith only [ih,hs,hh]

/-- Uniform continuous-within-atoms Hardy bound. The quantile atoms can have
arbitrary positive real masses; no rational-grid or equal-weight assumption. -/
theorem hardy_atomic_continuous {p : ℝ} (hp : 1 < p) :
    ∃ C > (0:ℝ), ∀ w f : ℕ → ℝ, (∀ i, 0 < w i) → (∀ i, 0 ≤ f i) →
      ∀ N, atomicHardyNorm p w f N ≤ C*(∑ i ∈ range N, w i*(f i)^p) := by
  obtain ⟨D,hD,hDisc⟩ := hardy_weighted_finite hp
  let Q := Real.conjExponent p
  have hpq : p.HolderConjugate Q := Real.HolderConjugate.conjExponent hp
  have hQ : 1 < Q := hpq.symm.lt
  have hpQ : (p-1)*Q=p := by
    dsimp [Q,Real.conjExponent]
    field_simp [show p-1≠0 by linarith]
  let a := (2:ℝ)^(p-1)
  let b := a*p/(p-1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := div_pos (mul_pos ha hpq.pos) (by linarith)
  refine ⟨a+b*(1+D),by positivity,?_⟩
  intro w f hw hf N
  let H := fun i => hardyWeightedAverage w f (i+1)
  have hHN (i : ℕ) : 0 ≤ H i := hardyWeightedAverage_nonneg w f hw hf _
  have hYoung (i : ℕ) : f i*(H i)^(p-1) ≤ (f i)^p+(H i)^p := by
    have h := Real.young_inequality_of_nonneg (hf i) (rpow_nonneg (hHN i) (p-1)) hpq
    rw [← Real.rpow_mul (hHN i),hpQ] at h
    exact h.trans (add_le_add
      (div_le_self (rpow_nonneg (hf i) _) hp.le)
      (div_le_self (rpow_nonneg (hHN i) _) hQ.le))
  have hs := sum_le_sum (s := range N) (fun i _ => mul_le_mul_of_nonneg_left (hYoung i) (hw i).le)
  simp only [mul_assoc,mul_add,sum_add_distrib] at hs ⊢
  have hc := hDisc w f hw hf N
  change ∑ i ∈ range N, w i*(H i)^p ≤ D*∑ i ∈ range N, w i*(f i)^p at hc
  have hu := atomic_hardy_telescoping hp w f hw hf N
  have hAN : 0 ≤ hardyPrefixLoad w f N := sum_nonneg (fun i _ => mul_nonneg (hw i).le (hf i))
  have hXN : 0 ≤ hardyPrefixMass w N := sum_nonneg (fun i _ => (hw i).le)
  have hpot : 0 ≤ a/(p-1)*((hardyPrefixLoad w f N)^p*(hardyPrefixMass w N)^(1-p)) :=
    mul_nonneg (div_nonneg ha.le (by linarith))
      (mul_nonneg (rpow_nonneg hAN _) (rpow_nonneg hXN _))
  change _ + a/(p-1)*_ ≤ a*(∑ i ∈ range N, w i*(f i)^p)+
    b*(∑ i ∈ range N,w i*f i*(H i)^(p-1)) at hu
  have hs' := mul_le_mul_of_nonneg_left (hs.trans (add_le_add_left hc _)) hb.le
  simp only [mul_assoc] at hu
  nlinarith only [hpot,hu,hs']

end OneExponent

namespace OneExponent
open Finset Real

def rankClip (a b z : ℝ) : ℝ := min b (max a z)
def rankOverlap (a b c d : ℝ) : ℝ := rankClip a b d - rankClip a b c

theorem rankOverlap_nonneg {a b c d : ℝ} (h : c ≤ d) : 0 ≤ rankOverlap a b c d :=
  sub_nonneg.mpr (min_le_min_left _ (max_le_max_left _ h))

theorem rankOverlap_symmetric {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    rankOverlap a b c d = rankOverlap c d a b := by
  unfold rankOverlap rankClip
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem rankOverlap_sum {a b : ℝ} (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, rankOverlap a b (x i) (x (i+1)) =
      rankClip a b (x n) - rankClip a b (x 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,rankOverlap]; ring

/-- Exact common rank-refinement density for arbitrary real endpoints. -/
theorem rankOverlap_partition {a b : ℝ} (x : ℕ → ℝ) (n : ℕ) (h0 : x 0=0) (h1 : x n=1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∑ i ∈ range n, rankOverlap a b (x i) (x (i+1)) = b-a := by
  rw [rankOverlap_sum,h0,h1]
  unfold rankClip
  rw [max_eq_right (hab.trans hb),max_eq_left ha,min_eq_left hb,min_eq_right hab]

/-- Each outcome of this law is a pair of ranks whose intervals overlap.
The two marginals are the exact original atom widths, even at zero cells. -/
def commonRankLaw {N M : ℕ} (x y : ℕ → ℝ) (hx : Monotone x) (hy : Monotone y)
    (hx0 : x 0=0) (hx1 : x N=1) (hy0 : y 0=0) (hy1 : y M=1) :
    Law (Fin N × Fin M) where
  prob ij := rankOverlap (x ij.1) (x (ij.1.val+1)) (y ij.2) (y (ij.2.val+1))
  nonneg ij := rankOverlap_nonneg (hy (Nat.le_succ _))
  total := by
    rw [Fintype.sum_prod_type]
    have row (i : Fin N) : (∑ j : Fin M, rankOverlap (x i) (x (i.val+1)) (y j) (y (j.val+1))) =
        x (i.val+1)-x i := by
      rw [Fin.sum_univ_eq_sum_range (fun j => rankOverlap (x i) (x (i.val+1)) (y j) (y (j+1)))]
      exact rankOverlap_partition y M hy0 hy1
        (hx0 ▸ hx (Nat.zero_le i.val)) (hx (Nat.le_succ _)) (hx1 ▸ hx (show i.val+1 ≤ N from i.isLt))
    simp only [row]
    rw [Fin.sum_univ_eq_sum_range (fun i => x (i+1)-x i)]
    have hh (k : ℕ) : ∑ i ∈ range k, (x (i+1)-x i) = x k-x 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ,ih]; ring
    rw [hh,hx0,hx1,sub_zero]

theorem commonRankLaw_row {N M : ℕ} (x y : ℕ → ℝ) (hx : Monotone x) (hy : Monotone y)
    (hx0 : x 0=0) (hx1 : x N=1) (hy0 : y 0=0) (hy1 : y M=1) (i : Fin N) :
    ∑ j : Fin M, (commonRankLaw x y hx hy hx0 hx1 hy0 hy1).prob (i,j) = x (i.val+1)-x i := by
  change ∑ j : Fin M, rankOverlap (x i) (x (i.val+1)) (y j) (y (j.val+1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => rankOverlap (x i) (x (i.val+1)) (y j) (y (j+1)))]
  exact rankOverlap_partition y M hy0 hy1
    (hx0 ▸ hx (Nat.zero_le i.val)) (hx (Nat.le_succ _)) (hx1 ▸ hx (show i.val+1 ≤ N from i.isLt))

theorem commonRankLaw_col {N M : ℕ} (x y : ℕ → ℝ) (hx : Monotone x) (hy : Monotone y)
    (hx0 : x 0=0) (hx1 : x N=1) (hy0 : y 0=0) (hy1 : y M=1) (j : Fin M) :
    ∑ i : Fin N, (commonRankLaw x y hx hy hx0 hx1 hy0 hy1).prob (i,j) = y (j.val+1)-y j := by
  change ∑ i : Fin N, rankOverlap (x i) (x (i.val+1)) (y j) (y (j.val+1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => rankOverlap (x i) (x (i+1)) (y j) (y (j.val+1)))]
  calc
    _ = ∑ i ∈ range N, rankOverlap (y j) (y (j.val+1)) (x i) (x (i+1)) := by
      apply sum_congr rfl
      intro i _
      exact rankOverlap_symmetric (hx (Nat.le_succ _)) (hy (Nat.le_succ _))
    _ = _ := rankOverlap_partition x N hx0 hx1
      (hy0 ▸ hy (Nat.zero_le j.val)) (hy (Nat.le_succ _)) (hy1 ▸ hy (show j.val+1 ≤ M from j.isLt))

end OneExponent

namespace OneExponent
open Finset

/-- The rank refinement saturates the sharp intersection bound between both
prefix events. This is the coupling geometry underlying rearrangement. -/
theorem common_rank_prefix_intersection (x y : ℕ → ℝ) (hx : Monotone x) (hy : Monotone y)
    (hx0 : x 0=0) (hy0 : y 0=0) (i j : ℕ) :
    ∑ u ∈ range i, ∑ v ∈ range j, rankOverlap (x u) (x (u+1)) (y v) (y (v+1)) =
      min (x i) (y j) := by
  simp_rw [rankOverlap_sum]
  change (∑ u ∈ range i, rankOverlap (x u) (x (u+1)) (y 0) (y j)) = _
  simp_rw [rankOverlap_symmetric (c := y 0) (d := y j)
    (hx (Nat.le_succ _)) (hy (Nat.zero_le _))]
  rw [rankOverlap_sum,hx0,hy0]
  have hxi : 0 ≤ x i := hx0 ▸ hx (Nat.zero_le _)
  have hyj : 0 ≤ y j := hy0 ▸ hy (Nat.zero_le _)
  unfold rankClip
  rw [max_eq_right hxi,max_self,min_eq_right hyj,sub_zero,min_comm]

def fairRankSignal {N M : ℕ} (Q : Law (Fin N × Fin M)) :
    Law ((Fin N × Fin M) × Bool) where
  prob z := Q.prob z.1/2
  nonneg z := div_nonneg (Q.nonneg z.1) (by norm_num)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, show ∀ x : ℝ, x/2+x/2=x by intro x; ring]
    exact Q.total

theorem fair_rank_signal_tag_mass {N M : ℕ} (Q : Law (Fin N × Fin M)) (i : Fin N × Fin M) :
    (fairRankSignal Q).prob (i,false)+(fairRankSignal Q).prob (i,true) = Q.prob i := by
  change _/2+_/2=_
  ring

/-- The observable tag is the same overlap cell in both directions, and its
conditional direction is exactly fair on every positive-mass cell. -/
theorem fair_rank_signal_hidden_direction {N M : ℕ} (Q : Law (Fin N × Fin M))
    (i : Fin N × Fin M) (h : 0 < Q.prob i) :
    (fairRankSignal Q).prob (i,false) /
      ((fairRankSignal Q).prob (i,false)+(fairRankSignal Q).prob (i,true)) = 1/2 := by
  rw [fair_rank_signal_tag_mass]
  change (Q.prob i/2)/Q.prob i=1/2
  field_simp [h.ne']; ring

theorem rank_signal_survival_floor {x y u v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    x/2 ≤ (x+y)/2 ∧ u/2 ≤ (u+v)/2 := by constructor <;> linarith

/-- Layer-cake domination on finite laws. Threshold arrays encode a nonnegative
monotone decomposition of the two variables. The min-marginal coupling is
attained when the rank-threshold events are nested, as in the common refinement. -/
theorem finite_layer_cake_joint_le {Y I J : Type} [Fintype Y]
    (μ : Law Y) (S : Finset I) (T : Finset J) (a : I → ℝ) (b : J → ℝ)
    (A : I → Y → Bool) (B : J → Y → Bool)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ j ∈ T, 0 ≤ b j) :
    μ.ev (fun y => (∑ i ∈ S, if A i y then a i else 0) *
                    (∑ j ∈ T, if B j y then b j else 0)) ≤
      ∑ i ∈ S, ∑ j ∈ T, a i*b j*
        min (μ.ev (fun y => if A i y then 1 else 0))
            (μ.ev (fun y => if B j y then 1 else 0)) := by
  have hExpand : μ.ev (fun y => (∑ i ∈ S, if A i y then a i else 0) *
                    (∑ j ∈ T, if B j y then b j else 0)) =
      ∑ i ∈ S, ∑ j ∈ T, a i*b j * μ.ev (fun y => if A i y && B j y then 1 else 0) := by
    unfold Law.ev
    let F := fun y i j => μ.prob y * ((if A i y then a i else 0) * (if B j y then b j else 0))
    have hL : (∑ y, μ.prob y * ((∑ i ∈ S, if A i y then a i else 0) *
                      (∑ j ∈ T, if B j y then b j else 0))) = ∑ y, ∑ i ∈ S, ∑ j ∈ T, F y i j := by
      apply sum_congr rfl
      intro y _
      rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,mul_sum]
    rw [hL,sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    dsimp [F]
    cases e₁ : A i y <;> cases e₂ : B j y <;> simp [e₁,e₂]
    all_goals ring
  rw [hExpand]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha i hi) (hb j hj))
  apply le_min
  · apply ev_mono
    intro y
    cases e₁ : A i y <;> cases e₂ : B j y <;> simp [e₁,e₂]
  · apply ev_mono
    intro y
    cases e₁ : A i y <;> cases e₂ : B j y <;> simp [e₁,e₂]

end OneExponent

namespace OneExponent
open Finset Real

theorem pressure_singleton {s : ℝ} (hs : 0 ≤ s) : D s 1 = 1 :=
  le_antisymm (by simpa using D_bound (s := s) (by linarith) 1)
    (one_le_D (by linarith : -1≤s) le_rfl)

theorem pass_iff_uniform_constant_pressure_pos {s : ℝ} (hs : 0 ≤ s) :
    Pass s ↔ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → D s n ≤ C*(n:ℝ)^s := by
  constructor
  · intro H
    refine ⟨1,zero_lt_one,?_⟩
    intro n hn
    rcases eq_or_lt_of_le hn with h | h
    · subst n
      simp [pressure_singleton hs]
    · simpa using H n h
  · rintro ⟨C,hC,h⟩
    exact (pass_iff_uniform_constant_pressure hs).2 ⟨C,hC,fun n hn => h n (by omega)⟩

/-- The U1 lifted alphabet overhead is logarithmic in the original horizon. -/
theorem censor_lift_overhead {T : ℕ} (hT : 1 ≤ T) :
    ((2*overflowDepth T+1:ℕ):ℝ) ≤ 7 * L T := by
  let z := logb 2 (T:ℝ)
  let K := ⌈z⌉₊
  have hn : 0 < (T:ℝ) := by exact_mod_cast hT
  have hz : z ≤ (K:ℝ) := Nat.le_ceil z
  have hid : logb 2 (4*(T:ℝ)^2) = 2+2*z := by
    rw [Real.logb_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity : (T:ℝ)^2 ≠ 0),
      Real.logb_pow 2 (T:ℝ) 2]
    have h4 : logb 2 4=2 := by
      rw [show (4:ℝ)=(2:ℝ)^((2:ℕ):ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
    rw [h4]
    rfl
  have hceil : ⌈logb 2 (4*(T:ℝ)^2)⌉₊ ≤ 2+2*K := by
    apply Nat.ceil_le.mpr
    rw [hid]
    push_cast
    linarith
  have hh : overflowDepth T ≤ 3+2*K := by unfold overflowDepth; omega
  have hh' : ((2*overflowDepth T+1:ℕ):ℝ) ≤ ((7+4*K:ℕ):ℝ) := by exact_mod_cast (by omega : 2*overflowDepth T+1≤7+4*K)
  unfold L
  change _ ≤ 7*(1+(K:ℝ))
  push_cast at hh' ⊢
  linarith [show (0:ℝ) ≤ K by positivity]

theorem coupon_width_cancels {s h n k : ℝ} (hs : 0 ≤ s) (hh : 0 < h)
    (hn1 : 1 ≤ n) (hk : 1 ≤ k) (hprod : h*n=1) :
    h^s*((n*k)^s+1) ≤ 2*k^s := by
  have hn : 0 < n := zero_lt_one.trans_le hn1
  have hm : h^s*n^s=1 := by rw [← Real.mul_rpow hh.le hn.le,hprod,one_rpow]
  -- Width condition is needed for the additive U1 remainder.
  have main : h^s*(n*k)^s=k^s := by
    rw [Real.mul_rpow hn.le (zero_le_one.trans hk),← mul_assoc,hm,one_mul]
  rw [mul_add,main,mul_one]
  have hh1 : h ≤ 1 := by
      have he : h≤h*n := le_mul_of_one_le_right hh.le hn1
      simpa [hprod] using he
  have h1 : h^s≤1 := Real.rpow_le_one hh.le hh1 hs
  have h2 : 1≤k^s := Real.one_le_rpow hk hs
  linarith
end OneExponent

namespace OneExponent
open Finset Real

/-- Weighted Chebyshev's inequality, via exact paired differences. -/
theorem weighted_antitone_covariance (S : Finset ℕ) (w u v : ℕ → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hu : Antitone u) (hv : Antitone v) :
    (∑ i ∈ S, w i*u i)*(∑ i ∈ S, w i*v i) ≤
      (∑ i ∈ S, w i)*(∑ i ∈ S, w i*(u i*v i)) := by
  have hnon (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      0 ≤ w i*w j*((u i-u j)*(v i-v j)) := by
    apply mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
    rcases le_total i j with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hu h)) (sub_nonneg.mpr (hv h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu h)) (sub_nonpos.mpr (hv h))
  have h₁ : (∑ i ∈ S, ∑ j ∈ S, w i*w j*(u i*v i)) =
      (∑ i ∈ S, w i*(u i*v i))*(∑ i ∈ S,w i) := by
    rw [sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have h₂ : (∑ i ∈ S, ∑ j ∈ S, w i*w j*(u i*v j)) =
      (∑ i ∈ S, w i*u i)*(∑ i ∈ S,w i*v i) := by
    rw [sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have h₃ : (∑ i ∈ S, ∑ j ∈ S, w i*w j*(u j*v i)) =
      (∑ i ∈ S, w i*v i)*(∑ i ∈ S,w i*u i) := by
    rw [sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have h₄ : (∑ i ∈ S, ∑ j ∈ S, w i*w j*(u j*v j)) =
      (∑ i ∈ S, w i)*(∑ i ∈ S,w i*(u i*v i)) := by
    rw [sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have h := sum_nonneg (s := S) (fun i hi => sum_nonneg (s := S) (fun j hj => hnon i hi j hj))
  simp only [mul_sub,sub_mul,sum_sub_distrib] at h
  rw [h₁,h₂,h₃,h₄] at h
  nlinarith

theorem weighted_average_dominates_last (w u : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hu : Antitone u) (k : ℕ) :
    u k ≤ hardyWeightedAverage w u (k+1) := by
  have hpos : 0 < hardyPrefixMass w (k+1) := by
    have h : w k ≤ hardyPrefixMass w (k+1) :=
      single_le_sum (fun i _ => (hw i).le) (mem_range.mpr (Nat.lt_succ_self k))
    exact (hw k).trans_le h
  unfold hardyWeightedAverage
  rw [le_div_iff₀ hpos]
  unfold hardyPrefixMass hardyPrefixLoad
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm (u k)]
  exact mul_le_mul_of_nonneg_left (hu (by have := mem_range.mp hi; omega)) (hw i).le

theorem weighted_average_product (w u v : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hu : Antitone u) (hv : Antitone v) (k : ℕ) :
    hardyWeightedAverage w u (k+1)*hardyWeightedAverage w v (k+1) ≤
      hardyWeightedAverage w (fun i => u i*v i) (k+1) := by
  have hpos : 0 < hardyPrefixMass w (k+1) := by
    have h : w k ≤ hardyPrefixMass w (k+1) :=
      single_le_sum (fun i _ => (hw i).le) (mem_range.mpr (Nat.lt_succ_self k))
    exact (hw k).trans_le h
  have h := weighted_antitone_covariance (range (k+1)) w u v (fun i _ => (hw i).le) hu hv
  unfold hardyWeightedAverage
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hpos hpos) hpos]
  unfold hardyPrefixMass hardyPrefixLoad at *
  exact (mul_le_mul_of_nonneg_right h hpos.le).trans_eq (by ring)

/-- U3 on a common arbitrary atomic quantile refinement, after the two
conditional maximal dominance inequalities have been supplied. -/
theorem u3_atomic_quantile_bound {s : ℝ} (hs : 0 < s) :
    ∃ C > (0:ℝ), ∀ (w u v Mup Mdown : ℕ → ℝ) (N : ℕ),
      (∀ i, 0 < w i) → (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      Antitone u → Antitone v →
      (∀ i, 0 ≤ Mup i ∧ Mup i ≤ hardyWeightedAverage w u (i+1)) →
      (∀ i, 0 ≤ Mdown i ∧ Mdown i ≤ hardyWeightedAverage w v (i+1)) →
      ∑ i ∈ range N, w i*(u i+v i)*(min (Mup i) (Mdown i))^(1+s) ≤
        C*∑ i ∈ range N, w i*(u i*v i)^(1+s/2) := by
  obtain ⟨C,hC,hH⟩ := hardy_weighted_finite (show 1 < 1+s/2 by linarith)
  refine ⟨2*C,by positivity,?_⟩
  intro w u v Mup Mdown N hw hu hv huMono hvMono hp hm
  have hR := hH w (fun i => u i*v i) hw (fun i => mul_nonneg (hu i) (hv i)) N
  have hpoint (i : ℕ) :
      (u i+v i)*(min (Mup i) (Mdown i))^(1+s) ≤
        2*(hardyWeightedAverage w (fun j => u j*v j) (i+1))^(1+s/2) := by
    let U := hardyWeightedAverage w u (i+1)
    let V := hardyWeightedAverage w v (i+1)
    have hu' : 0 ≤ U := hardyWeightedAverage_nonneg w u hw hu _
    have hv' : 0 ≤ V := hardyWeightedAverage_nonneg w v hw hv _
    calc
      _ ≤ (U+V)*(min U V)^(1+s) := mul_le_mul
        (add_le_add (weighted_average_dominates_last w u hw huMono i)
          (weighted_average_dominates_last w v hw hvMono i))
        (rpow_le_rpow (le_min (hp i).1 (hm i).1)
          (min_le_min (hp i).2 (hm i).2) (by linarith))
        (rpow_nonneg (le_min (hp i).1 (hm i).1) _) (add_nonneg hu' hv')
      _ ≤ 2*(U*V)^(1+s/2) := u3_min_integrand hs.le hu' hv'
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_le_rpow (mul_nonneg hu' hv') (weighted_average_product w u v hw huMono hvMono i)
          (by linarith)) (by norm_num)
  calc
    _ ≤ ∑ i ∈ range N, 2*(w i*(hardyWeightedAverage w (fun j => u j*v j) (i+1))^(1+s/2)) := by
      apply sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (hpoint i) (hw i).le
      linarith
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left hR (by norm_num)

end OneExponent

namespace OneExponent
open Finset Real

/-- Signed balance after the last point at or below 1. Unit increments imply
the crossing contributes at most 2 before the protected terminal segment. -/
theorem forecast_final_stretch {T : ℕ} (B X : ℕ → ℝ)
    (h0 : B 0 ≤ 1) (hT : 1 < B T)
    (hStep : ∀ t < T, B (t+1)=B t+X t) (hUnit : ∀ t < T, X t ≤ 1) :
    ∃ k < T, B k ≤ 1 ∧ B (k+1) ≤ 2 ∧
      ∀ j, k < j → j ≤ T → 1 < B j := by
  classical
  let p := fun k => B k ≤ 1
  let k := Nat.findGreatest p T
  have hk := Nat.findGreatest_le (P := p) T
  have hb : p k := Nat.findGreatest_spec (P := p) (Nat.zero_le T) h0
  have hkl : k < T := lt_of_le_of_ne hk (fun h => by rw [h] at hb; exact (not_le_of_gt hT) hb)
  refine ⟨k,hkl,hb,?_ ,?_⟩
  · rw [hStep k hkl]
    linarith [hUnit k hkl]
  · intro j hj hjT
    exact lt_of_not_ge (fun hn => (not_le_of_gt hj) (Nat.le_findGreatest hjT (show p j from hn)))

/-- The opening crossing itself cannot be a removal, and no opposite-sign
removal is present in the final active signed stretch. -/
theorem forecast_stretch_starts_with_placement {T : ℕ} (B X : ℕ → ℝ)
    (Rem Opp : ℕ → Prop) (h0 : B 0 ≤ 1) (hT : 1 < B T)
    (hStep : ∀ t < T, B (t+1)=B t+X t) (hUnit : ∀ t < T, X t ≤ 1)
    (hRem : ∀ t, Rem t → 1 < |B t|) (hOpp : ∀ t, Opp t → B t < -1) :
    ∃ k < T, ¬ Rem k ∧ B (k+1) ≤ 2 ∧
      ∀ j, k < j → j ≤ T → 1 < B j ∧ ¬ Opp j := by
  obtain ⟨k,hk,hBk,hBnext,hLast⟩ := forecast_final_stretch B X h0 hT hStep hUnit
  have hkNext : 1 < B (k+1) := hLast (k+1) (by omega) (by omega)
  refine ⟨k,hk,?_,hBnext,?_⟩
  · intro h
    have hr := hRem k h
    have hh : B k < -1 := by
      by_contra! he
      exact (not_lt_of_ge (abs_le.mpr ⟨he,hBk⟩)) hr
    rw [hStep k hk] at hkNext
    linarith [hUnit k hk]
  · intro j hj hjT
    have he := hLast j hj hjT
    exact ⟨he, fun h => by linarith [hOpp j h]⟩

def leftQuote (x h : ℝ) := max 0 (x-h)
def rightQuote (x h : ℝ) := min 1 (x+2*h)

theorem quote_mean_bounds {x h e : ℝ}
    (hh : 0 ≤ h) (hx : 0 ≤ x) (he : x ≤ e ∧ e ≤ x+h) (he1 : e ≤ 1) :
    e-leftQuote x h ≤ 2*h ∧ rightQuote x h-e ≤ 2*h ∧
    leftQuote x h-e ≤ 0 ∧ e-rightQuote x h ≤ 0 := by
  unfold leftQuote rightQuote
  have hb := le_max_right (0:ℝ) (x-h)
  have hB := min_le_right (1:ℝ) (x+2*h)
  refine ⟨by linarith [he.2],by linarith [he.1],?_,?_⟩
  · have h := max_le (hx.trans he.1) (by linarith [he.1] : x-h≤e)
    linarith
  · have h := le_min he1 (by linarith [he.2] : e≤x+2*h)
    linarith

theorem positive_label_buffer_drift {h e : ℝ} {i j : ℕ} (hh : 0 < h)
    (hbelow : j+4 ≤ i) (he : e ≤ ((j:ℝ)+1)*h) :
    e-leftQuote ((i:ℝ)*h) h ≤ -h := by
  have hidx : (j:ℝ)+4 ≤ (i:ℝ) := by exact_mod_cast hbelow
  have hmul := mul_le_mul_of_nonneg_right hidx hh.le
  have hp := le_max_right (0:ℝ) ((i:ℝ)*h-h)
  unfold leftQuote
  linarith

theorem negative_label_buffer_drift {h e : ℝ} {i j : ℕ} (hh : 0 < h)
    (habove : i+4 ≤ j) (he : (j:ℝ)*h ≤ e) :
    rightQuote ((i:ℝ)*h) h-e ≤ -h := by
  have hidx : (i:ℝ)+4 ≤ (j:ℝ) := by exact_mod_cast habove
  have hmul := mul_le_mul_of_nonneg_right hidx hh.le
  have hp := min_le_right (1:ℝ) ((i:ℝ)*h+2*h)
  unfold rightQuote
  linarith

section Collisions

variable {T : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def labelBucket (r : I→Price) (p : Fin T→I) (y : BinarySequence T) (i : I) : ℝ :=
  ∑ t ∈ univ.filter (fun t => p t=i), (bitValue (y t)-(r i).val)

theorem label_bucket_merge (r : I→Price) (p : Fin T→I) (y : BinarySequence T) (x : Price) :
    bucket y (r ∘ p) x x.val =
      ∑ i ∈ univ.filter (fun i => r i=x), labelBucket r p y i := by
  classical
  simp only [bucket,labelBucket,sum_filter,Function.comp_apply]
  have hE : (∑ a, if r a = x then ∑ t, if p t = a then bitValue (y t) - (r a).val else 0 else 0) =
      ∑ a, ∑ t, if r a = x then (if p t = a then bitValue (y t) - (r a).val else 0) else 0 := by
    apply sum_congr rfl
    intro a _
    by_cases h : r a=x <;> simp [h]
  rw [hE,sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single (p t)]
  · by_cases h : r (p t)=x <;> simp [h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem label_dictionary_loss_le (r : I→Price) (p : Fin T→I) (y : BinarySequence T) :
    calibrationError y (r ∘ p) ≤ ∑ i, |labelBucket r p y i| := by
  classical
  have hh (i : I) (hi : i ∈ (univ : Finset I)) : r i ∈ univ.image r := mem_image_of_mem r hi
  have h := error_extend y (r ∘ p) (univ.image r) (fun i => hh (p i) (mem_univ _))
  rw [h]
  rw [← sum_fiberwise_of_maps_to hh (fun i => |labelBucket r p y i|)]
  apply sum_le_sum
  intro x _
  rw [label_bucket_merge]
  exact abs_sum_le_sum_abs _ _

end Collisions
end OneExponent

namespace OneExponent
open Real Finset

def forecastSigned (σ : Bool) (p : Price) (b : Bool) : ℝ :=
  if σ then bitValue b - p.val else p.val - bitValue b

theorem forecastSigned_abs_le_one (σ : Bool) (p : Price) (b : Bool) :
    |forecastSigned σ p b| ≤ 1 := by
  have hh := p.property
  rcases hh with ⟨h₀,h₁⟩
  cases b <;> cases σ <;> simp only [forecastSigned,bitValue,Bool.false_eq_true,Bool.true_eq,
    if_false,if_true] <;> apply abs_le.mpr <;> constructor <;> linarith

theorem forecastSigned_mean {Y : Type} [Fintype Y] (μ : Law Y)
    (σ : Bool) (p : Price) (b : Y → Bool) :
    μ.ev (fun y => forecastSigned σ p (b y)) =
      if σ then μ.ev (fun y => bitValue (b y)) - p.val else p.val - μ.ev (fun y => bitValue (b y)) := by
  cases σ <;> simp only [forecastSigned,Bool.false_eq_true,Bool.true_eq,if_false,if_true]
  · unfold Law.ev
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, μ.total, one_mul]
  · unfold Law.ev
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, μ.total, one_mul]

/-- The forecast's signed exponential test with an actual binary outcome law.
The conditional mean is that of the original bit, not a separately chosen
label distribution. This includes clipping and correctly signed removals. -/
theorem forecast_signed_step {Y : Type} [Fintype Y] (μ : Law Y)
    (σ : Bool) (p : Price) (b : Y → Bool) {h charge : ℝ}
    (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hGood : (if σ then μ.ev (fun y => bitValue (b y))-p.val
      else p.val-μ.ev (fun y => bitValue (b y))) ≤ charge-h ∨
      (0 ≤ charge ∧ ∀ y, forecastSigned σ p (b y) ≤ 0)) :
    μ.ev (fun y => exp (h*(forecastSigned σ p (b y)-charge))) ≤ 1 := by
  rcases hGood with hMean | ⟨hCharge,hNonpos⟩
  · apply signed_increment_exponential μ _ hh hh₁ (fun y => forecastSigned_abs_le_one σ p (b y))
    rw [forecastSigned_mean]
    exact hMean
  · have he (y : Y) : exp (h*(forecastSigned σ p (b y)-charge)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh (by linarith [hNonpos y]))
    rw [← ev_const μ 1]
    exact ev_mono μ he

/-- While the label's signed balance is above one, a request on the wrong
side of the buffer is impossible if eligible removals have priority. -/
theorem terminal_request_positive_buffer {h e B : ℝ} {i j : ℕ}
    (hh : 0 < h) (hB : 1 < B) (he : e ≤ ((j:ℝ)+1)*h)
    (notEligible : ¬(1<B ∧ e-leftQuote ((i:ℝ)*h) h ≤ -h)) :
    (i:ℤ)-3 ≤ (j:ℤ) := by
  by_contra! hbelow
  exact notEligible ⟨hB,positive_label_buffer_drift hh (by omega) he⟩

theorem terminal_request_negative_buffer {h e B : ℝ} {i j : ℕ}
    (hh : 0 < h) (hB : 1 < B) (he : (j:ℝ)*h ≤ e)
    (notEligible : ¬(1<B ∧ rightQuote ((i:ℝ)*h) h-e ≤ -h)) :
    (j:ℤ) ≤ (i:ℤ)+3 := by
  by_contra! habove
  exact notEligible ⟨hB,negative_label_buffer_drift hh (by omega) he⟩

end OneExponent

namespace OneExponent
open Finset Real

/-- Threshold-sorted mass maximizes the selected moment. The selected mass can
be an arbitrary fraction of every atom; it need not be a union of atoms. -/
theorem greedy_atom_selection_optimal {ι : Type} (S : Finset ι)
    (cap score take opt : ι → ℝ) (cut : ℝ)
    (htake : ∀ i ∈ S, 0 ≤ take i ∧ take i ≤ cap i)
    (_hopt : ∀ i ∈ S, 0 ≤ opt i ∧ opt i ≤ cap i)
    (hMass : ∑ i ∈ S, take i = ∑ i ∈ S, opt i)
    (hSat : ∀ i ∈ S, cut < score i → opt i = cap i)
    (hDrop : ∀ i ∈ S, score i < cut → opt i = 0) :
    ∑ i ∈ S, take i*score i ≤ ∑ i ∈ S, opt i*score i := by
  have hpoint (i : ι) (hi : i ∈ S) : (take i-opt i)*(score i-cut) ≤ 0 := by
    rcases lt_trichotomy (score i) cut with h | h | h
    · rw [hDrop i hi h,sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (htake i hi).1 (sub_nonpos.mpr h.le)
    · rw [h,sub_self,mul_zero]
    · rw [hSat i hi h]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (htake i hi).2) (sub_nonneg.mpr h.le)
  have hsum := sum_nonpos hpoint
  have hExpand : (∑ i ∈ S, (take i-opt i)*(score i-cut)) =
      (∑ i ∈ S, take i*score i) - (∑ i ∈ S, opt i*score i) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [hMass]
    ring
  rwa [hExpand,sub_nonpos] at hsum

structure CrossingAtom where
  value : ℝ
  mass : ℝ
  selected : ℝ

def CrossingAtom.scale (w : ℝ) (a : CrossingAtom) : CrossingAtom :=
  ⟨a.value,w*a.mass,w*a.selected⟩

def Lottery.leafAtoms (select : Bool) : Lottery ℝ → List CrossingAtom
  | .pure x => [⟨x,1,if select then 1 else 0⟩]
  | .mix p u v => ((u.leafAtoms select).map (CrossingAtom.scale (1-p.val))) ++
      ((v.leafAtoms select).map (CrossingAtom.scale p.val))

def Lottery.crossingAtoms (cut : ℝ) (Q : Lottery ℝ) : List CrossingAtom :=
  if cut ≤ Q.avg id then Q.leafAtoms true
  else match Q with
    | .pure x => [⟨x,1,0⟩]
    | .mix p u v => ((u.crossingAtoms cut).map (CrossingAtom.scale (1-p.val))) ++
        ((v.crossingAtoms cut).map (CrossingAtom.scale p.val))

theorem CrossingAtom.scale_selected (w : ℝ) (xs : List CrossingAtom) :
    (((xs.map (CrossingAtom.scale w)).map CrossingAtom.selected).sum) =
      w*((xs.map CrossingAtom.selected).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,CrossingAtom.scale,ih]; ring

theorem CrossingAtom.scale_moment (w : ℝ) (xs : List CrossingAtom) :
    (((xs.map (CrossingAtom.scale w)).map (fun a => a.selected*a.value)).sum) =
      w*((xs.map (fun a => a.selected*a.value)).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,CrossingAtom.scale,ih]; ring

theorem Lottery.leafAtoms_selected_all (Q : Lottery ℝ) :
    (((Q.leafAtoms true).map CrossingAtom.selected).sum)=1 ∧
      (((Q.leafAtoms true).map (fun a => a.selected*a.value)).sum)=Q.avg id := by
  induction Q with
  | pure x => simp [Lottery.leafAtoms,Lottery.avg]
  | mix p u v hu hv =>
    simp only [Lottery.leafAtoms,List.map_append,List.sum_append,
      CrossingAtom.scale_selected,CrossingAtom.scale_moment,hu.1,hv.1,hu.2,hv.2,Lottery.avg]
    constructor
    · ring
    · trivial

theorem Lottery.crossingAtoms_project (Q : Lottery ℝ) (cut : ℝ) :
    (((Q.crossingAtoms cut).map CrossingAtom.selected).sum) = (Q.firstCrossing cut).1 ∧
      (((Q.crossingAtoms cut).map (fun a => a.selected*a.value)).sum) = (Q.firstCrossing cut).2 := by
  induction Q with
  | pure x =>
    by_cases h : cut ≤ x <;> simp [Lottery.crossingAtoms,Lottery.firstCrossing,Lottery.leafAtoms,Lottery.avg,h]
  | mix p u v hu hv =>
    rw [Lottery.crossingAtoms,Lottery.firstCrossing]
    split
    · exact (Lottery.mix p u v).leafAtoms_selected_all
    · simp only [List.map_append,List.sum_append,CrossingAtom.scale_selected,
        CrossingAtom.scale_moment,hu.1,hu.2,hv.1,hv.2,and_self]

theorem Lottery.crossingAtoms_budget (Q : Lottery ℝ) (cut : ℝ) :
    cut*(((Q.crossingAtoms cut).map CrossingAtom.selected).sum) ≤
      (((Q.crossingAtoms cut).map (fun a => a.selected*a.value)).sum) := by
  rw [(Q.crossingAtoms_project cut).1,(Q.crossingAtoms_project cut).2]
  exact Q.firstCrossing_budget cut

end OneExponent

namespace OneExponent
open Finset

def CrossingAtom.projection (a : CrossingAtom) : ℝ × ℝ := (a.value,a.mass)

theorem Lottery.leafAtoms_erases_selection (Q : Lottery ℝ) (b c : Bool) :
    (Q.leafAtoms b).map CrossingAtom.projection =
      (Q.leafAtoms c).map CrossingAtom.projection := by
  induction Q with
  | pure x => rfl
  | mix p u v hu hv =>
    simp only [Lottery.leafAtoms,List.map_append]
    rw [List.map_map,List.map_map,List.map_map,List.map_map]
    have he (z : ℝ) : CrossingAtom.projection ∘ CrossingAtom.scale z =
        (fun (p : ℝ × ℝ) => (p.1,z*p.2)) ∘ CrossingAtom.projection := rfl
    simp only [he,← List.map_map,hu,hv]

theorem Lottery.crossingAtoms_erases_selection (Q : Lottery ℝ) (cut : ℝ) :
    (Q.crossingAtoms cut).map CrossingAtom.projection =
      (Q.leafAtoms false).map CrossingAtom.projection := by
  induction Q with
  | pure x =>
    rw [Lottery.crossingAtoms]
    split
    · exact (Lottery.pure x).leafAtoms_erases_selection true false
    · rfl
  | mix p u v hu hv =>
    rw [Lottery.crossingAtoms]
    split
    · exact (Lottery.mix p u v).leafAtoms_erases_selection true false
    · simp only [Lottery.leafAtoms,List.map_append]
      rw [List.map_map,List.map_map,List.map_map,List.map_map]
      have he (z : ℝ) : CrossingAtom.projection ∘ CrossingAtom.scale z =
          (fun (p : ℝ × ℝ) => (p.1,z*p.2)) ∘ CrossingAtom.projection := rfl
      simp only [he,← List.map_map,hu,hv]

theorem Lottery.leafAtoms_selected_cap (Q : Lottery ℝ) (b : Bool) :
    ∀ a ∈ Q.leafAtoms b, 0 ≤ a.selected ∧ a.selected ≤ a.mass := by
  induction Q with
  | pure x =>
    intro a h
    simp only [Lottery.leafAtoms,List.mem_singleton] at h
    subst a
    cases b <;> norm_num
  | mix p u v hu hv =>
    intro a h
    simp only [Lottery.leafAtoms,List.mem_append,List.mem_map] at h
    rcases h with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact ⟨mul_nonneg (sub_nonneg.mpr p.property.2) (hu a ha).1,
        mul_le_mul_of_nonneg_left (hu a ha).2 (sub_nonneg.mpr p.property.2)⟩
    · exact ⟨mul_nonneg p.property.1 (hv a ha).1,mul_le_mul_of_nonneg_left (hv a ha).2 p.property.1⟩

theorem Lottery.crossingAtoms_selected_cap (Q : Lottery ℝ) (cut : ℝ) :
    ∀ a ∈ Q.crossingAtoms cut, 0 ≤ a.selected ∧ a.selected ≤ a.mass := by
  induction Q with
  | pure x =>
    rw [Lottery.crossingAtoms]
    split
    · exact (Lottery.pure x).leafAtoms_selected_cap true
    · intro a h
      simp only [List.mem_singleton] at h
      subst a
      norm_num
  | mix p u v hu hv =>
    rw [Lottery.crossingAtoms]
    split
    · exact (Lottery.mix p u v).leafAtoms_selected_cap true
    · intro a h
      simp only [List.mem_append,List.mem_map] at h
      rcases h with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
      · exact ⟨mul_nonneg (sub_nonneg.mpr p.property.2) (hu a ha).1,
          mul_le_mul_of_nonneg_left (hu a ha).2 (sub_nonneg.mpr p.property.2)⟩
      · exact ⟨mul_nonneg p.property.1 (hv a ha).1,mul_le_mul_of_nonneg_left (hv a ha).2 p.property.1⟩

theorem finite_layer_cake_min_maxima {Y I J : Type} [Fintype Y]
    (μ : Law Y) (S : Finset I) (T : Finset J) (a : I → ℝ) (b : J → ℝ)
    (A : I → Y → Bool) (Mup Mdown : J → Y → Bool)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ j ∈ T, 0 ≤ b j) :
    μ.ev (fun y => (∑ i ∈ S, if A i y then a i else 0) *
                    (∑ j ∈ T, if Mup j y && Mdown j y then b j else 0)) ≤
      ∑ i ∈ S, ∑ j ∈ T, a i*b j*
        min (μ.ev (fun y => if A i y then 1 else 0))
            (min (μ.ev (fun y => if Mup j y then 1 else 0))
              (μ.ev (fun y => if Mdown j y then 1 else 0))) := by
  apply (finite_layer_cake_joint_le μ S T a b A (fun j y => Mup j y && Mdown j y) ha hb).trans
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha i hi) (hb j hj))
  apply min_le_min_left
  apply le_min
  · apply ev_mono
    intro y
    cases e₁ : Mup j y <;> cases e₂ : Mdown j y <;> simp [e₁,e₂]
  · apply ev_mono
    intro y
    cases e₁ : Mup j y <;> cases e₂ : Mdown j y <;> simp [e₁,e₂]
end OneExponent

namespace OneExponent
open Finset Real

/-- The conditional maximal estimate at any exact top-prefix breakpoint.
It needs only the selected mass, terminal moment, and the per-atom capacity
constraints. In particular a fractional cut through the stopping mass does not
require a fictitious pre-cut filtration. -/
theorem posterior_max_dominated_at_breakpoint
    (w f take : ℕ → ℝ) (k N : ℕ) (hk : k ≤ N) (fAnti : Antitone f)
    (hw : ∀ i < N, 0 ≤ w i)
    (htake : ∀ i < N, 0 ≤ take i ∧ take i≤w i)
    (hPrefix : 0 < hardyPrefixMass w k)
    (hmass : hardyPrefixMass w k ≤ ∑ i ∈ range N, take i)
    (cut : ℝ) (hmoment : cut*(∑ i ∈ range N, take i) ≤
      ∑ i ∈ range N, take i*f i) :
    cut ≤ hardyWeightedAverage w f k := by
  let opt := fun i => if i<k then w i else 0
  let τ := f k
  have hpoint (i : ℕ) (hi : i ∈ range N) : (take i-opt i)*(f i-τ) ≤ 0 := by
    by_cases hik : i<k
    · rw [show opt i=w i from if_pos hik]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (htake i (mem_range.mp hi)).2) (sub_nonneg.mpr (fAnti hik.le))
    · rw [show opt i=0 from if_neg hik,sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos
        (htake i (mem_range.mp hi)).1 (sub_nonpos.mpr (fAnti (le_of_not_gt hik)))
  have hsum := sum_nonpos hpoint
  have hup : (range N).filter (fun i => i<k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have hOpt : (∑ i ∈ range N, opt i) = hardyPrefixMass w k := by
    unfold opt hardyPrefixMass
    rw [← sum_filter,hup]
  have hLoad : (∑ i ∈ range N, opt i*f i) = hardyPrefixLoad w f k := by
    unfold opt hardyPrefixLoad
    simp only [ite_mul,zero_mul,← sum_filter,hup]
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,hLoad,hOpt] at hsum
  have hτ : hardyPrefixMass w k*τ ≤ hardyPrefixLoad w f k := by
    unfold hardyPrefixMass hardyPrefixLoad
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (fAnti (mem_range.mp hi).le) (hw i ((mem_range.mp hi).trans_le hk))
  rw [hardyWeightedAverage,le_div_iff₀ hPrefix]
  by_cases h : cut ≤ τ
  · exact (mul_le_mul_of_nonneg_right h hPrefix.le).trans (by simpa [mul_comm] using hτ)
  · have he := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr (le_of_not_ge h))
    nlinarith only [hmoment,hsum,he]

end OneExponent

namespace OneExponent
open Finset

theorem rank_signal_true_raw_marginal {N M : ℕ} (x y : ℕ → ℝ)
    (hx : Monotone x) (hy : Monotone y) (hx0 : x 0=0) (hx1 : x N=1)
    (hy0 : y 0=0) (hy1 : y M=1) (i : Fin N) :
    ∑ j : Fin M, (fairRankSignal (commonRankLaw x y hx hy hx0 hx1 hy0 hy1)).prob ((i,j),true) =
      (x (i.val+1)-x i)/2 := by
  change (∑ j : Fin M, (commonRankLaw x y hx hy hx0 hx1 hy0 hy1).prob (i,j)/2) = _
  rw [← sum_div,commonRankLaw_row]

theorem rank_signal_false_raw_marginal {N M : ℕ} (x y : ℕ → ℝ)
    (hx : Monotone x) (hy : Monotone y) (hx0 : x 0=0) (hx1 : x N=1)
    (hy0 : y 0=0) (hy1 : y M=1) (j : Fin M) :
    ∑ i : Fin N, (fairRankSignal (commonRankLaw x y hx hy hx0 hx1 hy0 hy1)).prob ((i,j),false) =
      (y (j.val+1)-y j)/2 := by
  change (∑ i : Fin N, (commonRankLaw x y hx hy hx0 hx1 hy0 hy1).prob (i,j)/2) = _
  rw [← sum_div,commonRankLaw_col]

/-- On a common tag, averaging the two continuation laws gives the two
desired lower bounds simultaneously; the direction stays hidden. -/
theorem rank_signal_posterior_both {N M : ℕ}
    (Q : Law (Fin N × Fin M)) (i : Fin N × Fin M) (h : 0 < Q.prob i)
    (a b c d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    a/2 ≤ ((fairRankSignal Q).prob (i,true)*a+(fairRankSignal Q).prob (i,false)*b)/Q.prob i ∧
    c/2 ≤ ((fairRankSignal Q).prob (i,false)*c+(fairRankSignal Q).prob (i,true)*d)/Q.prob i := by
  change a/2 ≤ (Q.prob i/2*a+Q.prob i/2*b)/Q.prob i ∧
    c/2 ≤ (Q.prob i/2*c+Q.prob i/2*d)/Q.prob i
  constructor <;> rw [le_div_iff₀ h] <;>
    nlinarith [mul_nonneg h.le hb,mul_nonneg h.le hd]

end OneExponent

namespace OneExponent
open Finset Real

/-- Represent any normalized nonnegative finite atom law as a native Lottery. -/
theorem finset_lottery_realization {A : Type} (S : Finset A) (w : A → ℝ)
    (hn : ∀ i ∈ S, 0 ≤ w i) (ht : ∑ i ∈ S, w i=1) :
    ∃ Q : Lottery A, ∀ f : A → ℝ, Q.avg f = ∑ i ∈ S, w i*f i := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty => simp at ht
  | @insert a S ha ih =>
    have hwa := hn a (mem_insert_self _ _)
    have hS (i : A) (hi : i ∈ S) := hn i (mem_insert_of_mem hi)
    rw [sum_insert ha] at ht
    let m := 1-w a
    have hm : ∑ i ∈ S,w i=m := by dsimp [m]; linarith
    have hmn : 0 ≤ m := by rw [← hm]; exact sum_nonneg hS
    have hm1 : m ≤ 1 := by dsimp [m]; linarith
    rcases hmn.eq_or_lt with he | hp
    · have hw1 : w a=1 := by dsimp [m] at he; linarith
      have hrest (i : A) (hi : i ∈ S) : w i = 0 := by
        have h := single_le_sum hS hi
        rw [hm,← he] at h
        exact le_antisymm h (hS i hi)
      refine ⟨.pure a,?_⟩
      intro f
      rw [sum_insert ha, Lottery.avg, hw1, one_mul]
      have hzero : (∑ i ∈ S,w i*f i)=0 :=
        sum_eq_zero (fun i hi => by rw [hrest i hi,zero_mul])
      rw [hzero,add_zero]
    · obtain ⟨Q,hQ⟩ := ih (fun i => w i/m)
        (fun i hi => div_nonneg (hS i hi) hmn) (by rw [← sum_div,hm,div_self hp.ne'])
      let p : Price := ⟨m,hmn,hm1⟩
      refine ⟨.mix p (.pure a) Q,?_⟩
      intro f
      rw [Lottery.avg,Lottery.avg,hQ,sum_insert ha]
      have hma : 1-p.val=w a := by dsimp [p,m]; ring
      rw [hma]
      congr 1
      change m*∑ i ∈ S,w i/m*f i = _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      field_simp [hp.ne']

theorem law_lottery_realization {A : Type} [Fintype A] (μ : Law A) :
    ∃ Q : Lottery A, ∀ f : A → ℝ, Q.avg f = μ.ev f :=
  finset_lottery_realization univ μ.prob (fun i _=>μ.nonneg i) μ.total

/-- Reveal the common cell (the Lottery branch), output the current rank,
and only then choose the direction and corresponding conditional exit word. -/
def hiddenRankWord {n : ℕ} (i : Fin n) : Lottery (Word n × Word n) → Word n
  | .pure z => .emit i (.mix halfPrice z.1 z.2)
  | .mix p u v => .mix p (hiddenRankWord i u) (hiddenRankWord i v)

theorem hiddenRankWord_weakPressure {n : ℕ} (i : Fin n)
    (a : ℝ) (Q : Lottery (Word n × Word n)) :
    (hiddenRankWord i Q).weakPressure a = Q.avg (fun z =>
      (surv (i ≤ ·) (.mix halfPrice z.1 z.2)*surv (· ≤ i) (.mix halfPrice z.1 z.2))^a+
      (z.1.weakPressure a+z.2.weakPressure a)/2) := by
  induction Q with
  | pure z => simp only [hiddenRankWord,Word.weakPressure,Lottery.avg,halfPrice]; ring
  | mix p u v hu hv => simp only [hiddenRankWord,Word.weakPressure,Lottery.avg,hu,hv]

theorem hiddenRankWord_survival {n : ℕ} (i : Fin n) (P : Fin n → Prop) [DecidablePred P]
    (Q : Lottery (Word n × Word n)) :
    surv P (hiddenRankWord i Q) =
      if P i then Q.avg (fun z => (surv P z.1+surv P z.2)/2) else 0 := by
  classical
  induction Q with
  | pure z =>
    by_cases h : P i <;> simp [hiddenRankWord, surv, Lottery.avg,halfPrice,h]
    all_goals ring
  | mix p u v hu hv =>
    simp only [hiddenRankWord,surv,Lottery.avg,hu,hv]
    split <;> simp_all

theorem hiddenRankWord_weakPressure_gain {n : ℕ} (i : Fin n) {a : ℝ}
    (ha : 0 ≤ a) (Q : Lottery (Word n × Word n)) :
    Q.avg (fun z => ((surv (i ≤ ·) z.2*surv (· ≤ i) z.1)/4)^a+
      (z.1.weakPressure a+z.2.weakPressure a)/2) ≤
    (hiddenRankWord i Q).weakPressure a := by
  rw [hiddenRankWord_weakPressure]
  apply avg_mono
  intro z
  apply add_le_add_right
  apply rpow_le_rpow (div_nonneg (mul_nonneg (surv_bounds _ _).1 (surv_bounds _ _).1) (by norm_num)) _ ha
  have h₁ : surv (i ≤ ·) z.2/2 ≤ surv (i ≤ ·) (.mix halfPrice z.1 z.2) := by
    simp only [surv,halfPrice]
    linarith [(surv_bounds (i ≤ ·) z.1).1]
  have h₂ : surv (· ≤ i) z.1/2 ≤ surv (· ≤ i) (.mix halfPrice z.1 z.2) := by
    simp only [surv,halfPrice]
    linarith [(surv_bounds (· ≤ i) z.2).1]
  have h := mul_le_mul h₁ h₂ (div_nonneg (surv_bounds _ _).1 (by norm_num)) (surv_bounds _ _).1
  convert h using 1; ring

end OneExponent

namespace OneExponent
open Finset Real

theorem hiddenRankWord_emittedExpectation {n : ℕ} (i : Fin n)
    (Q : Lottery (Word n × Word n)) (f : List (Fin n) → ℝ) :
    (hiddenRankWord i Q).emittedExpectation f =
      Q.avg (fun z =>
        (z.1.emittedExpectation (fun ys => f (i::ys)) +
          z.2.emittedExpectation (fun ys => f (i::ys)))/2) := by
  induction Q with
  | pure z =>
    simp only [hiddenRankWord, Word.emittedExpectation, Lottery.avg, halfPrice]
    ring
  | mix p u v hu hv => simp only [hiddenRankWord,Word.emittedExpectation,Lottery.avg,hu,hv]

theorem commonRankLaw_ev_left {N M : ℕ} (x y : ℕ → ℝ)
    (hx : Monotone x) (hy : Monotone y) (hx0 : x 0=0) (hx1 : x N=1)
    (hy0 : y 0=0) (hy1 : y M=1) (f : Fin N→ℝ) :
    (commonRankLaw x y hx hy hx0 hx1 hy0 hy1).ev (fun ij => f ij.1) =
      ∑ i : Fin N, (x (i.val+1)-x i)*f i := by
  unfold Law.ev
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [← sum_mul,commonRankLaw_row]

theorem commonRankLaw_ev_right {N M : ℕ} (x y : ℕ → ℝ)
    (hx : Monotone x) (hy : Monotone y) (hx0 : x 0=0) (hx1 : x N=1)
    (hy0 : y 0=0) (hy1 : y M=1) (f : Fin M→ℝ) :
    (commonRankLaw x y hx hy hx0 hx1 hy0 hy1).ev (fun ij => f ij.2) =
      ∑ j : Fin M, (y (j.val+1)-y j)*f j := by
  unfold Law.ev
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [← sum_mul,commonRankLaw_col]

/-- The rank coupling consumes exactly one emitted letter on each path.
Signal branches do not consume horizon. -/
theorem hiddenRankWord_map_shape {n k : ℕ} (i : Fin n) {A : Type}
    (Q : Lottery A) (l r : A→Word n)
    (h : ∀ z, ((l z).pathLength≤k ∧ (l z).distinctNeighbors ∧ (l z).nextSatisfies (· ≠ i)) ∧
                ((r z).pathLength≤k ∧ (r z).distinctNeighbors ∧ (r z).nextSatisfies (· ≠ i))) :
    let W := hiddenRankWord i (Q.map (fun z => (l z,r z)))
    W.pathLength≤k+1 ∧ W.distinctNeighbors ∧ W.nextSatisfies (· = i) := by
  induction Q with
  | pure z =>
    obtain ⟨⟨hl,hlD,hlS⟩,⟨hr,hrD,hrS⟩⟩ := h z
    change (Word.emit i (.mix halfPrice (l z) (r z))).pathLength≤k+1 ∧ _ ∧ _
    exact ⟨by simp only [Word.pathLength]; omega,
      ⟨⟨fun _ => hlS, fun _ => hrS⟩,⟨hlD,hrD⟩⟩,rfl⟩
  | mix p u v hu hv =>
    have hu := hu
    have hv := hv
    dsimp only at hu hv ⊢
    exact ⟨by simp only [Lottery.map,hiddenRankWord,Word.pathLength]; omega,
      ⟨hu.2.1,hv.2.1⟩,⟨fun _=>hu.2.2,fun _=>hv.2.2⟩⟩

/-- Local U3 rank-signal gluing: both raw-exit marginals are exact, with a
certified pressure gain from emitting the current rank before the fair
direction; each supplied subtree may contain its own later ranks/signals. -/
theorem rank_exit_signal_glue {n N M : ℕ} (i : Fin n) {a : ℝ} (ha : 0 ≤ a)
    (x y : ℕ → ℝ) (hx : Monotone x) (hy : Monotone y)
    (hx0 : x 0=0) (hx1 : x N=1) (hy0 : y 0=0) (hy1 : y M=1)
    (left : Fin N→Word n) (right : Fin M→Word n) :
    ∃ W : Word n,
    (∀ g : List (Fin n)→ℝ, W.emittedExpectation g =
      ((∑ j : Fin N, (x (j.val+1)-x j)*(left j).emittedExpectation (fun z => g (i::z)))+
        (∑ j : Fin M, (y (j.val+1)-y j)*(right j).emittedExpectation (fun z => g (i::z))))/2) ∧
    (commonRankLaw x y hx hy hx0 hx1 hy0 hy1).ev (fun ij =>
      ((surv (i ≤ ·) (right ij.2)*surv (· ≤ i) (left ij.1))/4)^a+
      ((left ij.1).weakPressure a+(right ij.2).weakPressure a)/2) ≤ W.weakPressure a ∧
    (∀ k : ℕ,
      (∀ j, (left j).pathLength≤k ∧ (left j).distinctNeighbors ∧ (left j).nextSatisfies (· ≠ i)) →
      (∀ j, (right j).pathLength≤k ∧ (right j).distinctNeighbors ∧ (right j).nextSatisfies (· ≠ i)) →
      W.pathLength≤k+1 ∧ W.distinctNeighbors ∧ W.nextSatisfies (· = i)) := by
  let μ := commonRankLaw x y hx hy hx0 hx1 hy0 hy1
  obtain ⟨Q,hQ⟩ := law_lottery_realization μ
  let V := Q.map (fun ij => (left ij.1,right ij.2))
  refine ⟨hiddenRankWord i V,?_,?_,?_⟩
  · intro g
    rw [hiddenRankWord_emittedExpectation]
    dsimp only [V]
    rw [avg_map,hQ]
    change μ.ev (fun ij =>
      ((left ij.1).emittedExpectation (fun ys => g (i::ys)) +
        (right ij.2).emittedExpectation (fun ys => g (i::ys)))/2) = _
    have he (f h : Fin N × Fin M → ℝ) :
        μ.ev (fun ij => (f ij+h ij)/2) = (μ.ev f+μ.ev h)/2 := by
      unfold Law.ev
      simp only [← mul_div_assoc,sum_add_distrib,mul_add]
      rw [← sum_div,sum_add_distrib]
    rw [he]
    congr 1
    congr 1
    · exact commonRankLaw_ev_left x y hx hy hx0 hx1 hy0 hy1 (fun j => (left j).emittedExpectation (fun ys => g (i::ys)))
    · exact commonRankLaw_ev_right x y hx hy hx0 hx1 hy0 hy1 (fun j => (right j).emittedExpectation (fun ys => g (i::ys)))
  · have h := hiddenRankWord_weakPressure_gain i ha V
    dsimp only [V] at h
    rw [avg_map,hQ] at h
    exact h
  · intro k hl hr
    exact hiddenRankWord_map_shape i Q (fun ij => left ij.1) (fun ij => right ij.2)
      (fun ij => ⟨hl ij.1,hr ij.2⟩)
end OneExponent

namespace OneExponent
open Finset Real

theorem coupon_argmin_policy {T H A Y : Type}
    [Fintype A] [Fintype Y] [DecidableEq H] (history : T → Y → H)
    (legal : T → H → A → Prop) (nonempty : ∀ t h, Nonempty {a : A // legal t h a})
    (μ : Law Y) (pay : T → Y → A → ℝ) :
    ∃ plan : CouponPolicy legal, ∀ t h a, legal t h a →
      couponCellPay history μ pay t h (plan t h).val ≤ couponCellPay history μ pay t h a := by
  classical
  have choice (t : T) (h : H) :
      ∃ a : {a : A // legal t h a}, ∀ b : {a : A // legal t h a},
        couponCellPay history μ pay t h a.val ≤ couponCellPay history μ pay t h b.val := by
    letI := nonempty t h
    obtain ⟨a,ha,hMin⟩ := exists_min_image (univ : Finset {a : A // legal t h a})
      (fun a => couponCellPay history μ pay t h a.val) univ_nonempty
    exact ⟨a,fun b => hMin b (mem_univ b)⟩
  choose plan hplan using choice
  exact ⟨plan,fun t h a ha => hplan t h ⟨a,ha⟩⟩

/-- A fixed signed coupon is spent at most once on any decorated input word. -/
theorem DecoratedCouponWord.one_coupon_per_label {T depth : ℕ}
    (w : DecoratedCouponWord T depth) (l : DyadicCouponLabel depth) :
    (∑ t : Fin T, if w.coupon t=some l then (1:ℝ) else 0) ≤ 1 := by
  classical
  by_cases he : ∃ t, w.coupon t=some l
  · obtain ⟨t,ht⟩ := he
    rw [sum_eq_single t]
    · simp [ht]
    · intro j _ hj
      have hg : w.coupon j ≠ some l := fun h => hj (w.coupon_unique j t l h ht)
      simp [hg]
    · simp
  · push_neg at he
    simp [he]

/-- Clip at one, charging the excess to a real conditional coupon. Zero-mass
histories are allowed and are neither discarded nor normalized. -/
theorem coupon_clip_excess {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (μ : Law Y) (hist : Y → H) (r : H → ℝ) (coupon : Y → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hC : ∀ y, 0 ≤ coupon y)
    (hf : ∀ h, (∑ y ∈ univ.filter (fun y => hist y=h), μ.prob y)*r h ≤
      (∑ y ∈ univ.filter (fun y => hist y=h), μ.prob y)+
      γ*∑ y ∈ univ.filter (fun y => hist y=h), μ.prob y*coupon y) :
    μ.ev (fun y => r (hist y)-min 1 (r (hist y))) ≤ γ*μ.ev coupon := by
  change (∑ y, μ.prob y*(r (hist y)-min 1 (r (hist y)))) ≤ γ*∑ y, μ.prob y*coupon y
  rw [← sum_fiberwise univ hist (fun y => μ.prob y*(r (hist y)-min 1 (r (hist y)))),
    ← sum_fiberwise univ hist (fun y => μ.prob y*coupon y),mul_sum]
  apply sum_le_sum
  intro h _
  let S := univ.filter (fun y => hist y=h)
  have he : (∑ y ∈ S, μ.prob y*(r (hist y)-min 1 (r (hist y)))) =
      (∑ y ∈ S, μ.prob y)*(r h-min 1 (r h)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
  change (∑ y ∈ S, μ.prob y*(r (hist y)-min 1 (r (hist y)))) ≤ γ*∑ y ∈ S, μ.prob y*coupon y
  rw [he]
  by_cases le : r h≤1
  · simp only [min_eq_right le,sub_self,mul_zero]
    exact mul_nonneg hγ (sum_nonneg (fun y _ => mul_nonneg (μ.nonneg y) (hC y)))
  · rw [min_eq_left (le_of_lt (lt_of_not_ge le))]
    have hineq := hf h
    change (∑ y ∈ S, μ.prob y)*r h ≤
      (∑ y ∈ S, μ.prob y)+γ*∑ y ∈ S, μ.prob y*coupon y at hineq
    linarith

theorem clipped_coupon_moment_price {T Y H : Type} [Fintype T] [Fintype Y] [Fintype H]
    [DecidableEq H] (μ : Law Y) (hist : T → Y → H) (r : T → H → ℝ)
    (coupon : T → Y → ℝ) {s γ M : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hr : ∀ t h, 0 ≤ r t h) (hC : ∀ t y, 0 ≤ coupon t y)
    (hOne : ∀ y, ∑ t, coupon t y ≤ 1)
    (hf : ∀ t h, (∑ y ∈ univ.filter (fun y => hist t y=h), μ.prob y)*r t h ≤
      (∑ y ∈ univ.filter (fun y => hist t y=h), μ.prob y)+
      γ*∑ y ∈ univ.filter (fun y => hist t y=h), μ.prob y*coupon t y)
    (hMom : μ.ev (fun y => ∑ t, (min 1 (r t (hist t y)))^(2+s)) ≤ M) :
    μ.ev (fun y => ∑ t, r t (hist t y)) ≤ γ + (Fintype.card T:ℝ)^g_of_s_real s * M^(1/(2+s)) := by
  let R := fun t y => min 1 (r t (hist t y))
  have hi := coupon_u4_moment_to_sum μ R hs hM (fun t y => le_min zero_le_one (hr t _)) hMom
  have hx (t : T) := coupon_clip_excess μ (hist t) (r t) (coupon t) hγ (hC t) (hf t)
  have hsum := sum_le_sum (s := (univ : Finset T)) (fun t _ => hx t)
  have hComm (F : T → Y → ℝ) : μ.ev (fun y => ∑ t, F t y) = ∑ t, μ.ev (F t) := by
    unfold Law.ev
    simp only [mul_sum]
    exact sum_comm
  have hx' : μ.ev (fun y => ∑ t, (r t (hist t y)-R t y)) ≤ γ :=
    calc
      _ ≤ γ*μ.ev (fun y => ∑ t, coupon t y) := by
        rw [hComm,hComm,mul_sum]
        exact hsum
      _ ≤ γ := by
        simpa only [ev_const,mul_one] using mul_le_mul_of_nonneg_left (ev_mono μ hOne) hγ
  have hsplit : μ.ev (fun y => ∑ t, (r t (hist t y)-R t y)) =
      μ.ev (fun y => ∑ t, r t (hist t y))-μ.ev (fun y => ∑ t, R t y) := by
    unfold Law.ev
    simp only [sum_sub_distrib,mul_sub]
  rw [hsplit] at hx'
  linarith
end OneExponent

namespace OneExponent
open Real Finset Filter

inductive ForecastAction (I : Type) where
  | place (label : I)
  | remove (label : I) (positiveBalance : Bool)

def ForecastAction.label {I : Type} : ForecastAction I → I
  | .place i => i
  | .remove i _ => i

structure ForecastBook (I Req : Type) where
  balance : I → ℝ
  requests : List Req

def forecastRemovalEligible {I : Type} (price : I → Price) (width bal : I → ℝ)
    (e : Price) (i : I) (sgn : Bool) : Prop :=
  if sgn then 1 < bal i ∧ e.val-(price i).val ≤ -width i
  else bal i < -1 ∧ (price i).val-e.val ≤ -width i

/-- The choice is a deterministic function of the revealed book and current
prior conditional mean. The request is passed to the pure request policy only
if no outstanding label is eligible for removal. -/
noncomputable def forecastAction {I Req : Type}
    (price : I → Price) (width : I → ℝ)
    (place : List Req → Req → I) (toReq : Price → Req) (B : ForecastBook I Req) (e : Price) :
    ForecastAction I := by
  classical
  exact if h : ∃ j : I × Bool, forecastRemovalEligible price width B.balance e j.1 j.2 then
    .remove (Classical.choose h).1 (Classical.choose h).2
  else .place (place B.requests (toReq e))

theorem forecastAction_removal_safe {I Req : Type}
    (price : I → Price) (width : I → ℝ) (place : List Req → Req → I)
    (toReq : Price → Req) (B : ForecastBook I Req) (e : Price)
    (i : I) (d : Bool) (h : forecastAction price width place toReq B e = .remove i d) :
    forecastRemovalEligible price width B.balance e i d := by
  classical
  unfold forecastAction at h
  split at h
  · rename_i he
    obtain ⟨hi,hd⟩ := ForecastAction.remove.inj h
    rw [← hi,← hd]
    exact Classical.choose_spec he
  · contradiction

theorem forecastAction_place_no_removal {I Req : Type}
    (price : I → Price) (width : I → ℝ) (place : List Req → Req → I)
    (toReq : Price → Req) (B : ForecastBook I Req) (e : Price)
    (i : I) (h : forecastAction price width place toReq B e = .place i) :
    i=place B.requests (toReq e) ∧
      ∀ j d, ¬ forecastRemovalEligible price width B.balance e j d := by
  classical
  unfold forecastAction at h
  split at h
  · contradiction
  · rename_i he
    exact ⟨(ForecastAction.place.inj h).symm, fun j d hd => he ⟨(j,d),hd⟩⟩

noncomputable def ForecastBook.step {I Req : Type} (price : I → Price) (toReq : Price → Req)
    (B : ForecastBook I Req) (e : Price) (A : ForecastAction I) (b : Bool) :
    ForecastBook I Req := by
  classical
  exact ⟨fun i => B.balance i + if A.label=i then bitValue b-(price i).val else 0,
    match A with
    | .place _ => B.requests ++ [toReq e]
    | .remove _ _ => B.requests⟩

theorem forecastBook_step_other {I Req : Type} (price : I → Price) (toReq : Price → Req)
    (B : ForecastBook I Req) (e : Price) (A : ForecastAction I) (b : Bool)
    (i : I) (hi : A.label ≠ i) : (B.step price toReq e A b).balance i=B.balance i := by
  classical
  simp [ForecastBook.step,hi]

theorem forecastBook_removal_no_cross {I Req : Type} (price : I → Price)
    (width : I → ℝ) (toReq : Price → Req)
    (B : ForecastBook I Req) (e : Price) (b : Bool) (i : I) (d : Bool)
    (h : forecastRemovalEligible price width B.balance e i d) :
    if d then 0 < (B.step price toReq e (.remove i d) b).balance i else
      (B.step price toReq e (.remove i d) b).balance i < 0 := by
  classical
  obtain ⟨h₀,h₁⟩ := (price i).property
  cases d <;> cases b <;> simp_all [ForecastBook.step,ForecastAction.label,forecastRemovalEligible,bitValue] <;> linarith

/-- Replayable finite prior-removal bridge. It does not assume that the prior's
reply law remains fixed after changing public prices; it uses Reply's actual
adaptive semantics and the existing finite minimax. -/
theorem upper_bound_from_coupon_priors {s a b c k : ℝ} (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 < k)
    (I : ℕ → Type) [∀ T, Fintype (I T)] [∀ T, Nonempty (I T)]
    (dict : ∀ T, I T → Price)
    (h : ∀ᶠ T : ℕ in atTop, ∀ μ : Law (Reply (toPrices T (dict T))),
      ∃ plan : Node T → I T,
        μ.ev (against (toPrices T (dict T)) plan) ≤
          a*(T:ℝ)^(1/2:ℝ)+b*(L T)^2+
          c*((T:ℝ)^g_of_s_real s*(((k*(L T)^2)*(L T)^(1+s))^(1/(2+s))))) :
    UpperBound s := by
  apply upper_bound_from_realized_coupon_charge hs ha hb hc hk
  filter_upwards [h] with T hT
  exact adaptive_minimax _ hT

end OneExponent

namespace OneExponent
open Finset

section FiniteExit

variable {Y H I : Type} [Fintype Y]

def historyFiberMass [DecidableEq H] (μ : Law Y) (obs : Y → H) (h : H) : ℝ :=
  ∑ y ∈ univ.filter (fun y => obs y=h), μ.prob y

def historyFiberLaw [DecidableEq H] (μ : Law Y) (obs : Y → H) (h : H)
    (hp : 0 < historyFiberMass μ obs h) : Law Y where
  prob y := if obs y=h then μ.prob y/historyFiberMass μ obs h else 0
  nonneg y := by split; exact div_nonneg (μ.nonneg y) hp.le; exact le_rfl
  total := by
    rw [← sum_filter, ← sum_div]
    exact div_self hp.ne'

theorem historyFiberMultiply [DecidableEq H] (μ : Law Y) (obs : Y → H) (h : H)
    (hp : 0 < historyFiberMass μ obs h) (f : Y → ℝ) :
    historyFiberMass μ obs h*(historyFiberLaw μ obs h hp).ev f =
      ∑ y ∈ univ.filter (fun y => obs y=h), μ.prob y*f y := by
  unfold Law.ev
  simp only [historyFiberLaw,ite_mul,zero_mul,div_mul_eq_mul_div]
  rw [← sum_filter, ← sum_div,mul_comm,div_mul_cancel₀ _ hp.ne']

/-- Zero-mass histories can be omitted without assuming positivity of the
complete decorated prior. The explicit positivity guard is local. -/
theorem historyDisintegration [Fintype H] [DecidableEq H] (μ : Law Y)
    (obs : Y → H) (f : Y → ℝ) :
    μ.ev f = ∑ h, if hp : 0 < historyFiberMass μ obs h then
      historyFiberMass μ obs h*(historyFiberLaw μ obs h hp).ev f else 0 := by
  unfold Law.ev
  rw [← sum_fiberwise univ obs]
  apply sum_congr rfl
  intro h _
  split
  · symm
    exact historyFiberMultiply μ obs h _ f
  · rename_i hp
    have hz : historyFiberMass μ obs h=0 :=
      le_antisymm (le_of_not_gt hp) (sum_nonneg (fun i _ => μ.nonneg i))
    apply sum_eq_zero
    intro i hi
    have hh : μ.prob i ≤ historyFiberMass μ obs h := single_le_sum (fun y _ => μ.nonneg y) hi
    rw [hz] at hh
    rw [le_antisymm hh (μ.nonneg i),zero_mul]

/-- Refining an entry observation by a lawful exit observation gives exactly
the same posterior as directly conditioning on that exit. No information is
taken from the post-exit continuation. -/
theorem history_nested_conditioning [DecidableEq H] [DecidableEq I]
    (μ : Law Y) (fine : Y → I) (coarse : I → H) (i : I)
    (hE : 0 < historyFiberMass μ fine i)
    (hA : 0 < historyFiberMass μ (coarse ∘ fine) (coarse i))
    (hC : 0 < historyFiberMass
      (historyFiberLaw μ (coarse ∘ fine) (coarse i) hA) fine i) :
    historyFiberLaw (historyFiberLaw μ (coarse ∘ fine) (coarse i) hA) fine i hC =
      historyFiberLaw μ fine i hE := by
  have he : historyFiberMass (historyFiberLaw μ (coarse ∘ fine) (coarse i) hA) fine i =
      historyFiberMass μ fine i / historyFiberMass μ (coarse ∘ fine) (coarse i) := by
    unfold historyFiberMass
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro y hy
    simp [historyFiberLaw, historyFiberMass,(mem_filter.mp hy).2]
  have hEq : ∀ y, (historyFiberLaw (historyFiberLaw μ (coarse ∘ fine) (coarse i) hA) fine i hC).prob y =
      (historyFiberLaw μ fine i hE).prob y := by
    intro y
    by_cases h : fine y=i
    · change (if fine y=i then
          (historyFiberLaw μ (coarse ∘ fine) (coarse i) hA).prob y /
          historyFiberMass (historyFiberLaw μ (coarse ∘ fine) (coarse i) hA) fine i else 0) =
          (if fine y=i then μ.prob y/historyFiberMass μ fine i else 0)
      rw [if_pos h,if_pos h]
      change (if coarse (fine y)=coarse i then μ.prob y/historyFiberMass μ (coarse ∘ fine) (coarse i) else 0) /
          historyFiberMass (historyFiberLaw μ (coarse ∘ fine) (coarse i) hA) fine i = _
      rw [if_pos (congrArg coarse h),he]
      field_simp [hA.ne',hE.ne']
    · simp [historyFiberLaw,h]
  have ext (a b : Law Y) (h : a.prob=b.prob) : a=b := by
    cases a; cases b; cases h; rfl
  exact ext _ _ (funext hEq)

end FiniteExit

section PredictableRunExit

variable {Y H A : Type}

def prefixAgrees (obs : ℕ → Y → H) (x y : Y) (k : ℕ) : Prop :=
  ∀ j ≤ k, obs j x=obs j y

/-- First selected arrival after a start, finite exceptional exit T when no
such request exists. Selection depends only on the revealed history. -/
noncomputable def nextSelected (obs : ℕ → Y → H) (keep : ℕ → H → Prop)
    (start T : ℕ) (x : Y) : ℕ := by
  classical
  exact if h : ∃ j, start≤j ∧ j<T ∧ keep j (obs j x) then Nat.find h else T

theorem nextSelected_spec (obs : ℕ → Y → H) (keep : ℕ → H → Prop)
    (start T : ℕ) (x : Y) :
    let j := nextSelected obs keep start T x
    j ≤ T ∧ (j < T → start ≤ j ∧ keep j (obs j x)) ∧
      ∀ i, start ≤ i → i < j → ¬ keep i (obs i x) := by
  classical
  unfold nextSelected
  split
  · rename_i he
    have hs := Nat.find_spec he
    exact ⟨hs.2.1.le,fun _ => ⟨hs.1,hs.2.2⟩,fun i hi hil hk => Nat.find_min he hil
      ⟨hi,hil.trans hs.2.1,hk⟩⟩
  · rename_i he
    exact ⟨le_rfl,fun h => False.elim (lt_irrefl _ h),fun i hi ht hk => he ⟨i,hi,ht,hk⟩⟩

theorem nextSelected_is_stopping (obs : ℕ → Y → H) (keep : ℕ → H → Prop)
    (start T : ℕ) (x y : Y)
    (h : prefixAgrees obs x y (nextSelected obs keep start T x)) :
    nextSelected obs keep start T y = nextSelected obs keep start T x := by
  let j := nextSelected obs keep start T x
  let k := nextSelected obs keep start T y
  have hj := nextSelected_spec obs keep start T x
  have hk := nextSelected_spec obs keep start T y
  apply le_antisymm
  · by_contra! H
    have hjlt : j<T := lt_of_lt_of_le H hk.1
    have ht := (hj.2.1 hjlt).2
    rw [show obs j x=obs j y from h j le_rfl] at ht
    exact (hk.2.2 j (hj.2.1 hjlt).1 H) ht
  · by_contra! H
    have hklt : k<T := lt_of_lt_of_le H hj.1
    have ht := (hk.2.1 hklt).2
    rw [← h k H.le] at ht
    exact (hj.2.2 k (hk.2.1 hklt).1 H) ht

/-- Actual run exit: first later selected request of a different parent rank,
or certified termination. No previous post-exit raw request is consulted. -/
noncomputable def runExit (obs : ℕ → Y → H) (keep : ℕ → H → Prop) (rank : ℕ → H → A)
    (a : A) (start T : ℕ) (x : Y) : ℕ :=
  nextSelected obs (fun j h => keep j h ∧ rank j h≠a) start T x

theorem runExit_is_stopping (obs : ℕ → Y → H) (keep : ℕ → H → Prop) (rank : ℕ → H → A)
    (a : A) (start T : ℕ) (x y : Y)
    (h : prefixAgrees obs x y (runExit obs keep rank a start T x)) :
    runExit obs keep rank a start T y=runExit obs keep rank a start T x :=
  nextSelected_is_stopping obs _ start T x y h

end PredictableRunExit
end OneExponent

namespace OneExponent

section ExitFingerprint
variable {Y H A : Type}

/-- The stored observed vector, without requests at times after the cutoff. -/
def observedVector (obs : ℕ → Y → H) (T k : ℕ) (y : Y) :
    Fin (T+1) → Option H := fun j => if j.val ≤ k then some (obs j.val y) else none

theorem observedVector_eq_iff (obs : ℕ → Y → H) (T k : ℕ) (hk : k≤T) (x y : Y) :
    observedVector obs T k x = observedVector obs T k y ↔ prefixAgrees obs x y k := by
  constructor
  · intro h j hj
    have h₁ : j<T+1 := by omega
    have he := congrFun h (⟨j,h₁⟩ : Fin (T+1))
    change (if j≤k then some (obs j x) else none) = (if j≤k then some (obs j y) else none) at he
    rw [if_pos hj,if_pos hj] at he
    exact Option.some.inj he
  · intro h
    funext j
    by_cases hj : j.val ≤ k
    · simp [observedVector,hj,h _ hj]
    · simp [observedVector,hj]

def stoppedFingerprint (obs : ℕ → Y → H) (T : ℕ) (exit : Y→ℕ) (x : Y) :
    ℕ × (Fin (T+1) → Option H) :=
  (exit x, observedVector obs T (exit x) x)

/-- The stopped observation's fiber is exactly its fixed-time prefix fiber.
Thus a hidden rank signal sampled from this atom reveals no part of the
continuation beyond the true run exit. -/
theorem runExit_fingerprint_fiber (obs : ℕ → Y → H) (keep : ℕ → H → Prop)
    (rank : ℕ → H → A) (a : A) (start T : ℕ) (x y : Y) :
    let exit := runExit obs keep rank a start T
    stoppedFingerprint obs T exit x = stoppedFingerprint obs T exit y ↔
      observedVector obs T (exit x) x = observedVector obs T (exit x) y := by
  intro exit
  have hb : exit x ≤ T := (nextSelected_spec obs _ start T x).1
  constructor
  · intro h
    have ha := congrArg Prod.fst h
    change exit x = exit y at ha
    have hv := congrArg Prod.snd h
    change observedVector obs T (exit x) x = observedVector obs T (exit y) y at hv
    rwa [← ha] at hv
  · intro h
    have hp := (observedVector_eq_iff obs T _ hb x y).1 h
    have he : exit y=exit x := runExit_is_stopping obs keep rank a start T x y hp
    unfold stoppedFingerprint
    rw [he,h]

end ExitFingerprint
end OneExponent

namespace OneExponent
open Finset

section Marginal
variable {T H A Y : Type} [Fintype T] [Fintype A] [DecidableEq A]
variable (legal : T→H→A→Prop)

/-- Marginalizing over history policies leaves a deterministic fractional
assignment, not a run-dependent mixed forecast. -/
def couponPolicyMarginal (Q : Lottery (CouponPolicy legal)) (t : T) (h : H) : Law A where
  prob a := Q.avg (fun π => if (π t h).val=a then 1 else 0)
  nonneg a := le_avg Q (fun _ => by split <;> norm_num)
  total := by
    rw [← avg_finset]
    have he : (fun π : CouponPolicy legal => ∑ i,
      if (π t h).val=i then (1:ℝ) else 0) = (fun _=>1) := by
      funext π
      simp
    rw [he,avg_const]

omit [Fintype T] in
theorem couponPolicyMarginal_legal (Q : Lottery (CouponPolicy legal)) (t : T) (h : H) (a : A)
    (hIllegal : ¬legal t h a) : (couponPolicyMarginal legal Q t h).prob a=0 := by
  have he : (fun π : CouponPolicy legal => if (π t h).val=a then (1:ℝ) else 0) = fun _=>0 := by
    funext π
    have hn : (π t h).val≠a := fun hh => hIllegal (hh ▸ (π t h).property)
    simp [hn]
  change Q.avg (fun π : CouponPolicy legal => if (π t h).val=a then 1 else 0)=0
  rw [he,avg_const]

theorem couponPolicyMarginal_pay (history : T→Y→H) (pay : T→Y→A→ℝ)
    (Q : Lottery (CouponPolicy legal)) (y : Y) :
    Q.avg (fun π => couponPolicyPay history legal pay π y) =
      ∑ t, (couponPolicyMarginal legal Q t (history t y)).ev (pay t y) := by
  unfold couponPolicyPay
  rw [avg_finset Q univ]
  apply sum_congr rfl
  intro t _
  unfold Law.ev
  change Q.avg (fun π => pay t y (π t (history t y)).val) =
    ∑ a, Q.avg (fun π => if (π t (history t y)).val=a then 1 else 0)*pay t y a
  have he (a : A) :
      Q.avg (fun π => if (π t (history t y)).val=a then 1 else 0)*pay t y a =
      Q.avg (fun π => (if (π t (history t y)).val=a then 1 else 0)*pay t y a) := by
    rw [mul_comm _ (pay t y a), ← avg_mul]
    apply congrArg Q.avg
    funext π
    ring
  simp_rw [he]
  rw [← avg_finset Q univ]
  apply congrArg Q.avg
  funext π
  simp [ite_mul]
end Marginal

def rootSignedCoupon (depth : ℕ) (d : Bool) : DyadicCouponLabel depth :=
  ⟨⟨0,by omega⟩,⟨0,by norm_num⟩,d⟩

theorem rootSignedCoupon_legal {T depth : ℕ} (w : DecoratedCouponWord T depth)
    (t : Fin T) (d : Bool) : w.legalAt t (rootSignedCoupon depth d) := by
  unfold DecoratedCouponWord.legalAt rootSignedCoupon
  apply Fin.ext
  have hh := (dyadicCell ⟨0,by omega⟩ (w.request t)).isLt
  norm_num at hh ⊢

theorem rootSignedCoupon_survives {T depth : ℕ} (w : DecoratedCouponWord T depth)
    (t : Fin T) (d : Bool) : w.directionSurvives t (rootSignedCoupon depth d) := by
  intro j _
  have he := Fin.ext_iff.mp (rootSignedCoupon_legal w j d)
  change 0 = (dyadicCell ⟨0,by omega⟩ (w.request j)).val at he
  cases d <;> simp [rootSignedCoupon,← he]

theorem rootSignedCoupon_pay {T depth : ℕ} (w : DecoratedCouponWord T depth)
    (t : Fin T) (d : Bool) (γ : ℝ) :
    w.payAt γ t (rootSignedCoupon depth d) =
      1+γ*(if w.coupon t=some (rootSignedCoupon depth d) then 1 else 0) := by
  classical
  unfold DecoratedCouponWord.payAt
  dsimp only
  rw [if_pos (rootSignedCoupon_survives w t d)]
  simp only [rootSignedCoupon,pow_zero,inv_one,div_one]
  split <;> ring

end OneExponent

namespace OneExponent
open Real

def transferWidth (l : ℕ) : ℝ := ((2:ℝ)^l)⁻¹

theorem transferWidth_pos (l : ℕ) : 0 < transferWidth l := by
  unfold transferWidth
  positivity

theorem transferWidth_next (l : ℕ) : transferWidth (l+1)=transferWidth l/2 := by
  simp [transferWidth, pow_succ, div_eq_mul_inv,mul_inv_rev]
  ring

/-- Real predictable finest-level selection from the current conditional
survival and coupon tables. The finer sign must spend a coupon with the
quantitative lower probability in Appendix B. -/
theorem finest_selected_coupon_level (L : ℕ) (S C : ℕ→Bool→ℝ)
    {R γ : ℝ} (hγ : 0 < γ) (hR : R ≤ 1) (hLarge : 4*transferWidth L≤R)
    (hS : ∀ l d, S l d≤1) (hRoot : ∀ d, S 0 d=1)
    (hPrice : ∀ l≤L, ∀ d, R≤transferWidth l*S l d+γ*C l d/transferWidth l) :
    ∃ l < L, (∀ d, R/(2*transferWidth l)≤S l d) ∧
      ∃ d, S (l+1) d < R/transferWidth l ∧ R*transferWidth l/(4*γ)≤C (l+1) d := by
  classical
  let good := fun l => R/(2*transferWidth l)≤S l true ∧ R/(2*transferWidth l)≤S l false
  have hgood : good 0 := by
    dsimp [good,transferWidth]
    rw [hRoot,hRoot]
    norm_num
    linarith
  have hfail : ¬good L := by
    intro h
    have H := (div_le_iff₀ (by have := transferWidth_pos L; positivity :
      0 < 2*transferWidth L)).mp h.1
    have hw := transferWidth_pos L
    have hm := mul_le_mul_of_nonneg_right (hS L true) (by positivity : 0 ≤ 2*transferWidth L)
    nlinarith
  let l := Nat.findGreatest good L
  have hl : l≤L := Nat.findGreatest_le L
  have hg : good l := Nat.findGreatest_spec (Nat.zero_le L) hgood
  have hlt : l<L := lt_of_le_of_ne hl (fun h => by rw [h] at hg; exact hfail hg)
  have hnext : ¬ good (l+1) := fun h => by
    have H := Nat.le_findGreatest (by omega : l+1≤L) h
    change l+1≤l at H
    omega
  refine ⟨l,hlt,?_ ,?_⟩
  · intro d
    cases d
    · exact hg.2
    · exact hg.1
  · have hh : ∃ d, S (l+1) d < R/(2*transferWidth (l+1)) := by
      by_cases h : R/(2*transferWidth (l+1))≤S (l+1) true
      · exact ⟨false,lt_of_not_ge (fun hb => hnext ⟨h,hb⟩)⟩
      · exact ⟨true,lt_of_not_ge h⟩
    obtain ⟨d,hd⟩ := hh
    have he := hPrice (l+1) (by omega) d
    rw [transferWidth_next] at hd he
    have hratio : 2*(transferWidth l/2)=transferWidth l := by ring
    rw [hratio] at hd
    exact ⟨d,hd,finer_coupon_forced (transferWidth_pos l) hγ hd he⟩

end OneExponent

noncomputable section
namespace OneExponent
open Finset

/-- Deterministic exact sorting including ties, via a lexicographic lift. -/
theorem descending_rank_order {A : Type} [Fintype A] (score : A → ℝ) :
    ∃ e : Fin (Fintype.card A) ≃ A, Antitone (score ∘ e) := by
  classical
  let idx := Fintype.equivFin A
  let key : A → ℝ ×ₗ Fin (Fintype.card A) := fun a => toLex (-score a,idx a)
  have hkey : Function.Injective key := by
    intro a b hab
    exact idx.injective (congrArg (fun z => (ofLex z).2) hab)
  letI : LinearOrder A := LinearOrder.lift' key hkey
  let e := Fintype.orderIsoFinOfCardEq A rfl
  refine ⟨e.toEquiv,?_⟩
  intro i j hij
  have h : key (e i) ≤ key (e j) := e.monotone hij
  change toLex (-score (e i),idx (e i)) ≤ toLex (-score (e j),idx (e j)) at h
  have hp := (Prod.Lex.toLex_le_toLex'.mp h).1
  change -score (e i) ≤ -score (e j) at hp
  exact neg_le_neg_iff.mp hp

/-- Finite cdf of the atom masses in a specified order, constant beyond
the last atom. -/
def rankedCDF {A : Type} [Fintype A] (μ : Law A) (e : Fin (Fintype.card A) ≃ A) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if h : i<Fintype.card A then μ.prob (e ⟨i,h⟩) else 0

theorem rankedCDF_step {A : Type} [Fintype A] (μ : Law A) (e : Fin (Fintype.card A) ≃ A)
    (i : Fin (Fintype.card A)) :
    rankedCDF μ e (i.val+1)-rankedCDF μ e i.val = μ.prob (e i) := by
  unfold rankedCDF
  rw [sum_range_succ, dif_pos i.isLt, add_sub_cancel_left]

theorem rankedCDF_mono {A : Type} [Fintype A] (μ : Law A) (e : Fin (Fintype.card A) ≃ A) :
    Monotone (rankedCDF μ e) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold rankedCDF
  rw [sum_range_succ]
  apply le_add_of_nonneg_right
  split
  · apply μ.nonneg
  · exact le_rfl

theorem rankedCDF_total {A : Type} [Fintype A] (μ : Law A) (e : Fin (Fintype.card A) ≃ A) :
    rankedCDF μ e (Fintype.card A)=1 := by
  unfold rankedCDF
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i<Fintype.card A then μ.prob (e ⟨i,h⟩) else 0)]
  simp only [Fin.isLt,dif_pos]
  exact (Fintype.sum_equiv e (μ.prob ∘ e) μ.prob (fun _ => rfl)).trans μ.total

theorem sorted_exit_signal_exists {n : ℕ} (i : Fin n) {a : ℝ} (ha : 0 ≤ a)
    {A : Type} [Fintype A] (μ : Law A) (q : A→Word n) :
    ∃ (downOrder upOrder : Fin (Fintype.card A) ≃ A) (W : Word n),
      Antitone (fun j => surv (· ≤ i) (q (downOrder j))) ∧
      Antitone (fun j => surv (i ≤ ·) (q (upOrder j))) ∧
      (∀ g : List (Fin n)→ℝ, W.emittedExpectation g =
        μ.ev (fun e => (q e).emittedExpectation (fun z=>g (i::z)))) ∧
      (commonRankLaw (rankedCDF μ downOrder) (rankedCDF μ upOrder)
        (rankedCDF_mono μ downOrder) (rankedCDF_mono μ upOrder) (by simp [rankedCDF])
        (rankedCDF_total μ downOrder) (by simp [rankedCDF]) (rankedCDF_total μ upOrder)).ev
          (fun z => ((surv (i ≤ ·) (q (upOrder z.2)) *
            surv (· ≤ i) (q (downOrder z.1)))/4)^a) +
        μ.ev (fun e => (q e).weakPressure a) ≤ W.weakPressure a ∧
      (∀ k : ℕ, (∀ e, (q e).pathLength≤k ∧ (q e).distinctNeighbors ∧ (q e).nextSatisfies (· ≠ i)) →
        W.pathLength≤k+1 ∧ W.distinctNeighbors ∧ W.nextSatisfies (· = i)) := by
  obtain ⟨de,hd⟩ := descending_rank_order (fun e => surv (· ≤ i) (q e))
  obtain ⟨ue,hu⟩ := descending_rank_order (fun e => surv (i ≤ ·) (q e))
  let x := rankedCDF μ de
  let y := rankedCDF μ ue
  have hx0 : x 0=0 := by simp [x,rankedCDF]
  have hy0 : y 0=0 := by simp [y,rankedCDF]
  let L := commonRankLaw x y (rankedCDF_mono μ de) (rankedCDF_mono μ ue)
    hx0 (rankedCDF_total μ de) hy0 (rankedCDF_total μ ue)
  obtain ⟨W,hRaw,hPressure,hShape⟩ := rank_exit_signal_glue i ha x y
    (rankedCDF_mono μ de) (rankedCDF_mono μ ue) hx0 (rankedCDF_total μ de) hy0
    (rankedCDF_total μ ue) (q ∘ de) (q ∘ ue)
  have hPerm (e : Fin (Fintype.card A) ≃ A) (f : A→ℝ) :
      ∑ j, (rankedCDF μ e (j.val+1)-rankedCDF μ e j.val)*f (e j) = μ.ev f := by
    simp_rw [rankedCDF_step]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  refine ⟨de,ue,W,hd,hu,?_,?_,?_⟩
  · intro g
    rw [hRaw g]
    change ((∑ j, (rankedCDF μ de (j.val+1)-rankedCDF μ de j.val)*(q (de j)).emittedExpectation
      (fun ys => g (i::ys)))+(∑ j, (rankedCDF μ ue (j.val+1)-rankedCDF μ ue j.val)*(q (ue j)).emittedExpectation
      (fun ys => g (i::ys))))/2 = _
    rw [hPerm de (fun z => (q z).emittedExpectation (fun ys => g (i::ys))),
      hPerm ue (fun z => (q z).emittedExpectation (fun ys => g (i::ys)))]
    ring
  · change L.ev (fun z => ((surv (i ≤ ·) (q (ue z.2))*surv (· ≤ i) (q (de z.1)))/4)^a) +
      μ.ev (fun e => (q e).weakPressure a) ≤ _
    change L.ev (fun z => ((surv (i ≤ ·) (q (ue z.2))*surv (· ≤ i) (q (de z.1)))/4)^a+
        ((q (de z.1)).weakPressure a+(q (ue z.2)).weakPressure a)/2) ≤ _ at hPressure
    have hSplit (f h : Fin (Fintype.card A)×Fin (Fintype.card A) → ℝ) :
        L.ev (fun z => f z+h z) = L.ev f+L.ev h := by
      unfold Law.ev
      simp only [mul_add,sum_add_distrib]
    rw [hSplit] at hPressure
    apply (le_of_eq ?_).trans hPressure
    congr 1
    have hDiv (f h : Fin (Fintype.card A)×Fin (Fintype.card A) → ℝ) :
        L.ev (fun z => (f z+h z)/2) = (L.ev f+L.ev h)/2 := by
      unfold Law.ev
      simp only [← mul_div_assoc,sum_add_distrib,mul_add]
      rw [← sum_div,sum_add_distrib]
    rw [hDiv]
    have hD := commonRankLaw_ev_left x y (rankedCDF_mono μ de) (rankedCDF_mono μ ue) hx0
      (rankedCDF_total μ de) hy0 (rankedCDF_total μ ue) (fun j => (q (de j)).weakPressure a)
    have hU := commonRankLaw_ev_right x y (rankedCDF_mono μ de) (rankedCDF_mono μ ue) hx0
      (rankedCDF_total μ de) hy0 (rankedCDF_total μ ue) (fun j => (q (ue j)).weakPressure a)
    change L.ev (fun ij => (q (de ij.1)).weakPressure a)=_ at hD
    change L.ev (fun ij => (q (ue ij.2)).weakPressure a)=_ at hU
    rw [hD,hU]
    change _ = ((∑ j, (rankedCDF μ de (j.val+1)-rankedCDF μ de j.val)*(q (de j)).weakPressure a)+
      (∑ j, (rankedCDF μ ue (j.val+1)-rankedCDF μ ue j.val)*(q (ue j)).weakPressure a))/2
    rw [hPerm de (fun z => (q z).weakPressure a),hPerm ue (fun z => (q z).weakPressure a)]
    ring

  · intro k hk
    exact hShape k (fun j => hk (de j)) (fun j => hk (ue j))

end OneExponent

namespace OneExponent
open Finset

theorem sum_Ico_of_balance {T : ℕ} (B X : ℕ → ℝ)
    (hStep : ∀ t < T, B (t+1)=B t+X t) (a b : ℕ) (ha : a≤b) (hb : b≤T) :
    (∑ t ∈ Ico a b, X t)=B b-B a := by
  have h (t : ℕ) (ht : t∈Ico a b) : X t=B (t+1)-B t := by
    have hs := hStep t ((mem_Ico.mp ht).2.trans_le hb)
    linarith
  calc
    (∑ t ∈ Ico a b, X t) = ∑ t ∈ Ico a b, (B (t+1)-B t) := sum_congr rfl h
    _ = _ := sum_Ico_sub B ha

/-- A balance's last active stretch converts a simultaneous interval-deficit
certificate into a terminal charge. Only later surviving placements pay
drift; the opening crossing is charged exactly once. -/
theorem terminal_stretch_charge {T : ℕ} (B X : ℕ → ℝ) (Rem Opp Place Surv : ℕ → Prop)
    [DecidablePred Opp] [DecidablePred Place] [DecidablePred Surv]
    (width Ψ : ℝ) (hWidth : 0≤width) (hΨ : 0≤Ψ)
    (h0 : B 0≤1)
    (hStep : ∀ t < T, B (t+1)=B t+X t)
    (hUnit : ∀ t < T, X t≤1)
    (hRem : ∀ t, Rem t → 1 < |B t|) (hOpp : ∀ t, Opp t → B t < -1)
    (hKeep : ∀ k<T, ¬Rem k → (∀ j, k<j → j≤T → 1<B j) →
      ∀ j, k<j → j<T → Place j → Surv j)
    (hDef : ∀ a≤T,
      (∑ j ∈ Ico a T, if Opp j then 0 else X j) ≤
        (∑ j ∈ Ico a T, if Place j then 3*width else 0) + Ψ) :
    B T ≤ 2+ (∑ j ∈ range T, if Surv j then 3*width else 0) + Ψ := by
  by_cases hBig : 1 < B T
  · obtain ⟨k,hk,ho,hB,hl⟩ :=
      forecast_stretch_starts_with_placement B X Rem Opp h0 hBig hStep hUnit hRem hOpp
    have hd := hDef (k+1) (by omega)
    have hNo : (∑ j ∈ Ico (k+1) T, if Opp j then 0 else X j) =
        ∑ j ∈ Ico (k+1) T, X j := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨ha,hb⟩ := mem_Ico.mp hj
      exact if_neg (hl j (by omega) hb.le).2
    have hDom : (∑ j ∈ Ico (k+1) T, if Place j then 3*width else 0) ≤
        ∑ j ∈ range T, if Surv j then 3*width else 0 := by
      calc
        _ ≤ ∑ j ∈ Ico (k+1) T, if Surv j then 3*width else 0 := by
          apply sum_le_sum
          intro j hj
          obtain ⟨ha,hb⟩ := mem_Ico.mp hj
          by_cases hr : Place j
          · rw [if_pos hr,if_pos (hKeep k hk ho (fun j h₁ h₂ => (hl j h₁ h₂).1) j (by omega) hb hr)]
          · rw [if_neg hr]
            split <;> linarith
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
          (fun j _ _ => by split <;> linarith)
    rw [hNo, sum_Ico_of_balance B X hStep (k+1) T (by omega) le_rfl] at hd
    linarith
  · have hh : 0 ≤ ∑ j ∈ range T, if Surv j then 3*width else 0 :=
      sum_nonneg (fun j _ => by split <;> linarith)
    linarith
end OneExponent

namespace OneExponent
open Finset Real

/-- A causal tower of exit laws. Each continuation is selected by its own
local exit atom; future ranks are not prefetched. -/
inductive RankedRunTree (n : ℕ) : Type
  | stop : RankedRunTree n
  | run (i : Fin n) (b : ℕ) (μ : Law (Fin b)) (child : Fin b → RankedRunTree n)
      (localCharge : ℝ) : RankedRunTree n

def RankedRunTree.ev {n : ℕ} : RankedRunTree n → (List (Fin n)→ℝ) → ℝ
  | .stop, f => f []
  | .run i _ μ child _, f => μ.ev (fun e => (child e).ev (fun z => f (i::z)))

def RankedRunTree.charge {n : ℕ} : RankedRunTree n → ℝ
  | .stop => 0
  | .run _ _ μ child c => c + μ.ev (fun e => (child e).charge)

def RankedRunTree.surv {n : ℕ} (t : RankedRunTree n) (P : Fin n→Prop) [DecidablePred P] : ℝ :=
  t.ev (fun z => if ∀ y∈z, P y then 1 else 0)

def rankLaw {A : Type} [Fintype A] (μ : Law A) (d u : Fin (Fintype.card A) ≃ A) :
    Law (Fin (Fintype.card A) × Fin (Fintype.card A)) :=
  commonRankLaw (rankedCDF μ d) (rankedCDF μ u) (rankedCDF_mono μ d) (rankedCDF_mono μ u)
    (by simp [rankedCDF]) (rankedCDF_total μ d) (by simp [rankedCDF]) (rankedCDF_total μ u)

def RankedRunTree.valid {n : ℕ} (a : ℝ) :
    RankedRunTree n → (Fin n→Prop) → ℕ → Prop
  | .stop, _, _ => True
  | .run i b μ child c, P, k => P i ∧
    (∃ m<k, ∀ e, (child e).valid a (· ≠ i) m) ∧
    ∀ (de ue : Fin (Fintype.card (Fin b)) ≃ Fin b),
      Antitone (fun j => (child (de j)).surv (· ≤ i)) →
      Antitone (fun j => (child (ue j)).surv (i ≤ ·)) →
      c ≤ (rankLaw μ de ue).ev (fun z =>
        (((child (ue z.2)).surv (i ≤ ·) * (child (de z.1)).surv (· ≤ i))/4)^a)

theorem Word.nextSatisfies_weaken {n : ℕ} (w : Word n) {P Q : Fin n→Prop}
    (h : w.nextSatisfies P) (hi : ∀ j, P j→Q j) : w.nextSatisfies Q := by
  induction w with
  | stop => trivial
  | emit i w ih => exact hi i h
  | mix p u v hu hv =>
    exact ⟨fun hp=>hu (h.1 hp),fun hp=>hv (h.2 hp)⟩

/-- Every bounded causal run tower whose local charges have the certified
rank-overlap bound admits a single native run word; total charge is
bounded by its pressure. -/
theorem rankedRunTree_replay_pressure {n : ℕ} (t : RankedRunTree n) {a : ℝ} (ha : 0≤a) :
    ∀ (P : Fin n→Prop) (k : ℕ), t.valid a P k →
    ∃ W : Word n, (∀ f, W.emittedExpectation f=t.ev f) ∧
      W.pathLength≤k ∧ W.distinctNeighbors ∧ W.nextSatisfies P ∧
      t.charge ≤ W.weakPressure a := by
  induction t with
  | stop =>
    intro P k h
    exact ⟨.stop, fun f => rfl, Nat.zero_le _, trivial, trivial, le_rfl⟩
  | run i b μ child c ih =>
    intro P k h
    obtain ⟨hi,⟨m,hm,hchild⟩,hLocal⟩ := h
    choose q hq using fun e => ih e (· ≠ i) m (hchild e)
    obtain ⟨de,ue,W,hd,hu,hraw,hpress,hshape⟩ := sorted_exit_signal_exists i ha μ q
    obtain ⟨hLen,hDist,hNext⟩ := hshape m (fun e => ⟨(hq e).2.1,(hq e).2.2.1,(hq e).2.2.2.1⟩)
    refine ⟨W,?_, by omega,hDist, W.nextSatisfies_weaken hNext (fun j hj => hj ▸ hi), ?_⟩
    · intro f
      rw [hraw,RankedRunTree.ev]
      congr 1
      funext e
      exact (hq e).1 _
    · have hSurv (e : Fin b) (Q : Fin n→Prop) [DecidablePred Q] :
          surv Q (q e) = (child e).surv Q := by
        unfold RankedRunTree.surv
        rw [Word.surv_as_observable, (hq e).1]
      simp_rw [hSurv] at hd hu hpress
      have hLocal' := hLocal de ue hd hu
      change _ + μ.ev (fun e => (q e).weakPressure a) ≤ _ at hpress
      have hf := ev_mono μ (f := fun e => (child e).charge)
        (g := fun e => (q e).weakPressure a) (fun e => (hq e).2.2.2.2)
      exact (add_le_add hLocal' hf).trans hpress

theorem rankedRunTree_charge_bound_of_pass {n : ℕ} {s : ℝ} (hs : 0≤s)
    (hp : Pass s) (hn : 2≤n) (T : ℕ) (t : RankedRunTree n)
    (hv : t.valid (1+s/2) (fun _ => True) T) :
    t.charge ≤ (16:ℝ)^(1+s/2)*((((n*(2*overflowDepth T+1):ℕ):ℝ)^s)+1) := by
  obtain ⟨W,_,hl,hd,_,hc⟩ := rankedRunTree_replay_pressure t (by linarith) _ T hv
  exact hc.trans (weak_pressure_censoring_u1_of_pass hs hp hn T W hl hd)
end OneExponent

namespace OneExponent
open Finset Real

abbrev DyadicRequests (T depth : ℕ) := Fin T → Fin (2^depth)

/-- Coupons are independent across labels, not across time: distinct labels
can take their maximizing coupon on the same chronological request. -/
abbrev CouponBook (T depth : ℕ) := DyadicCouponLabel depth → Option (Fin T)

def requestCellAt {T depth : ℕ} (x : DyadicRequests T depth)
    (t : Fin T) (l : DyadicCouponLabel depth) : Prop :=
  l.2.1 = dyadicCell l.1 (x t)

def requestSurvival {T depth : ℕ} (x : DyadicRequests T depth)
    (t : Fin T) (l : DyadicCouponLabel depth) : Prop :=
  ∀ j, t < j →
    if l.2.2 then (l.2.1.val:ℤ)-3 ≤ (dyadicCell l.1 (x j)).val
    else ((dyadicCell l.1 (x j)).val:ℤ) ≤ l.2.1.val+3

def requestEitherSurvival {T depth : ℕ} (x : DyadicRequests T depth)
    (t : Fin T) (l : DyadicCouponLabel depth) : Prop :=
  requestSurvival x t ⟨l.1,l.2.1,true⟩ ∨ requestSurvival x t ⟨l.1,l.2.1,false⟩

def couponBookLegal {T depth : ℕ} (x : DyadicRequests T depth)
    (c : CouponBook T depth) : Prop :=
  ∀ l t, c l=some t → requestCellAt x t l ∧ requestEitherSurvival x t l

abbrev ParallelDecoratedWord (T depth : ℕ) :=
  Σ x : DyadicRequests T depth, {c : CouponBook T depth // couponBookLegal x c}

def validCouponMass {T depth : ℕ} (x : DyadicRequests T depth)
    (mass : Fin T → DyadicCouponLabel depth → ℝ) (l : DyadicCouponLabel depth) (t : Fin T) : ℝ := by
  classical
  exact if requestCellAt x t l ∧ requestEitherSurvival x t l then mass t l else 0

def couponMaxMass {T depth : ℕ} (x : DyadicRequests T depth)
    (mass : Fin T → DyadicCouponLabel depth → ℝ) (l : DyadicCouponLabel depth) : ℝ :=
  (insert 0 (univ.image (validCouponMass x mass l))).max' (by simp)

theorem couponMaxMass_nonneg {T depth : ℕ} (x : DyadicRequests T depth)
    (mass : Fin T → DyadicCouponLabel depth → ℝ) (l : DyadicCouponLabel depth) :
    0≤couponMaxMass x mass l :=
  le_max' _ _ (by simp)

theorem couponMaxMass_ge {T depth : ℕ} (x : DyadicRequests T depth)
    (mass : Fin T → DyadicCouponLabel depth → ℝ) (l : DyadicCouponLabel depth) (t : Fin T) :
    validCouponMass x mass l t ≤ couponMaxMass x mass l :=
  le_max' _ _ (by simp)

/-- Every per-label maximum is simultaneously attained by one legal
parallel decoration, even when two maximizing placements coincide. -/
theorem couponBook_realizes_all_maxima {T depth : ℕ} (x : DyadicRequests T depth)
    (mass : Fin T → DyadicCouponLabel depth → ℝ) :
    ∃ c : CouponBook T depth, couponBookLegal x c ∧
      ∀ l, (match c l with | none => 0 | some t => mass t l)=couponMaxMass x mass l := by
  classical
  have chooseOne (l : DyadicCouponLabel depth) :
      ∃ c : Option (Fin T),
        (∀ t, c=some t → requestCellAt x t l ∧ requestEitherSurvival x t l) ∧
        (match c with | none => 0 | some t => mass t l)=couponMaxMass x mass l := by
    by_cases h0 : couponMaxMass x mass l=0
    · exact ⟨none,fun t h => by contradiction,h0.symm⟩
    · have hh := max'_mem (insert 0 (univ.image (validCouponMass x mass l))) (by simp)
      change couponMaxMass x mass l ∈ insert 0 (univ.image (validCouponMass x mass l)) at hh
      obtain ⟨t,_,ht⟩ := mem_image.mp ((mem_insert.mp hh).resolve_left h0)
      have hvalid : requestCellAt x t l ∧ requestEitherSurvival x t l := by
        by_contra hn
        simp [validCouponMass,hn] at ht
        exact h0 ht.symm
      exact ⟨some t,(fun u hu => (Option.some.inj hu) ▸ hvalid),
        by simpa [validCouponMass,hvalid] using ht⟩
  choose c hc using chooseOne
  exact ⟨c,fun l=> (hc l).1,fun l => (hc l).2⟩

end OneExponent

namespace OneExponent
open Finset Real

noncomputable instance decoratedCouponFintype (T depth : ℕ) :
    Fintype (ParallelDecoratedWord T depth) := Fintype.ofFinite _

abbrev CouponPrefix (T depth : ℕ) := Fin T → Option (Fin (2^depth))

def decoratedPrefix {T depth : ℕ} (t : Fin T) (w : ParallelDecoratedWord T depth) :
    CouponPrefix T depth := fun j => if j≤t then some (w.1 j) else none

def decoratedPrefixLegal {T depth : ℕ} (t : Fin T) (h : CouponPrefix T depth)
    (l : DyadicCouponLabel depth) : Prop :=
  l.2.1 = dyadicCell l.1 ((h t).getD ⟨0,by positivity⟩)

theorem decoratedPrefix_eq_iff {T depth : ℕ} (t : Fin T)
    (x y : ParallelDecoratedWord T depth) :
    decoratedPrefix t x = decoratedPrefix t y ↔ ∀ j≤t, x.1 j=y.1 j := by
  constructor
  · intro h j hj
    have hh := congrFun h j
    simpa [decoratedPrefix,hj] using hh
  · intro h
    funext j
    by_cases hj : j≤t <;> simp [decoratedPrefix,hj,h]

theorem decoratedPrefix_legal_iff {T depth : ℕ} (w : ParallelDecoratedWord T depth)
    (t : Fin T) (l : DyadicCouponLabel depth) :
    decoratedPrefixLegal t (decoratedPrefix t w) l ↔ requestCellAt w.1 t l := by
  simp [decoratedPrefixLegal,decoratedPrefix,requestCellAt]

theorem decoratedPrefix_has_legal {T depth : ℕ} (t : Fin T) (h : CouponPrefix T depth) :
    Nonempty {l : DyadicCouponLabel depth // decoratedPrefixLegal t h l} :=
  ⟨⟨⟨⟨0,by omega⟩,dyadicCell ⟨0,by omega⟩ ((h t).getD ⟨0,by positivity⟩),true⟩,rfl⟩⟩

def parallelCouponPaid {T depth : ℕ} (γ : ℝ) (t : Fin T) (w : ParallelDecoratedWord T depth)
    (l : DyadicCouponLabel depth) : ℝ := by
  classical
  let h := transferWidth l.1.val
  exact (if requestSurvival w.1 t l then h else 0) +
    (if w.2.val l=some t then γ/h else 0)

theorem parallelCoupon_paid_nonneg {T depth : ℕ} {γ : ℝ} (hγ : 0≤γ)
    (t : Fin T) (w : ParallelDecoratedWord T depth) (l : DyadicCouponLabel depth) :
    0≤parallelCouponPaid γ t w l := by
  classical
  unfold parallelCouponPaid
  dsimp only
  have hw := (transferWidth_pos l.1.val).le
  apply add_nonneg
  · split <;> positivity
  · split <;> positivity

theorem parallelCoupon_legal_payment {T depth : ℕ} (w : ParallelDecoratedWord T depth)
    (t : Fin T) (l : DyadicCouponLabel depth) (h : w.2.val l=some t) :
    requestCellAt w.1 t l ∧ requestEitherSurvival w.1 t l :=
  w.2.property l t h

end OneExponent

namespace OneExponent
open Finset Real

theorem finite_bad_union_probability {A Y : Type} [Fintype A] [Fintype Y]
    (μ : Law Y) (P : A→Y→Prop) [∀ a, DecidablePred (P a)] (δ : ℝ)
    (h : ∀ a, μ.ev (fun y => if P a y then (1:ℝ) else 0) ≤ δ) :
    μ.ev (fun y => if ∃ a, P a y then (1:ℝ) else 0) ≤ Fintype.card A * δ := by
  classical
  have hswap : μ.ev (fun y => ∑ a, if P a y then (1:ℝ) else 0) =
      ∑ a, μ.ev (fun y => if P a y then (1:ℝ) else 0) := by
    unfold Law.ev
    simp only [mul_sum]
    rw [sum_comm]
  calc
    _ ≤ μ.ev (fun y => ∑ a, if P a y then (1:ℝ) else 0) := by
      apply ev_mono μ
      intro y
      by_cases hy : ∃ a, P a y
      · obtain ⟨a,ha⟩ := hy
        rw [if_pos ⟨a,ha⟩]
        exact (by rw [if_pos ha] : (1:ℝ) ≤ if P a y then 1 else 0).trans
          (single_le_sum (f := fun j => if P j y then (1:ℝ) else 0) (fun j _ => by dsimp only; split <;> norm_num) (mem_univ a))
      · rw [if_neg hy]
        exact sum_nonneg (fun a _ => by split <;> norm_num)
    _ = _ := hswap
    _ ≤ ∑ _ : A, δ := sum_le_sum (fun a _ => h a)
    _ = _ := by simp [nsmul_eq_mul]

theorem bounded_cost_from_high_probability {Y : Type} [Fintype Y]
    (μ : Law Y) (L : Y→ℝ) (Bad : Y→Prop) [DecidablePred Bad]
    (J M δ : ℝ) (hJ : 0≤J) (hM : 0≤M)
    (hBound : ∀ y, L y≤M) (hGood : ∀ y, ¬Bad y → L y≤J)
    (hBad : μ.ev (fun y => if Bad y then (1:ℝ) else 0) ≤ δ) :
    μ.ev L ≤ J + M*δ := by
  classical
  have he : μ.ev (fun y => J + M*(if Bad y then (1:ℝ) else 0)) =
      J + M*μ.ev (fun y => if Bad y then (1:ℝ) else 0) := by
    unfold Law.ev
    simp only [mul_add,sum_add_distrib,← sum_mul, μ.total, one_mul]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  calc
    _ ≤ μ.ev (fun y => J + M*(if Bad y then (1:ℝ) else 0)) := ev_mono μ (fun y => by
      by_cases hb : Bad y
      · rw [if_pos hb,mul_one]; linarith [hBound y]
      · rw [if_neg hb,mul_zero,add_zero]; exact hGood y hb)
    _ = _ := he
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hBad hM) _
end OneExponent

namespace OneExponent
open Finset

/-- Costs at nonselected requests can be zero. A finite horizon exponential
bound at every interval's last time can be unioned without post-selecting
a filtration. -/
theorem finite_predictable_deficit_tail {Y H : Type} [Fintype Y] [Fintype H]
    [DecidableEq H] (μ : Law Y) (hist : ℕ→Y→H) (B : ℕ→H→ℝ)
    (x : ℕ→Y→ℝ) (q : ℝ)
    (h0 : ∀ y, B 0 (hist 0 y)=0)
    (hnext : ∀ j y, B (j+1) (hist (j+1) y)=B j (hist j y)+x j y)
    (hme : ∀ j i, ∑ y ∈ univ.filter (fun y=>hist j y=i),
       μ.prob y * Real.exp (x j y) ≤ ∑ y ∈ univ.filter (fun y=>hist j y=i), μ.prob y)
    (T : ℕ) : μ.ev (fun y => if q≤B T (hist T y) then (1:ℝ) else 0) ≤ Real.exp (-q) := by
  exact exponential_markov_finite μ _ _ (finite_history_exponential_iteration μ hist B x h0 hnext hme T)

end OneExponent

namespace OneExponent
open Finset

/-- Actual first-crossing selected mass for a bounded finite stochastic
process. The current observation must encode the past (never the future).
Only observed crossing atoms may claim the threshold. -/
theorem process_first_crossing_weight {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (μ : Law Y) (obs : ℕ→Y→H) (T : ℕ) (M : ℕ→H→ℝ) (F : Y→ℝ) (cut : ℝ)
    (hHistory : ∀ t x y, obs t x=obs t y → prefixAgrees obs x y t)
    (hPost : ∀ t<T, ∀ h,
      M t h * historyFiberMass μ (obs t) h ≤
        ∑ y ∈ univ.filter (fun y => obs t y=h), μ.prob y*F y) :
    let τ := nextSelected obs (fun t h => cut≤M t h) 0 T
    cut * (∑ y ∈ univ.filter (fun y => τ y<T), μ.prob y) ≤
      ∑ y ∈ univ.filter (fun y => τ y<T), μ.prob y*F y := by
  classical
  intro τ
  let hit : Y→Fin (T+1) := fun y => ⟨τ y,by
    have h := (nextSelected_spec obs (fun t h=>cut≤M t h) 0 T y).1
    dsimp [τ]; omega⟩
  let S := univ.filter (fun y => τ y<T)
  change cut * (∑ y ∈ S, μ.prob y) ≤ ∑ y ∈ S, μ.prob y*F y
  rw [← sum_fiberwise S hit, ← sum_fiberwise S hit (fun y => μ.prob y*F y),mul_sum]
  apply sum_le_sum
  intro t _
  let U := S.filter (fun y => hit y=t)
  change cut*(∑ y ∈ U, μ.prob y) ≤ ∑ y ∈ U, μ.prob y*F y
  rw [← sum_fiberwise U (obs t.val), ← sum_fiberwise U (obs t.val) (fun y => μ.prob y*F y),mul_sum]
  apply sum_le_sum
  intro h _
  let V := U.filter (fun y => obs t.val y=h)
  change cut*(∑ y ∈ V, μ.prob y) ≤ ∑ y ∈ V, μ.prob y*F y
  by_cases hv : V.Nonempty
  · obtain ⟨y,hy⟩ := hv
    have hy₁ : y∈U := (mem_filter.mp hy).1
    have hy₂ : obs t.val y=h := (mem_filter.mp hy).2
    have htEq : τ y=t.val := Fin.ext_iff.mp (mem_filter.mp hy₁).2
    have hT : t.val<T := htEq ▸ (mem_filter.mp (mem_filter.mp hy₁).1).2
    have hFull : V=univ.filter (fun x => obs t.val x=h) := by
      ext x
      constructor
      · intro hx; exact mem_filter.mpr ⟨mem_univ x,(mem_filter.mp hx).2⟩
      · intro hx
        have ho : obs t.val y=obs t.val x := hy₂.trans (mem_filter.mp hx).2.symm
        have hpre := hHistory t.val y x ho
        have hpre' : prefixAgrees obs y x (τ y) := htEq.symm ▸ hpre
        have he : τ x=τ y := nextSelected_is_stopping obs _ 0 T y x hpre'
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ x,?_⟩,Fin.ext (he.trans htEq)⟩,
          (mem_filter.mp hx).2⟩
        rw [he,htEq]; exact hT
    have hhit := (nextSelected_spec obs (fun t h => cut≤M t h) 0 T y).2.1
    change (τ y<T → 0≤τ y ∧ cut≤M (τ y) (obs (τ y) y)) at hhit
    rw [htEq,hy₂] at hhit
    rw [hFull]
    exact (mul_le_mul_of_nonneg_right (hhit hT).2 (sum_nonneg (fun x _=> μ.nonneg x))).trans
      (hPost t.val hT h)
  · have hv' : V=∅ := not_nonempty_iff_eq_empty.mp hv
    simp [hv']
end OneExponent

namespace OneExponent
open Finset Real

theorem nat_predicate_bounded_suffix (P : ℕ→Prop) (T : ℕ)
    (hm : ∀ i j, i≤j → j<T → P i → P j) :
    ∃ a≤T, ∀ j<T, P j ↔ a≤j := by
  classical
  by_cases he : ∃ j<T, P j
  · let a := Nat.find he
    have ha := Nat.find_spec he
    exact ⟨a,ha.1.le, fun j hj => ⟨fun hp => Nat.find_min' he ⟨hj,hp⟩,
      fun h => hm a j h hj ha.2⟩⟩
  · exact ⟨T,le_rfl,fun j hj => ⟨fun hp => False.elim (he ⟨j,hj,hp⟩),
      fun h => False.elim ((not_lt_of_ge h) hj)⟩⟩

theorem sum_surviving_suffix {T a : ℕ} (P : ℕ→Prop) [DecidablePred P]
    (f : ℕ→ℝ) (h : ∀ j<T, P j ↔ a≤j) :
    (∑ j ∈ range T, if P j then f j else 0) = ∑ j ∈ Ico a T, f j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range,mem_Ico]
  constructor
  · rintro ⟨ht,hp⟩
    exact ⟨(h j ht).mp hp,ht⟩
  · rintro ⟨ha,ht⟩
    exact ⟨ht,(h j ht).mpr ha⟩

/-- A genuinely causal debt policy bounds weighted costs on the
post-selected surviving suffix, including its once-per-label charge. -/
theorem pure_survival_suffix_bound {I : Type} [Fintype I] [DecidableEq I]
    {D T : ℕ} (hD : 0<D) (z : ℕ→Proposal I D) (i : I)
    (P : ℕ→Prop) [DecidablePred P] (hP : ∀ j k, j≤k → k<T → P j → P k)
    {w Γ B : ℝ} (hw : 0<w) (hΓ : 0≤Γ) (hB : 0≤B)
    (hmax : ∀ j<T, P j → (z j).prob i≤B) :
    w*(∑ j ∈ range T, if P j then if issued hD z j=i then (1:ℝ) else 0 else 0) +
      (if ∃ j<T, P j ∧ issued hD z j=i then Γ/w else 0) ≤
    4*(w*(∑ j ∈ range T, if P j then (z j).prob i else 0) + (2*D*Γ)/w*B) +
      w*log ((Fintype.card I:ℝ)*(T+1)) := by
  classical
  obtain ⟨a,ha,hs⟩ := nat_predicate_bounded_suffix P T hP
  have H : (∃ j<T, P j ∧ issued hD z j=i) ↔ ∃ j∈Ico a T, issued hD z j=i := by
    constructor
    · rintro ⟨j,hj,hp,hi⟩
      exact ⟨j,mem_Ico.mpr ⟨(hs j hj).mp hp,hj⟩,hi⟩
    · rintro ⟨j,hj,hi⟩
      obtain ⟨ha',ht⟩ := mem_Ico.mp hj
      exact ⟨j,ht,(hs j ht).mpr ha',hi⟩
  rw [sum_surviving_suffix P _ hs, sum_surviving_suffix P _ hs]
  simp only [H]
  exact pure_label_cost hD z ha i hw hΓ hB (fun j hj =>
    hmax j (mem_Ico.mp hj).2 ((hs j (mem_Ico.mp hj).2).mpr (mem_Ico.mp hj).1))

end OneExponent

namespace OneExponent
open Finset Real

def finestRequest (depth : ℕ) (e : Price) : Fin (2^depth) :=
  ⟨min (2^depth-1) ⌊e.val*(2:ℝ)^depth⌋₊, by
    have hp : 0 < (2:ℕ)^depth := by positivity
    exact (min_le_left _ _).trans_lt (by omega)⟩

set_option maxHeartbeats 1500000 in
theorem finestRequest_bounds (depth : ℕ) (e : Price) :
    ((finestRequest depth e).val:ℝ) ≤ e.val*(2:ℝ)^depth ∧
      e.val*(2:ℝ)^depth ≤ ((finestRequest depth e).val:ℝ)+1 := by
  have hp : 0 < (2:ℕ)^depth := by positivity
  have he := e.property
  have hnon : 0 ≤ e.val*(2:ℝ)^depth := mul_nonneg he.1 (by positivity)
  change ((min ((2:ℕ)^depth-1) ⌊e.val*(2:ℝ)^depth⌋₊ : ℕ):ℝ) ≤ e.val*(2:ℝ)^depth ∧
    e.val*(2:ℝ)^depth ≤ ((min ((2:ℕ)^depth-1) ⌊e.val*(2:ℝ)^depth⌋₊ : ℕ):ℝ)+1
  by_cases hh : ⌊e.val*(2:ℝ)^depth⌋₊ ≤ (2:ℕ)^depth-1
  · rw [min_eq_right hh]
    exact ⟨Nat.floor_le hnon,(Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_left (by omega)]
    have hFloor := Nat.floor_le hnon
    have hA : ((2:ℕ)^depth-1:ℕ) ≤ ⌊e.val*(2:ℝ)^depth⌋₊ := by omega
    have hA' : (((2:ℕ)^depth-1:ℕ):ℝ) ≤ (⌊e.val*(2:ℝ)^depth⌋₊:ℝ) := by exact_mod_cast hA
    refine ⟨hA'.trans hFloor,?_⟩
    have hcast : ((((2:ℕ)^depth-1:ℕ):ℝ)+1)=(2:ℝ)^depth := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast]
    exact mul_le_of_le_one_left (by positivity) he.2

theorem finestRequest_level_bounds {depth : ℕ} (e : Price) (l : Fin (depth+1)) :
    let j := (dyadicCell l (finestRequest depth e)).val
    (j:ℝ)*transferWidth l.val ≤ e.val ∧ e.val ≤ ((j:ℝ)+1)*transferWidth l.val := by
  intro j
  let k := (finestRequest depth e).val
  let B := (2:ℕ)^(depth-l.val)
  have hB : 0<B := by dsimp [B]; positivity
  have hj : j=k/B := rfl
  have ha : j*B≤k := by rw [hj]; exact Nat.div_mul_le_self _ _
  have hb : k+1≤(j+1)*B := by
    have hs := Nat.div_add_mod k B
    have hr := Nat.mod_lt k hB
    rw [← hj, mul_comm B j] at hs
    rw [Nat.add_mul,one_mul]
    omega
  have ha' : (j:ℝ)*(B:ℝ)≤(k:ℝ) := by exact_mod_cast ha
  have hb' : (k:ℝ)+1≤((j:ℝ)+1)*(B:ℝ) := by exact_mod_cast hb
  have hP : (B:ℝ)*(2:ℝ)^l.val=(2:ℝ)^depth := by
    dsimp [B]
    push_cast
    rw [← pow_add]
    congr 1
    have hL := l.isLt
    omega
  have hDen : 0 < (2:ℝ)^l.val := by positivity
  have hBc : 0 < (B:ℝ) := by exact_mod_cast hB
  have hh := finestRequest_bounds depth e
  change (k:ℝ) ≤ _ ∧ _ ≤ _ at hh
  unfold transferWidth
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ hDen,le_div_iff₀ hDen]
  rw [← hP] at hh
  constructor
  · apply (mul_le_mul_left hBc).mp
    simpa [mul_comm,mul_left_comm,mul_assoc] using ha'.trans hh.1
  · apply (mul_le_mul_left hBc).mp
    simpa [mul_comm,mul_left_comm,mul_assoc] using hh.2.trans hb'

def gridForecastPrice {depth : ℕ} (l : DyadicCouponLabel depth) : Price :=
  let w := transferWidth l.1.val
  let x := (l.2.1.val:ℝ)*w
  if l.2.2 then ⟨leftQuote x w,by
    have h₁ : (l.2.1.val:ℝ) ≤ (2:ℝ)^l.1.val := by exact_mod_cast l.2.1.isLt.le
    have hp := (transferWidth_pos l.1.val).le
    have hx := mul_le_mul_of_nonneg_right h₁ hp
    have hX : (2:ℝ)^l.1.val*w=1 := by dsimp [w,transferWidth]; field_simp
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    dsimp [x] at *
    linarith⟩
  else ⟨rightQuote x w,by
    have hw := (transferWidth_pos l.1.val).le
    exact ⟨le_min (by norm_num) (by dsimp [x]; positivity),min_le_left _ _⟩⟩

end OneExponent

namespace OneExponent
open Finset

def signedCellLabel {T depth : ℕ} (x : DyadicRequests T depth) (l : Fin (depth+1))
    (t : Fin T) (d : Bool) : DyadicCouponLabel depth :=
  ⟨l,dyadicCell l (x t),d⟩

theorem parent_survival_implies_color_order {T depth : ℕ} (x : DyadicRequests T depth)
    (l : Fin (depth+1)) (t j : Fin T) (ht : t<j) (d : Bool)
    (hColor : ((dyadicCell l (x t)).val:ℤ)%8 = ((dyadicCell l (x j)).val:ℤ)%8)
    (h : requestSurvival x t (signedCellLabel x l t d)) :
    if d then dyadicCell l (x t)≤dyadicCell l (x j)
    else dyadicCell l (x j)≤dyadicCell l (x t) := by
  have H := h j ht
  cases d
  · simp only [Bool.false_eq_true,if_false,signedCellLabel] at H ⊢
    by_contra he
    have hlt : (dyadicCell l (x t)).val < (dyadicCell l (x j)).val := Nat.lt_of_not_ge he
    have hlt' : ((dyadicCell l (x t)).val:ℤ)<((dyadicCell l (x j)).val:ℤ) := by exact_mod_cast hlt
    have hj := (modulo_eight_separation hColor hlt'.ne).1
    rw [abs_of_nonpos (sub_nonpos.mpr hlt'.le)] at hj
    omega
  · simp only [if_true,signedCellLabel] at H ⊢
    by_contra he
    have hlt : (dyadicCell l (x j)).val < (dyadicCell l (x t)).val := Nat.lt_of_not_ge he
    have hlt' : ((dyadicCell l (x j)).val:ℤ)<((dyadicCell l (x t)).val:ℤ) := by exact_mod_cast hlt
    have hj := (modulo_eight_separation hColor hlt'.ne.symm).1
    rw [abs_of_nonneg (sub_nonneg.mpr hlt'.le)] at hj
    omega

theorem finer_survival_implies_parent_color_order {T depth : ℕ} (x : DyadicRequests T depth)
    (l : Fin (depth+1)) (hL : l.val<depth) (t j : Fin T) (ht : t<j) (d : Bool)
    (hColor : ((dyadicCell l (x t)).val:ℤ)%8=((dyadicCell l (x j)).val:ℤ)%8)
    (h : requestSurvival x t (signedCellLabel x ⟨l.val+1,by omega⟩ t d)) :
    if d then dyadicCell l (x t)≤dyadicCell l (x j)
    else dyadicCell l (x j)≤dyadicCell l (x t) := by
  obtain ⟨u,hu₀,hu₁,hu⟩ := dyadicCell_fine_index l hL (x t)
  obtain ⟨v,hv₀,hv₁,hv⟩ := dyadicCell_fine_index l hL (x j)
  have H := h j ht
  cases d
  · simp only [Bool.false_eq_true,if_false,signedCellLabel] at H ⊢
    rw [hu,hv] at H
    by_contra! HH
    exact (not_lt_of_ge H) (finer_cells_strictly_ordered (by exact_mod_cast HH) hColor ⟨hu₀,hu₁⟩ ⟨hv₀,hv₁⟩)
  · simp only [if_true,signedCellLabel] at H ⊢
    rw [hu,hv] at H
    by_contra! HH
    have hlt := finer_cells_strictly_ordered (by exact_mod_cast HH) hColor.symm ⟨hv₀,hv₁⟩ ⟨hu₀,hu₁⟩
    omega

/-- A projection onto the candidate coupon selected predictably at each
hit. Parallel coupons remain legal in the original adversarial book. -/
def parallelCouponProjection {T depth : ℕ} (w : ParallelDecoratedWord T depth)
    (C : Fin T→DyadicCouponLabel depth) : DecoratedCouponWord T depth := by
  classical
  refine ⟨w.1,fun t => if w.2.val (C t)=some t then some (C t) else none,?_⟩
  intro i j l hi hj
  dsimp only at hi hj
  split at hi <;> split at hj <;> try contradiction
  rename_i A B
  have hi' := Option.some.inj hi
  have hj' := Option.some.inj hj
  rw [hi'] at A
  rw [hj'] at B
  exact Option.some.inj (A.symm.trans B)

/-- An actual occupied finer coupon in a same-color run yields one unit of
weak run survival on at least one side, with no assumption of independence. -/
theorem parallel_actual_coupon_has_survival {T depth : ℕ} (w : ParallelDecoratedWord T depth)
    (l : Fin (depth+1)) (hL : l.val<depth) (t : Fin T) (d : Bool)
    (S : Finset (Fin T)) (hS : ∀ j∈S, t<j ∧
      ((dyadicCell l (w.1 t)).val:ℤ)%8=((dyadicCell l (w.1 j)).val:ℤ)%8)
    (h : w.2.val (signedCellLabel w.1 ⟨l.val+1,by omega⟩ t d)=some t) :
    (∀ j∈S, dyadicCell l (w.1 t)≤dyadicCell l (w.1 j)) ∨
      (∀ j∈S, dyadicCell l (w.1 j)≤dyadicCell l (w.1 t)) := by
  have hk := (parallelCoupon_legal_payment w t _ h).2
  change requestSurvival w.1 t (signedCellLabel w.1 ⟨l.val+1,by omega⟩ t true) ∨
    requestSurvival w.1 t (signedCellLabel w.1 ⟨l.val+1,by omega⟩ t false) at hk
  rcases hk with hp|hp
  · exact Or.inl (fun j hj => finer_survival_implies_parent_color_order w.1 l hL t j
      (hS j hj).1 true (hS j hj).2 hp)
  · exact Or.inr (fun j hj => finer_survival_implies_parent_color_order w.1 l hL t j
      (hS j hj).1 false (hS j hj).2 hp)

theorem parallel_run_four_coupon_limit {T depth : ℕ} (w : ParallelDecoratedWord T depth)
    (S : Finset (Fin T)) (l : Fin (depth+1)) (hL : l.val<depth) (k : ℕ)
    (d : Fin T→Bool)
    (hParent : ∀ t∈S, (dyadicCell l (w.1 t)).val=k)
    (hPaid : ∀ t∈S, w.2.val (signedCellLabel w.1 ⟨l.val+1,by omega⟩ t (d t))=some t) :
    S.card≤4 := by
  classical
  let C := fun t => signedCellLabel w.1 ⟨l.val+1,by omega⟩ t (d t)
  let v := parallelCouponProjection w C
  exact decorated_run_finer_limit v S l hL k C
    (fun t ht => by change (if w.2.val (C t)=some t then some (C t) else none)=_; rw [if_pos (hPaid t ht)])
    (fun _ _=>rfl) (fun _ _=>rfl) hParent

end OneExponent

namespace OneExponent
open Finset Real

def couponEventProbability {Y : Type} [Fintype Y] (μ : Law Y) (P : Y→Prop) : ℝ := by
  classical
  exact μ.ev (fun y => if P y then 1 else 0)

theorem couponEventProbability_bounds {Y : Type} [Fintype Y] (μ : Law Y) (P : Y→Prop) :
    0≤couponEventProbability μ P ∧ couponEventProbability μ P≤1 := by
  classical
  unfold couponEventProbability
  constructor
  · exact (ev_const μ 0).symm.le.trans (ev_mono μ (fun y => by split <;> norm_num))
  · exact (ev_mono μ (g := fun _ => 1) (fun y => by split <;> norm_num)).trans (ev_const μ 1).le

theorem couponEventProbability_one {Y : Type} [Fintype Y] (μ : Law Y) (P : Y→Prop)
    (h : ∀ y, 0<μ.prob y → P y) : couponEventProbability μ P=1 := by
  classical
  unfold couponEventProbability
  calc
    _ = μ.ev (fun _ => 1) := by
      unfold Law.ev
      apply sum_congr rfl
      intro y _
      rcases (μ.nonneg y).eq_or_lt with hp|hp
      · simp [hp.symm]
      · simp [h y hp]
    _ = _ := ev_const μ 1

theorem parallelCoupon_mean_price {T depth : ℕ} (μ : Law (ParallelDecoratedWord T depth))
    (t : Fin T) (l : DyadicCouponLabel depth) (γ : ℝ) :
    μ.ev (fun y => parallelCouponPaid γ t y l)=
       transferWidth l.1.val * couponEventProbability μ (fun y => requestSurvival y.1 t l) +
       γ*couponEventProbability μ (fun y => y.2.val l=some t)/transferWidth l.1.val := by
  classical
  let w := transferWidth l.1.val
  unfold couponEventProbability parallelCouponPaid
  unfold Law.ev
  simp only [mul_add,sum_add_distrib,mul_sum,Finset.sum_div]
  congr 1
  · apply sum_congr rfl
    intro y _
    by_cases h : requestSurvival y.1 t l <;> simp [h,mul_comm]
  · apply sum_congr rfl
    intro y _
    by_cases h : y.2.val l=some t <;> (simp [h]; try ring)

theorem root_survival_all {T depth : ℕ}
    (w : ParallelDecoratedWord T depth) (t : Fin T) (d : Bool) :
    requestSurvival w.1 t (rootSignedCoupon depth d) :=
  rootSignedCoupon_survives ⟨w.1,fun _=>none,fun _ _ _ h _=>by contradiction⟩ t d

theorem root_event_probability_one {T depth : ℕ} (μ : Law (ParallelDecoratedWord T depth))
    (t : Fin T) (d : Bool) :
    couponEventProbability μ (fun y => requestSurvival y.1 t (rootSignedCoupon depth d))=1 :=
  couponEventProbability_one μ _ (fun y _=>root_survival_all y t d)

def terminalHistoryLabel {T depth : ℕ} (t : Fin T) (hist : CouponPrefix T depth)
    (l : Fin (depth+1)) (d : Bool) : DyadicCouponLabel depth :=
  ⟨l,dyadicCell l ((hist t).getD ⟨0,by positivity⟩),d⟩

theorem root_history_label {T depth : ℕ} (t : Fin T) (hist : CouponPrefix T depth) (d : Bool) :
    terminalHistoryLabel t hist ⟨0,by omega⟩ d = rootSignedCoupon depth d := by
  unfold terminalHistoryLabel rootSignedCoupon
  congr 2
  exact Fin.eq_zero _

/-- The finest qualifying scale is chosen from actual posterior probabilities
in the revealed request fiber (positive mass only). -/
theorem actual_conditional_finest_coupon {T depth : ℕ}
    (μ : Law (ParallelDecoratedWord T depth)) (t : Fin T) (hist : CouponPrefix T depth)
    (hp : 0 < historyFiberMass μ (decoratedPrefix t) hist)
    {γ R : ℝ} (hγ : 0<γ) (hR : R≤1) (hLarge : 4*transferWidth depth≤R)
    (hMin : ∀ l : DyadicCouponLabel depth, decoratedPrefixLegal t hist l →
      R ≤ (historyFiberLaw μ (decoratedPrefix t) hist hp).ev (fun y => parallelCouponPaid γ t y l)) :
    let ν := historyFiberLaw μ (decoratedPrefix t) hist hp
    ∃ l : Fin (depth+1), ∃ hl : l.val<depth,
      (∀ d, R/(2*transferWidth l.val) ≤
        couponEventProbability ν (fun y => requestSurvival y.1 t (terminalHistoryLabel t hist l d))) ∧
      ∃ d, R*transferWidth l.val/(4*γ) ≤
        couponEventProbability ν (fun y =>
          y.2.val (terminalHistoryLabel t hist ⟨l.val+1,by omega⟩ d)=some t) := by
  classical
  intro ν
  let label := fun (l : ℕ) (d : Bool) =>
    if h : l≤depth then terminalHistoryLabel t hist ⟨l,by omega⟩ d else rootSignedCoupon depth d
  let S := fun l d => couponEventProbability ν (fun y => requestSurvival y.1 t (label l d))
  let C := fun l d => couponEventProbability ν (fun y => y.2.val (label l d)=some t)
  have hs (l : ℕ) (d : Bool) : S l d≤1 := (couponEventProbability_bounds _ _).2
  have hr (d : Bool) : S 0 d=1 := by
    change couponEventProbability ν (fun y => requestSurvival y.1 t (label 0 d))=1
    simp only [label,dif_pos (Nat.zero_le depth),root_history_label]
    exact root_event_probability_one _ _ _
  have hm (l : ℕ) (hl : l≤depth) (d : Bool) :
      R≤transferWidth l * S l d + γ*C l d/transferWidth l := by
    have hp := hMin (terminalHistoryLabel t hist ⟨l,by omega⟩ d) rfl
    rw [parallelCoupon_mean_price] at hp
    simpa [S,C,label,dif_pos hl,terminalHistoryLabel] using hp
  obtain ⟨l,hl,hS,d,_,hC⟩ := finest_selected_coupon_level depth S C hγ hR hLarge hs hr hm
  exact ⟨⟨l,by omega⟩,hl,
    (fun d => by simpa [S,label,dif_pos hl.le] using hS d),
    ⟨d,by simpa [C,label,dif_pos (show l+1≤depth by omega)] using hC⟩⟩

end OneExponent

namespace OneExponent

section SelectedRunPath
variable {Y H A : Type}

/-- The actual retained run sequence, emitting once at the first selected
arrival or at the first later selected change. -/
def selectedRunPath (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→A)
    (T : ℕ) (x : Y) : ℕ→ℕ→List A
  | 0, _ => []
  | fuel+1, t =>
    if t<T then
      let i := rank t (obs t x)
      i::selectedRunPath obs keep rank T x fuel (runExit obs keep rank i (t+1) T x)
    else []

theorem selectedRunPath_outside (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→A)
    (T : ℕ) (x : Y) (fuel t : ℕ) (ht : T≤t) :
    selectedRunPath obs keep rank T x fuel t=[] := by
  cases fuel <;> simp [selectedRunPath,not_lt_of_ge ht]

theorem runExit_strict_progress (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→A)
    (T : ℕ) (x : Y) (t : ℕ) (ht : t<T) :
    let a := rank t (obs t x)
    let k := runExit obs keep rank a (t+1) T x
    t<k ∧ k≤T ∧
      (k<T → keep k (obs k x) ∧ rank k (obs k x)≠a) ∧
      ∀ j, t<j → j<k → keep j (obs j x) → rank j (obs j x)=a := by
  intro a k
  have h := nextSelected_spec obs (fun j z => keep j z ∧ rank j z≠a) (t+1) T x
  refine ⟨?_,h.1,fun hk=>(h.2.1 hk).2,?_⟩
  · by_cases hk : k<T
    · exact (h.2.1 hk).1
    · omega
  · intro j hj hjk hkeep
    exact Classical.not_not.mp (fun hn => h.2.2 j hj hjk ⟨hkeep,hn⟩)

/-- Compression loses no directional-survival information, including a
terminal unfinished run with no later different selected rank. -/
theorem selectedRunPath_forall_iff (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→A)
    (T : ℕ) (x : Y) (P : A→Prop) (fuel t : ℕ) (hFuel : T≤fuel+t)
    (hStart : t<T → keep t (obs t x)) :
    (∀ a∈selectedRunPath obs keep rank T x fuel t, P a) ↔
      ∀ j, t≤j → j<T → keep j (obs j x) → P (rank j (obs j x)) := by
  induction fuel generalizing t with
  | zero =>
    have hOut : T≤t := by omega
    simp only [selectedRunPath,List.not_mem_nil,false_implies,implies_true,true_iff]
    omega
  | succ fuel ih =>
    by_cases hT : t<T
    · let a := rank t (obs t x)
      let k := runExit obs keep rank a (t+1) T x
      have hk := runExit_strict_progress obs keep rank T x t hT
      change t<k ∧ k≤T ∧ (k<T → keep k (obs k x) ∧ rank k (obs k x)≠a) ∧
        (∀ j, t<j → j<k → keep j (obs j x) → rank j (obs j x)=a) at hk
      simp only [selectedRunPath,if_pos hT,List.forall_mem_cons]
      change P a ∧ (∀ b∈selectedRunPath obs keep rank T x fuel k, P b) ↔ _
      rw [ih k (by omega) (fun hh=>(hk.2.2.1 hh).1)]
      constructor
      · rintro ⟨ha,hh⟩ j hj hjT hjkeep
        by_cases hjk : k≤j
        · exact hh j hjk hjT hjkeep
        · by_cases he : j=t
          · simpa [he,a] using ha
          · rw [hk.2.2.2 j (by omega) (by omega) hjkeep]
            exact ha
      · intro H
        exact ⟨H t le_rfl hT (hStart hT),fun j hj => H j (hk.1.le.trans hj)⟩
    · simp only [selectedRunPath,if_neg hT,List.not_mem_nil,false_implies,implies_true,true_iff]
      omega

end SelectedRunPath
end OneExponent

namespace OneExponent
open Finset Real

def historyPushLaw {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) : Law H where
  prob := historyFiberMass μ obs
  nonneg h := sum_nonneg (fun i _ => μ.nonneg i)
  total := by unfold historyFiberMass; rw [sum_fiberwise univ obs μ.prob]; exact μ.total

def reindexLaw {A B : Type} [Fintype A] [Fintype B]
    (μ : Law B) (p : A≃B) : Law A where
  prob := μ.prob ∘ p
  nonneg a := μ.nonneg (p a)
  total := (Fintype.sum_equiv p _ μ.prob (fun _=>rfl)).trans μ.total

theorem reindexLaw_ev {A B : Type} [Fintype A] [Fintype B]
    (μ : Law B) (p : A≃B) (f : B→ℝ) :
    (reindexLaw μ p).ev (f ∘ p)=μ.ev f :=
  Fintype.sum_equiv p _ _ (fun _=>rfl)

abbrev RunFingerprint (T : ℕ) (H : Type) := Fin (T+1) × (Fin (T+1)→Option H)

def runFingerprint {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (rank : ℕ→H→A) (prev : A) (start T : ℕ) (y : Y) : RunFingerprint T H :=
  let τ := runExit obs keep rank prev start T y
  ⟨⟨τ,(nextSelected_spec obs _ start T y).1.trans_lt (Nat.lt_succ_self _)⟩,
    observedVector obs T τ y⟩

theorem runFingerprint_eq_time {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (rank : ℕ→H→A) (prev : A) (start T : ℕ) (y : Y) (e : RunFingerprint T H)
    (h : runFingerprint obs keep rank prev start T y=e) :
    runExit obs keep rank prev start T y=e.1.val := congrArg (fun z => z.1.val) h

theorem runFingerprint_contains_observation {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (rank : ℕ→H→A) (prev : A) (start T : ℕ) (y : Y) (e : RunFingerprint T H)
    (h : runFingerprint obs keep rank prev start T y=e) :
    e.2 e.1=some (obs e.1.val y) := by
  rw [← h]
  simp [runFingerprint,observedVector]

theorem historyFiber_positive_witness {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (h : H) (hp : 0<historyFiberMass μ obs h) :
    ∃ y, 0<μ.prob y ∧ obs y=h := by
  by_contra! hn
  have h0 : historyFiberMass μ obs h=0 := sum_eq_zero (fun y hy => by
    exact le_antisymm (not_lt.mp (fun hpos => hn y hpos (mem_filter.mp hy).2)) (μ.nonneg y))
  linarith

theorem historyFiber_positive_imp {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (h : H) (hp : 0<historyFiberMass μ obs h) (y : Y)
    (hy : 0<(historyFiberLaw μ obs h hp).prob y) :
    0<μ.prob y ∧ obs y=h := by
  by_cases he : obs y=h
  · change 0<(if obs y=h then μ.prob y/historyFiberMass μ obs h else 0) at hy
    rw [if_pos he] at hy
    exact ⟨(div_pos_iff_of_pos_right hp).mp hy,he⟩
  · simp [historyFiberLaw,he] at hy

theorem finite_ev_congr_support {Y : Type} [Fintype Y] (μ : Law Y) (f g : Y→ℝ)
    (h : ∀ y, 0<μ.prob y → f y=g y) : μ.ev f=μ.ev g := by
  apply sum_congr rfl
  intro y _
  rcases (μ.nonneg y).eq_or_lt with hz|hp
  · simp [hz.symm]
  · rw [h y hp]

end OneExponent

namespace OneExponent
open Finset Real

theorem RankedRunTree.ev_nonneg {n : ℕ} (t : RankedRunTree n)
    (f : List (Fin n)→ℝ) (hf : ∀ z, 0≤f z) : 0≤t.ev f := by
  induction t generalizing f with
  | stop => exact hf []
  | run i b μ child c ih =>
    simp only [RankedRunTree.ev,Law.ev]
    exact sum_nonneg (fun j _ => mul_nonneg (μ.nonneg j) (ih j _ (fun z => hf (i::z))))

/-- Real stopped-law compilation. A single recursive event tower realizes
the true selected path, with each branching posterior taken at
the first differing selected request or at terminal time. -/
theorem actual_stopped_run_tree {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {n : ℕ} (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→Fin n)
    (T : ℕ) (a : ℝ) (fuel : ℕ) :
    ∀ (t : ℕ) (i : Fin n) (μ : Law Y) (P : Fin n→Prop),
      T≤fuel+t → P i →
      (∀ y, 0<μ.prob y → t<T → keep t (obs t y) ∧ rank t (obs t y)=i) →
      ∃ tree : RankedRunTree n, tree.valid a P fuel ∧
        ∀ f : List (Fin n)→ℝ,
          tree.ev f = μ.ev (fun y => f (selectedRunPath obs keep rank T y fuel t)) := by
  classical
  induction fuel with
  | zero =>
    intro t i μ P hFuel hi hStart
    exact ⟨.stop,trivial,fun f=> (ev_const μ (f [])).symm⟩
  | succ fuel ih =>
    intro t i μ P hFuel hi hStart
    by_cases ht : t<T
    · let F := RunFingerprint T H
      let φ : Y→F := runFingerprint obs keep rank i (t+1) T
      let E := (Fintype.equivFin F).symm
      let ρ := reindexLaw (historyPushLaw μ φ) E
      have chooseChild (e : F) :
          ∃ q : RankedRunTree n, q.valid a (· ≠ i) fuel ∧
            ∀ (hp : 0<historyFiberMass μ φ e) (f : List (Fin n)→ℝ),
              q.ev f = (historyFiberLaw μ φ e hp).ev
                (fun y => f (selectedRunPath obs keep rank T y fuel e.1.val)) := by
        by_cases hpos : 0<historyFiberMass μ φ e
        · by_cases heT : e.1.val<T
          · let j := ((e.2 e.1).map (rank e.1.val)).getD i
            have hChild (y : Y) (hy : 0<μ.prob y) (he : φ y=e) :
                t<e.1.val ∧ keep e.1.val (obs e.1.val y) ∧ rank e.1.val (obs e.1.val y)=j ∧ j≠i := by
              have hs := hStart y hy ht
              have hr := runExit_strict_progress obs keep rank T y t ht
              have he' := runFingerprint_eq_time obs keep rank i (t+1) T y e he
              have hf := runFingerprint_contains_observation obs keep rank i (t+1) T y e he
              change t < runExit obs keep rank (rank t (obs t y)) (t+1) T y ∧ _ at hr
              rw [hs.2,he'] at hr
              have q := hr.2.2.1 heT
              have hJ : j=rank e.1.val (obs e.1.val y) := by simp [j,hf]
              exact ⟨hr.1,q.1,hJ.symm,hJ ▸ q.2⟩
            obtain ⟨y,hy,he⟩ := historyFiber_positive_witness μ φ e hpos
            have hc := hChild y hy he
            obtain ⟨q,hq,hTruth⟩ := ih e.1.val j (historyFiberLaw μ φ e hpos) (· ≠ i)
              (by omega) hc.2.2.2 (fun y hpy _ => by
                obtain ⟨hy,he⟩ := historyFiber_positive_imp μ φ e hpos y hpy
                exact ⟨(hChild y hy he).2.1,(hChild y hy he).2.2.1⟩)
            exact ⟨q,hq,fun hp => hTruth⟩
          · refine ⟨.stop,trivial,fun hp f=>?_⟩
            simp_rw [selectedRunPath_outside obs keep rank T _ fuel e.1.val (le_of_not_gt heT)]
            exact (ev_const _ _).symm
        · exact ⟨.stop,trivial,fun hp => False.elim (hpos hp)⟩
      choose q hq using chooseChild
      let tree := RankedRunTree.run i (Fintype.card F) ρ (q ∘ E) 0
      refine ⟨tree, ?_,?_⟩
      · refine ⟨hi,⟨fuel,Nat.lt_succ_self _,fun e=>(hq (E e)).1⟩,?_⟩
        intro de ue _ _
        exact sum_nonneg (fun z _ =>
          mul_nonneg ((rankLaw ρ de ue).nonneg z) (rpow_nonneg
            (div_nonneg (mul_nonneg
              ((q (E (ue z.2))).ev_nonneg _ (fun _=>by split <;> norm_num))
              ((q (E (de z.1))).ev_nonneg _ (fun _=>by split <;> norm_num))) (by norm_num)) _))
      · intro f
        let G := fun z => f (i::z)
        change (reindexLaw (historyPushLaw μ φ) E).ev ((fun e => (q e).ev G) ∘ E) = _
        rw [reindexLaw_ev (historyPushLaw μ φ) E (fun e => (q e).ev G)]
        rw [historyDisintegration μ φ (fun y => f (selectedRunPath obs keep rank T y (fuel+1) t))]
        unfold Law.ev
        apply sum_congr rfl
        intro e _
        by_cases hp : 0<historyFiberMass μ φ e
        · rw [dif_pos hp]
          change historyFiberMass μ φ e*(q e).ev G=_
          apply congrArg (fun x : ℝ => historyFiberMass μ φ e*x)
          rw [(hq e).2 hp G]
          apply finite_ev_congr_support
          intro y hy
          obtain ⟨hm,hφ⟩ := historyFiber_positive_imp μ φ e hp y hy
          have he := runFingerprint_eq_time obs keep rank i (t+1) T y e hφ
          have hi' := (hStart y hm ht).2
          simp only [selectedRunPath,if_pos ht,G,hi',he]
        · have hz : historyFiberMass μ φ e = 0 :=
            le_antisymm (not_lt.mp hp) ((historyPushLaw μ φ).nonneg e)
          rw [dif_neg hp]
          change historyFiberMass μ φ e*(q e).ev G=0
          rw [hz,zero_mul]
    · refine ⟨.stop,trivial,fun f=>?_⟩
      simp_rw [selectedRunPath_outside obs keep rank T _ (fuel+1) t (le_of_not_gt ht)]
      exact (ev_const _ _).symm

end OneExponent

namespace OneExponent
open Finset

def historyConditionalValue {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (f : Y→ℝ) (h : H) : ℝ :=
  if hp : 0<historyFiberMass μ obs h then (historyFiberLaw μ obs h hp).ev f else 0

theorem historyConditionalValue_mul {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (f : Y→ℝ) (h : H) :
    historyFiberMass μ obs h*historyConditionalValue μ obs f h =
    ∑ y ∈ univ.filter (fun y => obs y=h), μ.prob y*f y := by
  unfold historyConditionalValue
  split
  · exact historyFiberMultiply μ obs h _ f
  · rename_i hn
    rw [mul_zero]
    symm
    apply sum_eq_zero
    intro y hy
    have hp : μ.prob y≤historyFiberMass μ obs h :=
      single_le_sum (fun z _=>μ.nonneg z) hy
    have h0 : μ.prob y=0 := le_antisymm (hp.trans (not_lt.mp hn)) (μ.nonneg y)
    rw [h0,zero_mul]

/-- Finite tower property at a coarse observation. The later fine partition
can be a stopping atom; its chronology is a separate proved premise. -/
theorem historyConditionalValue_tower {Y F H : Type} [Fintype Y] [Fintype F]
    [DecidableEq F] [DecidableEq H] (μ : Law Y) (fine : Y→F) (coarse : F→H)
    (f : Y→ℝ) (h : H) :
    ∑ y ∈ univ.filter (fun y => coarse (fine y)=h),
      μ.prob y*historyConditionalValue μ fine f (fine y) =
    ∑ y ∈ univ.filter (fun y => coarse (fine y)=h), μ.prob y*f y := by
  let S := univ.filter (fun y => coarse (fine y)=h)
  change ∑ y ∈ S, μ.prob y*historyConditionalValue μ fine f (fine y) = ∑ y ∈ S, μ.prob y*f y
  rw [← sum_fiberwise S fine, ← sum_fiberwise S fine (fun y=>μ.prob y*f y)]
  apply sum_congr rfl
  intro e _
  by_cases he : coarse e=h
  · have heq : S.filter (fun y => fine y=e) = univ.filter (fun y => fine y=e) := by
      ext y
      simp only [S,mem_filter,mem_univ,true_and]
      exact ⟨fun h=>h.2,fun h=>⟨by simpa [h] using he,h⟩⟩
    rw [heq,← historyConditionalValue_mul μ fine f e, mul_comm]
    unfold historyFiberMass
    rw [mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2,mul_comm]
  · have hEmpty : S.filter (fun y => fine y=e) = ∅ := by
      ext y
      simp only [not_mem_empty,iff_false]
      intro hy
      have he' := (mem_filter.mp hy).2
      have hc := (mem_filter.mp (mem_filter.mp hy).1).2
      exact he (he' ▸ hc)
    rw [hEmpty]
    simp

end OneExponent

namespace OneExponent
open Finset Real

def signedScalar (d : Bool) (x : ℝ) : ℝ := if d then x else -x

def forecastBalance (d : Bool) {I Req : Type} (B : ForecastBook I Req) (i : I) : ℝ :=
  signedScalar d (B.balance i)

def actualForecastSurvives {T depth : ℕ} (e : Fin T→Price)
    (A : Fin T→ForecastAction (DyadicCouponLabel depth))
    (t : Fin T) (i : DyadicCouponLabel depth) (d : Bool) : Prop :=
  ∀ j, t<j → (∃ q, A j=.place q) →
    let k := (dyadicCell i.1 (finestRequest depth (e j))).val
    if d then (i.2.1.val:ℤ) - 3 ≤ (k:ℤ) else (k:ℤ) ≤ (i.2.1.val:ℤ) + 3

theorem forecast_postcross_placements_survive {T depth : ℕ}
    (e : Fin T→Price) (A : Fin T→ForecastAction (DyadicCouponLabel depth))
    (B : Fin T→ForecastBook (DyadicCouponLabel depth) (Fin (2^depth)))
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (hA : ∀ j, A j=forecastAction gridForecastPrice (fun l=>transferWidth l.1.val)
      place (finestRequest depth) (B j) (e j))
    (i : DyadicCouponLabel depth) (d : Bool) (t : Fin T)
    (hActive : ∀ j, t<j → 1 < forecastBalance d (B j) i) :
    actualForecastSurvives e A t i d := by
  intro j hj hPlace
  obtain ⟨q,hq⟩ := hPlace
  have hNo := (forecastAction_place_no_removal gridForecastPrice (fun l=>transferWidth l.1.val)
    place (finestRequest depth) (B j) (e j) q ((hA j).symm.trans hq)).2 i d
  have hL := finestRequest_level_bounds (e j) i.1
  have hB := hActive j hj
  have hw := transferWidth_pos i.1.val
  let w := transferWidth i.1.val
  let x := (i.2.1.val:ℝ)*w
  have hX0 : 0≤x := by dsimp [x,w]; positivity
  have hX1 : x≤1 := by
    have he : (i.2.1.val:ℝ)≤(2:ℝ)^i.1.val := by exact_mod_cast i.2.1.isLt.le
    have hI : (2:ℝ)^i.1.val*w=1 := by dsimp [w,transferWidth]; field_simp
    exact (mul_le_mul_of_nonneg_right he hw.le).trans_eq hI
  have hLR : leftQuote x w ≤ rightQuote x w := by
    apply max_le
    · exact le_min (by norm_num) (by linarith)
    · exact le_min (by linarith) (by linarith)
  have hPx : leftQuote x w ≤ (gridForecastPrice i).val ∧ (gridForecastPrice i).val ≤ rightQuote x w := by
    by_cases hd : i.2.2 = true
    · simp only [gridForecastPrice,hd,if_true]
      exact ⟨le_rfl,hLR⟩
    · simp only [gridForecastPrice,hd,if_false]
      exact ⟨hLR,le_rfl⟩
  cases d
  · simp only [Bool.false_eq_true,if_false] at ⊢
    simp only [forecastBalance,signedScalar, Bool.false_eq_true,if_false] at hB
    simp only [forecastRemovalEligible,Bool.false_eq_true,if_false] at hNo
    apply terminal_request_negative_buffer hw hB hL.1
    rintro ⟨_,h⟩
    exact hNo ⟨by linarith, by linarith [hPx.2]⟩
  · simp only [if_true] at ⊢
    simp only [forecastBalance,signedScalar,if_true] at hB
    simp only [forecastRemovalEligible,if_true] at hNo
    apply terminal_request_positive_buffer hw hB hL.2
    rintro ⟨_,h⟩
    exact hNo ⟨hB,by linarith [hPx.1]⟩

end OneExponent

namespace OneExponent
open Real

theorem grid_price_width_le_one (l : ℕ) : transferWidth l≤1 := by
  have h : (1:ℝ)≤2^l := one_le_pow₀ (by norm_num) (n := l)
  simpa [transferWidth] using (inv_le_one_of_one_le₀ h)

theorem gridForecastPrice_val {depth : ℕ} (i : DyadicCouponLabel depth) :
    (gridForecastPrice i).val = if i.2.2 then
      leftQuote ((i.2.1.val:ℝ)*transferWidth i.1.val) (transferWidth i.1.val)
    else rightQuote ((i.2.1.val:ℝ)*transferWidth i.1.val) (transferWidth i.1.val) := by
  by_cases h : i.2.2=true <;> simp [gridForecastPrice,h]

/-- The actual issued forecast has the one-step exponential control at
the scale of its label, with a charge only in the placement's home sign.
Clipping is handled pointwise, not by asserting drift below the wall. -/
theorem actual_placement_exponential {Y : Type} [Fintype Y] {depth : ℕ}
    (μ : Law Y) (b : Y→Bool) (e : Price) (i : DyadicCouponLabel depth) (d : Bool)
    (hMean : μ.ev (fun y => bitValue (b y))=e.val)
    (hCell : i.2.1=dyadicCell i.1 (finestRequest depth e)) :
    μ.ev (fun y => exp (transferWidth i.1.val *
      (forecastSigned d (gridForecastPrice i) (b y) -
        (if d=i.2.2 then 3*transferWidth i.1.val else 0)))) ≤ 1 := by
  let w := transferWidth i.1.val
  let x := (i.2.1.val:ℝ)*w
  have hw : 0<w := transferWidth_pos _
  have hh : x≤e.val ∧ e.val≤x+w := by
    have h := finestRequest_level_bounds e i.1
    dsimp only at h
    rw [← hCell] at h
    dsimp [x,w]
    constructor
    · exact h.1
    · linarith [h.2]
  have hx : 0≤x := by dsimp [x]; positivity
  have he := e.property.2
  have hBounds := quote_mean_bounds hw.le hx hh he
  have hPx := gridForecastPrice_val i
  change (gridForecastPrice i).val= (if i.2.2 then leftQuote x w else rightQuote x w) at hPx
  apply forecast_signed_step μ d (gridForecastPrice i) b hw.le (grid_price_width_le_one _)
  rw [hMean]
  cases hSign : i.2.2 <;> cases d
  · left
    simp [hSign] at hPx ⊢
    linarith [hBounds.2.1]
  · by_cases hc : 1 ≤ x+2*w
    · right
      constructor
      · simp [hSign]
      · intro y
        have hOne : (gridForecastPrice i).val=1 := by simp [hPx,hSign,rightQuote,min_eq_left hc]
        cases hb : b y <;> simp [forecastSigned,hOne,hb,bitValue]
    · left
      simp only [hSign,Bool.true_eq_false,Bool.false_eq_true,if_false,if_true] at hPx ⊢
      rw [hPx,rightQuote,min_eq_right (le_of_not_ge hc)]
      linarith [hh.2]
  · by_cases hc : x≤w
    · right
      constructor
      · simp [hSign]
      · intro y
        have hZero : (gridForecastPrice i).val=0 := by
          simp [hPx,hSign,leftQuote,max_eq_left (sub_nonpos.mpr hc)]
        cases hb : b y <;> simp [forecastSigned,hZero,hb,bitValue]
    · left
      simp only [hSign,Bool.false_eq_true,if_false,if_true] at hPx ⊢
      rw [hPx,leftQuote,max_eq_right (sub_nonneg.mpr (le_of_not_ge hc))]
      linarith [hh.1]
  · left
    simp [hSign] at hPx ⊢
    linarith [hBounds.1]

theorem actual_removal_exponential {Y I : Type} [Fintype Y]
    (μ : Law Y) (b : Y→Bool) (e : Price) (price : I→Price) (width balance : I→ℝ)
    (i : I) (d : Bool) (hw₀ : 0≤width i) (hw₁ : width i≤1)
    (hMean : μ.ev (fun y => bitValue (b y))=e.val)
    (h : forecastRemovalEligible price width balance e i d) :
    μ.ev (fun y => exp (width i*forecastSigned d (price i) (b y))) ≤ 1 := by
  have hd : (if d then e.val-(price i).val else (price i).val-e.val) ≤ -width i := by
    cases d
    · exact (show balance i < -1 ∧ _ from h).2
    · exact (show 1 < balance i ∧ _ from h).2
  have hh := forecast_signed_step μ d (price i) b (charge := 0) hw₀ hw₁
    (Or.inl (by rw [hMean,zero_sub]; exact hd))
  simpa only [sub_zero] using hh
end OneExponent

namespace OneExponent
open Finset

def rankTake (x : ℕ→ℝ) (cut : ℝ) (i : ℕ) : ℝ :=
  rankClip (x i) (x (i+1)) cut - x i

theorem rankTake_eq_overlap (x : ℕ→ℝ) (hx : Monotone x) (h0 : x 0=0) (r : ℝ) (i : ℕ) :
    rankTake x r i = rankOverlap (x i) (x (i+1)) 0 r := by
  simp only [rankTake,rankOverlap,rankClip]
  have hi : 0 ≤ x i := h0 ▸ hx (Nat.zero_le _)
  rw [max_eq_left hi,min_eq_right (hx (Nat.le_succ _))]

theorem rankTake_mass (x : ℕ→ℝ) (N : ℕ) (hx : Monotone x) (h0 : x 0=0) (h1 : x N=1)
    (r : ℝ) (hR₀ : 0 ≤ r) (hR₁ : r ≤ 1) :
    ∑ i∈range N, rankTake x r i = r := by
  calc
    _ = ∑ i∈range N, rankOverlap 0 r (x i) (x (i+1)) := by
      apply sum_congr rfl
      intro i _
      rw [rankTake_eq_overlap x hx h0,rankOverlap_symmetric (hx (Nat.le_succ _)) hR₀]
    _ = _ := by simpa using rankOverlap_partition x N h0 h1 le_rfl hR₀ hR₁

theorem rankTake_nonneg (x : ℕ→ℝ) (hx : Monotone x) (r : ℝ) (i : ℕ) :
    0 ≤ rankTake x r i := sub_nonneg.mpr (le_min (hx (Nat.le_succ _)) (le_max_left _ _))

theorem rankTake_le_width (x : ℕ→ℝ) (r : ℝ) (i : ℕ) :
    rankTake x r i ≤ x (i+1)-x i :=
  sub_le_sub_right (min_le_left _ _) _

theorem rankTake_full (x : ℕ→ℝ) (r : ℝ) (i : ℕ) (h : x (i+1)≤r) :
    rankTake x r i=x (i+1)-x i := by
  unfold rankTake rankClip
  rw [min_eq_left (h.trans (le_max_right _ _))]

theorem rankTake_zero (x : ℕ→ℝ) (hx : Monotone x) (r : ℝ) (i : ℕ) (h : r ≤ x i) :
    rankTake x r i=0 := by
  unfold rankTake rankClip
  rw [max_eq_left h,min_eq_right (hx (Nat.le_succ _)),sub_self]

/-- Exact top-quantile maximal comparison at arbitrary fractions inside
an atom. No grid alignment or atom splitting assumption is required. -/
theorem numeric_quantile_cut (x f take : ℕ→ℝ) (N i : ℕ)
    (hX : Monotone x) (h0 : x 0=0) (h1 : x N=1) (hf : Antitone f)
    {r cut : ℝ} (hR : 0 < r) (hR₁ : r ≤ 1) (_hi : i < N)
    (hIt : x i ≤ r ∧ r ≤ x (i+1))
    (hTake : ∀ k < N, 0 ≤ take k ∧ take k ≤ x (k+1)-x k)
    (hMass : r≤∑ k∈range N, take k)
    (hMoment : cut*(∑ k∈range N,take k) ≤ ∑ k∈range N,take k*f k) :
    cut*r ≤ ∑ k∈range N, rankTake x r k * f k := by
  let q := f i
  have hpt (j : ℕ) (hj : j∈range N) : (take j-rankTake x r j)*(f j-q)≤0 := by
    by_cases hj₀ : j < i
    · rw [rankTake_full x r j ((hX hj₀).trans hIt.1)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hTake j (mem_range.mp hj)).2)
        (sub_nonneg.mpr (hf hj₀.le))
    · by_cases he : i=j
      · simp [he,q]
      · have hij : i < j := lt_of_le_of_ne (Nat.le_of_not_gt hj₀) he
        rw [rankTake_zero x hX r j (hIt.2.trans (hX hij)),sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hTake j (mem_range.mp hj)).1 (sub_nonpos.mpr (hf hij.le))
  have hS := sum_nonpos hpt
  have hT := rankTake_mass x N hX h0 h1 r hR.le hR₁
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,hT] at hS
  have hTop (j : ℕ) (hj : j∈range N) : rankTake x r j*q ≤ rankTake x r j*f j := by
    by_cases hl : j ≤ i
    · exact mul_le_mul_of_nonneg_left (hf hl) (rankTake_nonneg x hX r j)
    · rw [rankTake_zero x hX r j (hIt.2.trans (hX (by omega))),zero_mul,zero_mul]
  have hTop' := sum_le_sum hTop
  rw [← sum_mul,hT] at hTop'
  by_cases he : cut ≤ q
  · exact (mul_le_mul_of_nonneg_right he hR.le).trans ((by rw [mul_comm]; exact hTop') : q*r ≤ _)
  · have hh := mul_le_mul_of_nonneg_right hMass (sub_nonneg.mpr (le_of_not_ge he))
    nlinarith only [hh,hMoment,hS]

end OneExponent
namespace OneExponent
open Finset

/-- The exact sorted union of any finite collection of rank breakpoints.
It uses arbitrary real breakpoints and never introduces a numerical mesh. -/
theorem exact_common_grid (S : Finset ℝ)
    (hS : ∀ t∈S, 0≤t ∧ t≤1) :
    ∃ N > 0, ∃ z : ℕ→ℝ,
      Monotone z ∧ z 0 = 0 ∧ z N = 1 ∧
      (∀ k<N, z k<z (k+1)) ∧ (∀ t∈S, ∃ k≤N, z k=t) := by
  classical
  let E := insert 0 (insert 1 S)
  have h0 : (0:ℝ)∈E := by simp [E]
  have h1 : (1:ℝ)∈E := by simp [E]
  have hE (u : ℝ) (hu : u∈E) : 0≤u ∧ u≤1 := by
    simp only [E,mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · norm_num
    · norm_num
    · exact hS u hu
  have hcard : 2≤E.card := by
    have ha : ({0,1}:Finset ℝ) ⊆ E := fun y hy => by
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact h0
      · exact h1
    simpa using card_le_card ha
  let N := E.card-1
  have hN : N+1=E.card := by omega
  let e := E.orderIsoOfFin hN.symm
  let z := fun k => if hk : k≤N then ((e ⟨k,by omega⟩).val) else 1
  have hin (k : ℕ) (hk : k≤N) : z k∈E := by
    simp [z,hk]
  have hlt (i j : ℕ) (hij : i<j) (hj : j≤N) : z i<z j := by
    have hi : i≤N := hij.le.trans hj
    simp only [z,dif_pos hi,dif_pos hj]
    exact e.strictMono (show (⟨i,by omega⟩ : Fin (N+1)) < ⟨j,by omega⟩ from hij)
  have hend (u : ℝ) (hu : u∈E) : ∃ k≤N, z k=u := by
    let i := e.symm ⟨u,hu⟩
    have hi : i.val≤N := Nat.lt_succ_iff.mp i.isLt
    refine ⟨i.val,hi,?_⟩
    simp [z,hi,i]
  have hz : Monotone z := by
    intro i j hij
    by_cases hj : j≤N
    · exact (hij.eq_or_lt.elim (fun h=>h ▸ le_rfl) (fun h=>(hlt i j h hj).le))
    · rw [show z j=1 by simp [z,hj]]
      by_cases hi : i≤N
      · exact (hE (z i) (hin i hi)).2
      · simp [z,hi]
  have hz0 : z 0=0 := by
    obtain ⟨k,hk,hv⟩ := hend 0 h0
    exact le_antisymm (hv ▸ hz (Nat.zero_le k)) (hE _ (hin 0 (Nat.zero_le _))).1
  have hz1 : z N=1 := by
    obtain ⟨k,hk,hv⟩ := hend 1 h1
    exact le_antisymm (hE _ (hin N le_rfl)).2 (hv ▸ hz hk)
  exact ⟨N,by omega,z,hz,hz0,hz1,(fun i hi=>hlt i (i+1) (by omega) (by omega)),
    fun u hu => hend u (by simp [E,hu])⟩

/-- Every open cell of the exact refinement lies inside one old atom;
choosing it never bisects one unregistered breakpoint. -/
theorem grid_enclosing_atom (x z : ℕ→ℝ) (N M : ℕ)
    (_hx : Monotone x) (hz : Monotone z) (hx0 : x 0=0) (hxN : x N=1)
    (hz0 : z 0=0) (hzM : z M=1)
    (hs : ∀ k<M, z k < z (k+1))
    (href : ∀ j≤N, ∃ k≤M, z k=x j)
    (k : ℕ) (hk : k<M) :
    ∃ j<N, x j≤z k ∧ z (k+1)≤x (j+1) := by
  classical
  let good := fun j => x j≤z k
  have h0 : good 0 := by dsimp [good]; rw [hx0,← hz0]; exact hz (Nat.zero_le _)
  let j := Nat.findGreatest good N
  have hj : j≤N := Nat.findGreatest_le N
  have hgood : good j := Nat.findGreatest_spec (Nat.zero_le N) h0
  have hnot : ¬ good N := by
    dsimp [good]
    rw [hxN]
    have h := hz (show k+1≤M by omega)
    rw [hzM] at h
    linarith [hs k hk]
  have hjN : j<N := lt_of_le_of_ne hj (fun h => hnot (h ▸ hgood))
  have hnext : ¬good (j+1) := fun h => by
    have h' := Nat.le_findGreatest (by omega : j+1≤N) h
    change j+1≤j at h'
    omega
  obtain ⟨i,hi,hEq⟩ := href (j+1) (by omega)
  refine ⟨j,hjN,hgood,?_⟩
  have hik : k < i := by
    by_contra! h
    exact hnext (by dsimp [good]; rw [← hEq]; exact hz h)
  rw [← hEq]
  exact hz (by omega)

theorem grid_atom_order (x z : ℕ→ℝ) (hx : Monotone x)
    (L : ℕ) (h : ∀ j<L, z j<z (j+1)) (j k r s : ℕ)
    (_hj : j<L) (hk : k<L) (hjk : j≤k)
    (hr : x r≤z j ∧ z (j+1)≤x (r+1))
    (hs : x s≤z k ∧ z (k+1)≤x (s+1))
    (hz : Monotone z) : r≤s := by
  by_contra! hsr
  have hxs := hx (show s+1≤r by omega)
  have hzk := hz hjk
  linarith [h k hk, hxs, hzk, hr.1, hs.2]

end OneExponent

namespace OneExponent
open Finset

theorem rankOverlap_eq_max_min {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) :
    rankOverlap a b c d = max 0 (min b d-max a c) := by
  unfold rankOverlap rankClip
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem grid_atom_unique_if_positive_overlap (x z : ℕ→ℝ) (hx : Monotone x)
    (j r k : ℕ) (hContain : x r≤z k ∧ z (k+1)≤x (r+1))
    (hWidth : z k≤z (k+1))
    (hPos : 0<rankOverlap (x j) (x (j+1)) (z k) (z (k+1))) :
    j=r := by
  rw [rankOverlap_eq_max_min (hx (Nat.le_succ _)) hWidth] at hPos
  have hp : 0<min (x (j+1)) (z (k+1))-max (x j) (z k) := by
    simpa only [lt_max_iff,lt_irrefl,false_or] using hPos
  apply le_antisymm
  · by_contra! hs
    have h := hx (show r+1≤j by omega)
    linarith [min_le_right (x (j+1)) (z (k+1)),le_max_left (x j) (z k),hContain.2,h]
  · by_contra! hs
    have h := hx (show j+1≤r by omega)
    linarith [min_le_left (x (j+1)) (z (k+1)),le_max_right (x j) (z k),hContain.1,h]

/-- Exact two-dimensional mass conservation under a common grid;
fine atoms are pushed to their enclosing coarse-rank pair. -/
theorem grid_pair_push_mass (x y z : ℕ→ℝ) (M : ℕ) (hx : Monotone x) (hy : Monotone y)
    (hz : Monotone z) (hz0 : z 0=0) (hzM : z M=1)
    (ix iy : ℕ→ℕ)
    (hMapX : ∀ k<M, x (ix k)≤z k ∧ z (k+1)≤x (ix k+1))
    (hMapY : ∀ k<M, y (iy k)≤z k ∧ z (k+1)≤y (iy k+1))
    (i j : ℕ) (hi₀ : 0≤x i) (_hj₀ : 0≤y j) (hi₁ : x (i+1)≤1) (_hj₁ : y (j+1)≤1) :
    ∑ k ∈ range M, (if ix k=i ∧ iy k=j then z (k+1)-z k else 0) =
      rankOverlap (x i) (x (i+1)) (y j) (y (j+1)) := by
  let a := max (x i) (y j)
  let b := min (x (i+1)) (y (j+1))
  have ha : 0≤a := hi₀.trans (le_max_left _ _)
  have hb : b≤1 := (min_le_left _ _).trans hi₁
  by_cases hab : a≤b
  · calc
      _ = ∑ k ∈ range M, rankOverlap a b (z k) (z (k+1)) := by
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        have hzk := hz (Nat.le_succ k)
        by_cases hpair : ix k=i ∧ iy k=j
        · have hX := hMapX k hk'; rw [hpair.1] at hX
          have hY := hMapY k hk'; rw [hpair.2] at hY
          have ha' : a≤z k := max_le hX.1 hY.1
          have hb' : z (k+1)≤b := le_min hX.2 hY.2
          rw [if_pos hpair,rankOverlap_eq_max_min hab hzk,
            min_eq_right hb',max_eq_right ha',max_eq_right (sub_nonneg.mpr hzk)]
        · rw [if_neg hpair]
          symm
          apply le_antisymm _ (rankOverlap_nonneg hzk)
          by_contra! hpos
          have hp := hpos
          rw [rankOverlap_eq_max_min hab hzk] at hp
          have hp' : 0<min b (z (k+1))-max a (z k) := by
            simpa only [lt_max_iff,lt_irrefl,false_or] using hp
          have hX : 0<rankOverlap (x i) (x (i+1)) (z k) (z (k+1)) := by
            rw [rankOverlap_eq_max_min (hx (Nat.le_succ _)) hzk]
            have h1 : min b (z (k+1))≤min (x (i+1)) (z (k+1)) :=
              min_le_min_right _ (min_le_left _ _)
            have h2 : max (x i) (z k)≤max a (z k) := max_le_max_right _ (le_max_left _ _)
            exact lt_max_of_lt_right (by linarith)
          have hY : 0<rankOverlap (y j) (y (j+1)) (z k) (z (k+1)) := by
            rw [rankOverlap_eq_max_min (hy (Nat.le_succ _)) hzk]
            have h1 : min b (z (k+1))≤min (y (j+1)) (z (k+1)) :=
              min_le_min_right _ (min_le_right _ _)
            have h2 : max (y j) (z k)≤max a (z k) := max_le_max_right _ (le_max_right _ _)
            exact lt_max_of_lt_right (by linarith)
          exact hpair ⟨(grid_atom_unique_if_positive_overlap x z hx i (ix k) k (hMapX k hk') hzk hX).symm,
            (grid_atom_unique_if_positive_overlap y z hy j (iy k) k (hMapY k hk') hzk hY).symm⟩
      _ = b-a := rankOverlap_partition z M hz0 hzM ha hab hb
      _ = _ := by
        rw [rankOverlap_eq_max_min (hx (Nat.le_succ _)) (hy (Nat.le_succ _))]
        exact (max_eq_right (sub_nonneg.mpr hab)).symm
  · have hz₁ (k : ℕ) (hk : k∈range M) : ¬(ix k=i ∧ iy k=j) := by
      rintro ⟨heX,heY⟩
      have hX := hMapX k (mem_range.mp hk); rw [heX] at hX
      have hY := hMapY k (mem_range.mp hk); rw [heY] at hY
      exact hab ((max_le hX.1 hY.1).trans ((hz (Nat.le_succ k)).trans (le_min hX.2 hY.2)))
    rw [sum_eq_zero (fun k hk=>if_neg (hz₁ k hk)),
      rankOverlap_eq_max_min (hx (Nat.le_succ _)) (hy (Nat.le_succ _))]
    exact (max_eq_left (sub_nonpos.mpr (le_of_not_ge hab))).symm

end OneExponent

namespace OneExponent
open Finset

/-- The fine-cell indicator is exactly interval overlap, not a sampled
assignment at a center. Boundary atoms and empty cells receive zero. -/
theorem grid_overlap_cell (x z : ℕ→ℝ) (hx : Monotone x) (hz : Monotone z)
    (j k r : ℕ) (h : x r≤z k ∧ z (k+1)≤x (r+1)) :
    rankOverlap (x j) (x (j+1)) (z k) (z (k+1)) =
      if r=j then z (k+1)-z k else 0 := by
  have hp := hz (Nat.le_succ k)
  by_cases he : r=j
  · subst r
    rw [if_pos rfl,rankOverlap_eq_max_min (hx (Nat.le_succ j)) hp,
      min_eq_right h.2,max_eq_right h.1,max_eq_right (sub_nonneg.mpr hp)]
  · rw [if_neg he]
    apply le_antisymm _ (rankOverlap_nonneg hp)
    by_contra! hpos
    exact he (grid_atom_unique_if_positive_overlap x z hx j r k h hp hpos).symm

theorem grid_prefix_mass_exact (x z : ℕ→ℝ) (hx : Monotone x) (hz : Monotone z)
    (j R : ℕ) (which : ℕ→ℕ)
    (h : ∀ k<R, x (which k)≤z k ∧ z (k+1)≤x (which k+1))
    (hx0 : 0≤x j) (hz0 : z 0=0) :
    ∑ k∈range R, (if which k=j then z (k+1)-z k else 0) =
      rankClip (x j) (x (j+1)) (z R) - x j := by
  calc
    _ = ∑ k∈range R, rankOverlap (x j) (x (j+1)) (z k) (z (k+1)) := by
      apply sum_congr rfl
      intro k hk
      exact (grid_overlap_cell x z hx hz j k (which k) (h k (mem_range.mp hk))).symm
    _ = _ := by rw [rankOverlap_sum,hz0]; simp [rankClip,max_eq_left hx0,min_eq_right (hx (Nat.le_succ j))]

end OneExponent

namespace OneExponent
open Finset

theorem grid_prefix_load_exact (x z : ℕ→ℝ) (hx : Monotone x) (hz : Monotone z)
    (N R : ℕ) (which : ℕ→Fin N) (f : ℕ→ℝ)
    (h : ∀ k<R, x (which k)≤z k ∧ z (k+1)≤x ((which k).val+1))
    (hx0 : x 0=0) (hz0 : z 0=0) :
    ∑ k∈range R, (z (k+1)-z k)*f (which k) =
      ∑ j : Fin N, (rankClip (x j) (x (j.val+1)) (z R)-x j)*f j := by
  rw [← sum_fiberwise (range R) which]
  apply sum_congr rfl
  intro j _
  have hCalc := grid_prefix_mass_exact x z hx hz j.val R (fun k => (which k).val)
    h (hx0 ▸ hx (Nat.zero_le _)) hz0
  simp_rw [← Fin.ext_iff] at hCalc
  rw [← hCalc,← sum_filter,sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [(mem_filter.mp hk).2]

theorem grid_pair_push_expectation {N P : ℕ} (x y z : ℕ→ℝ) (M : ℕ)
    (hx : Monotone x) (hy : Monotone y) (hz : Monotone z)
    (hx0 : x 0=0) (hxN : x N=1) (hy0 : y 0=0) (hyP : y P=1)
    (hz0 : z 0=0) (hzM : z M=1)
    (ix : ℕ→Fin N) (iy : ℕ→Fin P)
    (hX : ∀ k<M, x (ix k)≤z k ∧ z (k+1)≤x ((ix k).val+1))
    (hY : ∀ k<M, y (iy k)≤z k ∧ z (k+1)≤y ((iy k).val+1))
    (f : Fin N × Fin P→ℝ) :
    ∑ k∈range M, (z (k+1)-z k)*f (ix k,iy k) =
      (commonRankLaw x y hx hy hx0 hxN hy0 hyP).ev f := by
  classical
  rw [← sum_fiberwise (range M) (fun k => (ix k,iy k))]
  unfold Law.ev
  apply sum_congr rfl
  intro p _
  have h₁ : 0≤x p.1 := hx0 ▸ hx (Nat.zero_le _)
  have h₂ : 0≤y p.2 := hy0 ▸ hy (Nat.zero_le _)
  have h₃ : x (p.1.val+1)≤1 := hxN ▸ hx p.1.isLt
  have h₄ : y (p.2.val+1)≤1 := hyP ▸ hy p.2.isLt
  have H := grid_pair_push_mass x y z M hx hy hz hz0 hzM
    (fun k => (ix k).val) (fun k => (iy k).val) hX hY p.1.val p.2.val h₁ h₂ h₃ h₄
  have H' : (∑ k∈range M, if (ix k,iy k)=p then z (k+1)-z k else 0) = rankOverlap (x p.1) (x (p.1.val+1)) (y p.2) (y (p.2.val+1)) := by
    simpa only [Prod.ext_iff,← Fin.ext_iff] using H
  clear H
  change _ = rankOverlap (x p.1) (x (p.1.val+1)) (y p.2) (y (p.2.val+1)) * f p
  rw [← H', ← sum_filter, sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [(mem_filter.mp hk).2]

end OneExponent

namespace OneExponent
open Finset

/-- One exact finite refinement simultaneously covers every curve in a finite
family; the map to enclosing atoms is monotone and defined on the whole
index type so subsequent weighted Hardy sums need no clipping convention. -/
theorem finite_curve_refinement {I : Type} [Fintype I] (N : ℕ) (hN : 0<N)
    (x : I→ℕ→ℝ) (hx : ∀ i, Monotone (x i)) (h0 : ∀ i, x i 0=0) (h1 : ∀ i, x i N=1) :
    ∃ M>0, ∃ (z : ℕ→ℝ) (place : I→ℕ→Fin N),
      Monotone z ∧ z 0=0 ∧ z M=1 ∧
      (∀ k<M, z k<z (k+1)) ∧
      (∀ i k, k<M → x i (place i k)≤z k ∧ z (k+1)≤x i ((place i k).val+1)) ∧
      (∀ i, Monotone (place i)) := by
  classical
  let S := (univ : Finset (I×Fin (N+1))).image (fun p => x p.1 p.2.val)
  have hS (t : ℝ) (ht : t∈S) : 0≤t ∧ t≤1 := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp ht
    exact ⟨h0 p.1 ▸ hx p.1 (Nat.zero_le p.2.val),h1 p.1 ▸ hx p.1 (Nat.lt_succ_iff.mp p.2.isLt)⟩
  obtain ⟨M,hM,z,hz,hz0,hz1,hStrict,hMap⟩ := exact_common_grid S hS
  have hCuts (i : I) (k : ℕ) (hk : k≤N) : ∃ j≤M, z j=x i k :=
    hMap _ (mem_image.mpr ⟨(i,⟨k,by omega⟩),mem_univ _,rfl⟩)
  have he (i : I) (k : ℕ) : ∃ j : Fin N, k<M →
      x i j≤z k ∧ z (k+1)≤x i (j.val+1) := by
    by_cases hk : k<M
    · obtain ⟨j,hj,h⟩ := grid_enclosing_atom (x i) z N M (hx i) hz (h0 i) (h1 i) hz0 hz1
        hStrict (hCuts i) k hk
      exact ⟨⟨j,hj⟩,fun _=>h⟩
    · exact ⟨⟨N-1,by omega⟩,fun h=>False.elim (hk h)⟩
  choose p hp using he
  let place := fun i k => if k<M then p i k else ⟨N-1,by omega⟩
  have hContain (i : I) (k : ℕ) (hk : k<M) :
      x i (place i k)≤z k ∧ z (k+1)≤x i ((place i k).val+1) := by
    simpa [place,hk] using hp i k hk
  refine ⟨M,hM,z,place,hz,hz0,hz1,hStrict,hContain,?_⟩
  intro i a b hab
  by_cases hb : b<M
  · have ha := hab.trans_lt hb
    exact grid_atom_order (x i) z (hx i) M hStrict a b _ _
      ha hb hab (hContain i a ha) (hContain i b hb) hz
  · change (place i a).val≤(place i b).val
    have H := (place i a).isLt
    simpa [place,hb] using (show (place i a).val≤N-1 by omega)

end OneExponent
namespace OneExponent
open Finset

def rankIncrement (f : ℕ→ℝ) (i : ℕ) : ℝ := f i-f (i+1)

theorem rankLayerCake (f : ℕ→ℝ) (N r : ℕ) (hr : r ≤ N) (hN : f N=0) :
    (∑ j ∈ range N, if r ≤ j then rankIncrement f j else 0)=f r := by
  rw [← sum_filter]
  have hf : (range N).filter (fun j=>r ≤ j)=Ico r N := by
    ext j; simp [and_comm]
  rw [hf]
  simp only [rankIncrement, ← neg_sub (f (_+1)) (f _),sum_neg_distrib,sum_Ico_sub f hr,hN]
  ring

theorem commonRankLaw_threshold_mass {N M : ℕ} (x y : ℕ→ℝ)
    (hx : Monotone x) (hy : Monotone y) (hx0 : x 0=0) (hx1 : x N=1)
    (hy0 : y 0=0) (hy1 : y M=1) (i j : ℕ) (hi : i ≤ N) (hj : j ≤ M) :
    (commonRankLaw x y hx hy hx0 hx1 hy0 hy1).ev
      (fun r => if r.1.val < i ∧ r.2.val < j then (1:ℝ) else 0) = min (x i) (y j) := by
  classical
  unfold Law.ev
  rw [Fintype.sum_prod_type]
  change (∑ r : Fin N, ∑ s : Fin M, rankOverlap (x r) (x (r.val+1)) (y s) (y (s.val+1)) *
    (if r.val < i ∧ s.val < j then 1 else 0)) = _
  rw [Fin.sum_univ_eq_sum_range (fun r => ∑ s : Fin M,
    rankOverlap (x r) (x (r+1)) (y s) (y (s.val+1)) *
    (if r < i ∧ s.val < j then 1 else 0))]
  have hInnerConversion (r : ℕ) :
      (∑ s : Fin M, rankOverlap (x r) (x (r+1)) (y s) (y (s.val+1)) *
        (if r < i ∧ s.val < j then 1 else 0)) =
      ∑ s∈range M, rankOverlap (x r) (x (r+1)) (y s) (y (s+1)) *
        (if r < i ∧ s < j then 1 else 0) :=
    Fin.sum_univ_eq_sum_range (fun s => rankOverlap (x r) (x (r+1)) (y s) (y (s+1)) *
        (if r < i ∧ s < j then 1 else 0)) M
  simp_rw [hInnerConversion]
  have h_inner (r : ℕ) : ∑ s ∈ range M, rankOverlap (x r) (x (r+1)) (y s) (y (s+1)) *
      (if r < i ∧ s < j then 1 else 0) =
      if r < i then ∑ s∈range j, rankOverlap (x r) (x (r+1)) (y s) (y (s+1)) else 0 := by
    by_cases hr : r < i
    · simp only [hr,true_and,if_true,mul_ite,mul_one,mul_zero,← sum_filter]
      have H : (range M).filter (fun s=>s < j)=range j := by
        ext s; simp only [mem_filter,mem_range]; omega
      rw [H]
    · simp [hr]
  simp_rw [h_inner,← sum_filter]
  have H : (range N).filter (fun r=>r < i)=range i := by
    ext r; simp only [mem_filter,mem_range]; omega
  rw [H]
  exact common_rank_prefix_intersection x y hx hy hx0 hy0 i j

end OneExponent

namespace OneExponent
open Finset

def rankedValue {A : Type} [Fintype A] (f : A→ℝ) (e : Fin (Fintype.card A) ≃ A) (k : ℕ) : ℝ :=
  if h : k < Fintype.card A then f (e ⟨k,h⟩) else 0

theorem rankedValue_antitone {A : Type} [Fintype A] (f : A→ℝ)
    (e : Fin (Fintype.card A) ≃ A) (hf : ∀ y, 0 ≤ f y)
    (he : Antitone (f ∘ e)) : Antitone (rankedValue f e) := by
  intro i j hij
  by_cases hj : j < Fintype.card A
  · have hi := hij.trans_lt hj
    simp only [rankedValue,dif_pos hi,dif_pos hj]
    exact he (show (⟨i,hi⟩ : Fin (Fintype.card A))≤⟨j,hj⟩ from hij)
  · rw [rankedValue,dif_neg hj]
    unfold rankedValue
    split
    · exact hf _
    · exact le_rfl

theorem rankedCDF_prefix_probability {A : Type} [Fintype A] (μ : Law A)
    (e : Fin (Fintype.card A)≃A) (k : ℕ) (hk : k ≤ Fintype.card A) :
    μ.ev (fun y => if (e.symm y).val < k then (1:ℝ) else 0) = rankedCDF μ e k := by
  classical
  unfold Law.ev rankedCDF
  rw [← Fintype.sum_equiv e (fun j => μ.prob (e j)*(if j.val < k then (1:ℝ) else 0)) _ (fun j => by simp)]
  let F := fun j : ℕ => if h : j < Fintype.card A then
    μ.prob (e ⟨j,h⟩)*(if j < k then (1:ℝ) else 0) else 0
  have h2 : (∑ j : Fin (Fintype.card A), μ.prob (e j)*(if j.val < k then (1:ℝ) else 0))
      = ∑ j ∈ range (Fintype.card A), F j := by
    rw [← Fin.sum_univ_eq_sum_range F]
    apply sum_congr rfl
    intro j _
    simp [F,dif_pos j.isLt]
  rw [h2]
  unfold F
  trans ∑ j ∈ range (Fintype.card A), (if j < k then if hj : j < Fintype.card A then μ.prob (e ⟨j,hj⟩) else 0 else 0)
  · apply sum_congr rfl
    intro j hj
    simp [dif_pos (mem_range.mp hj)]
  · rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_range]
    omega

theorem rankLayerCake_expectation {Y I J : Type} [Fintype Y]
    (μ : Law Y) (S : Finset I) (T : Finset J) (a : I→ℝ) (b : J→ℝ)
    (A : I→Y→Bool) (B : J→Y→Bool) :
    μ.ev (fun y => (∑ i∈S, if A i y then a i else 0) * (∑ j∈T, if B j y then b j else 0)) =
      ∑ i∈S, ∑ j∈T, a i*b j* μ.ev (fun y => if A i y && B j y then 1 else 0) := by
  unfold Law.ev
  let F := fun y i j => μ.prob y * ((if A i y then a i else 0) * (if B j y then b j else 0))
  have hL : (∑ y, μ.prob y * ((∑ i ∈ S, if A i y then a i else 0) *
                    (∑ j ∈ T, if B j y then b j else 0))) = ∑ y, ∑ i ∈ S, ∑ j ∈ T, F y i j := by
    apply sum_congr rfl
    intro y _
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
  rw [hL,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  dsimp [F]
  cases e₁ : A i y <;> cases e₂ : B j y <;> simp [e₁,e₂]
  all_goals ring

/-- Sharp finite rearrangement: the common-rank coupling maximizes a
nonnegative product over the exact marginals, including tied or zero atoms. -/
theorem finite_rank_rearrangement {A : Type} [Fintype A] (μ : Law A)
    (f g : A→ℝ) (d u : Fin (Fintype.card A)≃A)
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
    (hd : Antitone (f ∘ d)) (hu : Antitone (g ∘ u)) :
    μ.ev (fun y => f y*g y) ≤ (rankLaw μ d u).ev (fun z => f (d z.1)*g (u z.2)) := by
  classical
  let N := Fintype.card A
  let F := rankedValue f d
  let G := rankedValue g u
  let D := fun i y => decide ((d.symm y).val ≤ i)
  let U := fun j y => decide ((u.symm y).val ≤ j)
  let W := rankLaw μ d u
  have hF : F N=0 := dif_neg (Nat.lt_irrefl _)
  have hG : G N=0 := dif_neg (Nat.lt_irrefl _)
  have hF' (y : A) : f y = ∑ i∈range N, if D i y then rankIncrement F i else 0 := by
    rw [show (∑ i∈range N, if D i y then rankIncrement F i else 0)=
      ∑ i∈range N, if (d.symm y).val ≤ i then rankIncrement F i else 0 by simp [D]]
    rw [rankLayerCake F N _ (d.symm y).isLt.le hF]
    simp [F,rankedValue]
  have hG' (y : A) : g y = ∑ i∈range N, if U i y then rankIncrement G i else 0 := by
    rw [show (∑ i∈range N, if U i y then rankIncrement G i else 0)=
      ∑ i∈range N, if (u.symm y).val ≤ i then rankIncrement G i else 0 by simp [U]]
    rw [rankLayerCake G N _ (u.symm y).isLt.le hG]
    simp [G,rankedValue]
  have hData := finite_layer_cake_joint_le μ (range N) (range N) (rankIncrement F) (rankIncrement G) D U
    (fun i _=>sub_nonneg.mpr (rankedValue_antitone f d hf hd (Nat.le_succ i)))
    (fun j _=>sub_nonneg.mpr (rankedValue_antitone g u hg hu (Nat.le_succ j)))
  simp_rw [← hF',← hG'] at hData
  refine hData.trans_eq ?_
  have hDS (i : ℕ) (hi : i < N) : μ.ev (fun y=>if D i y then 1 else 0)=rankedCDF μ d (i+1) := by
    simpa only [D,decide_eq_true_eq,Nat.lt_succ_iff] using rankedCDF_prefix_probability μ d (i+1) (by omega)
  have hUS (j : ℕ) (hj : j < N) : μ.ev (fun y=>if U j y then 1 else 0)=rankedCDF μ u (j+1) := by
    simpa only [U,decide_eq_true_eq,Nat.lt_succ_iff] using rankedCDF_prefix_probability μ u (j+1) (by omega)
  let D' := fun i (z : Fin N×Fin N) => decide (z.1.val ≤ i)
  let U' := fun j (z : Fin N×Fin N) => decide (z.2.val ≤ j)
  have hCW := rankLayerCake_expectation W (range N) (range N) (rankIncrement F) (rankIncrement G) D' U'
  have hHead (z : Fin N×Fin N) : (∑ i∈range N, if D' i z then rankIncrement F i else 0)=f (d z.1) := by
    have h : z.1.val<Fintype.card A := z.1.isLt
    simpa [D',F,rankedValue,h] using rankLayerCake F N z.1.val z.1.isLt.le hF
  have hTail (z : Fin N×Fin N) : (∑ j∈range N, if U' j z then rankIncrement G j else 0)=g (u z.2) := by
    have h : z.2.val<Fintype.card A := z.2.isLt
    simpa [U',G,rankedValue,h] using rankLayerCake G N z.2.val z.2.isLt.le hG
  simp_rw [hHead,hTail] at hCW
  change _ = W.ev _
  rw [hCW]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [hDS i (mem_range.mp hi),hUS j (mem_range.mp hj)]
  congr 1
  have ht := commonRankLaw_threshold_mass (rankedCDF μ d) (rankedCDF μ u)
    (rankedCDF_mono μ d) (rankedCDF_mono μ u) (by simp [rankedCDF]) (rankedCDF_total μ d)
    (by simp [rankedCDF]) (rankedCDF_total μ u) (i+1) (j+1) (mem_range.mp hi) (mem_range.mp hj)
  simpa only [W,rankLaw,D',U',Bool.and_eq_true,decide_eq_true_eq,Nat.lt_succ_iff] using ht.symm

end OneExponent
namespace OneExponent
open Finset Real

theorem rankValue_on_support {A : Type} [Fintype A] (f : A→ℝ)
    (e : Fin (Fintype.card A)≃A) (j : Fin (Fintype.card A)) :
    rankedValue f e j.val=f (e j) := dif_pos j.isLt

theorem positive_finite_law_card {A : Type} [Fintype A] (μ : Law A) : 0<Fintype.card A := by
  by_contra! h
  have he : (univ : Finset A)=∅ := card_eq_zero.mp (le_antisymm h (Nat.zero_le _))
  have ht := μ.total
  rw [he,sum_empty] at ht
  norm_num at ht

/-- Prefix quantile bound after refining two posterior curves, directly from
the selected maximum-event moment inequality. Any dependence between the
maximum and terminal posterior remains in the original finite law. -/
theorem pointwise_ranked_max_dominated {A : Type} [Fintype A] (μ : Law A) (F M : A→ℝ)
    (d u : Fin (Fintype.card A)≃A)
    (hMF : ∀ c : ℝ,
      c*(∑ y∈univ.filter (fun y=>c≤M y), μ.prob y) ≤
        ∑ y∈univ.filter (fun y=>c≤M y), μ.prob y*F y)
    (hF : ∀ y, 0≤F y) (hu : Antitone (F ∘ u)) (hd : Antitone (M ∘ d))
    (r : ℝ) (hr : 0<r) (hr1 : r≤1) (j k : Fin (Fintype.card A))
    (hU : rankedCDF μ u j.val≤r ∧ r≤rankedCDF μ u (j.val+1))
    (hM : r≤rankedCDF μ d (k.val+1)) :
    M (d k)*r ≤ ∑ i : Fin (Fintype.card A), rankTake (rankedCDF μ u) r i.val * F (u i) := by
  classical
  let N := Fintype.card A
  let x := rankedCDF μ u
  let f := rankedValue F u
  let c := M (d k)
  let mass := fun y => if c≤M y then μ.prob y else 0
  let take := rankedValue mass u
  have hm (i : ℕ) (hi : i<N) : 0≤take i ∧ take i≤x (i+1)-x i := by
    have h := rankedCDF_step μ u (⟨i,hi⟩ : Fin N)
    rw [show x (i+1)-x i=μ.prob (u ⟨i,hi⟩) from h]
    dsimp [take,rankedValue]
    rw [dif_pos hi]
    dsimp only [mass]
    split
    · exact ⟨μ.nonneg _,le_rfl⟩
    · exact ⟨le_rfl,μ.nonneg _⟩
  have hAllMass : (∑ i∈range N,take i) = ∑ y∈univ.filter (fun y=>c≤M y), μ.prob y := by
    calc
      _ = ∑ i : Fin N, take i := (Fin.sum_univ_eq_sum_range take N).symm
      _ = ∑ i : Fin N, mass (u i) := sum_congr rfl (fun i _=>rankValue_on_support mass u i)
      _ = _ := by
        rw [Fintype.sum_equiv u _ mass (fun _=>rfl)]
        exact (sum_filter _ _).symm
  have hAllMoment : (∑ i∈range N,take i*f i) =
      ∑ y∈univ.filter (fun y=>c≤M y), μ.prob y*F y := by
    calc
      _ = ∑ i : Fin N, take i*f i := (Fin.sum_univ_eq_sum_range (fun i=>take i*f i) N).symm
      _ = ∑ i : Fin N, mass (u i)*F (u i) := by
        apply sum_congr rfl
        intro i _
        dsimp only [take,f]
        rw [rankValue_on_support mass u i,rankValue_on_support F u i]
      _ = _ := by
        rw [Fintype.sum_equiv u _ (fun y=>mass y*F y) (fun _=>rfl),sum_filter]
        apply sum_congr rfl
        intro y _
        by_cases h : c≤M y <;> simp [mass,h]
  have hLarge : r≤∑ i∈range N,take i := by
    rw [hAllMass]
    apply hM.trans
    rw [← rankedCDF_prefix_probability μ d (k.val+1) k.isLt]
    unfold Law.ev
    rw [sum_filter]
    apply sum_le_sum
    intro y _
    by_cases hy : (d.symm y).val < k.val+1
    · have hRank : (d.symm y)≤k := by exact Nat.lt_succ_iff.mp hy
      have hc : c≤M y := by simpa [c,Function.comp_def] using hd hRank
      simp [hy,hc]
    · simp [hy,ite_nonneg (μ.nonneg y) le_rfl]
  have hQuant := numeric_quantile_cut x f take N j.val (rankedCDF_mono μ u) (by simp [x,rankedCDF])
    (rankedCDF_total μ u) (rankedValue_antitone F u hF hu) hr hr1 j.isLt hU hm hLarge
    (by rw [hAllMass,hAllMoment]; exact hMF c)
  refine hQuant.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i=>rankTake x r i*f i)]
  apply sum_congr rfl
  intro i _
  dsimp only [f,x]
  rw [rankValue_on_support F u i]

end OneExponent
namespace OneExponent
open Finset Real

/-- Finite correlated conditional maximal inequality in the exact
common-rank law. It applies to arbitrary finite atom sizes. -/
theorem u3_coupled_maximal {s : ℝ} (hs : 0<s) :
    ∃ C>0, ∀ {A : Type} [Fintype A] (μ : Law A)
      (F M : Bool→A→ℝ) (d u : Fin (Fintype.card A)≃A),
      (∀ b y, 0≤F b y ∧ F b y≤M b y) →
      Antitone (F false ∘ d) → Antitone (F true ∘ u) →
      (∀ b c, c*(∑ y∈univ.filter (fun y=>c≤M b y), μ.prob y) ≤
        ∑ y∈univ.filter (fun y=>c≤M b y), μ.prob y*F b y) →
      μ.ev (fun y => (F false y+F true y)*(min (M false y) (M true y))^(1+s)) ≤
        C*(rankLaw μ d u).ev (fun ij => (F false (d ij.1)*F true (u ij.2))^(1+s/2)) := by
  obtain ⟨K,hK,hHardy⟩ := hardy_weighted_finite (show 1<1+s/2 by linarith)
  refine ⟨2*K,by positivity,?_⟩
  classical
  intro A inst μ F M d u hFM hd hu hMax
  let N := Fintype.card A
  have hN : 0<N := positive_finite_law_card μ
  let p := 1+s/2
  have hp : 0≤p := by dsimp [p]; positivity
  have hF (b : Bool) (y : A) : 0≤F b y := (hFM b y).1
  have hM (b : Bool) (y : A) : 0≤M b y := (hF b y).trans (hFM b y).2
  have hPoint (y : A) : (F false y+F true y)*(min (M false y) (M true y))^(1+s) ≤
      2*(M false y*M true y)^p := by
    apply (mul_le_mul_of_nonneg_right (add_le_add (hFM false y).2 (hFM true y).2)
      (rpow_nonneg (le_min (hM false y) (hM true y)) _)).trans
    exact u3_min_integrand hs.le (hM false y) (hM true y)
  obtain ⟨D,hD⟩ := descending_rank_order (M false)
  obtain ⟨U,hU⟩ := descending_rank_order (M true)
  have hRe : μ.ev (fun y => (M false y*M true y)^p) ≤
      (rankLaw μ D U).ev (fun ij => (M false (D ij.1)*M true (U ij.2))^p) := by
    simpa only [mul_rpow (hM false _) (hM true _)] using
      finite_rank_rearrangement μ (fun y=> (M false y)^p) (fun y=>(M true y)^p) D U
        (fun y=>rpow_nonneg (hM false y) _) (fun y=>rpow_nonneg (hM true y) _)
        (fun i j hij=>rpow_le_rpow (hM false _) (hD hij) hp)
        (fun i j hij=>rpow_le_rpow (hM true _) (hU hij) hp)
  let O : Bool×Bool→ Fin N ≃ A := fun q =>
    if q.1 then (if q.2 then U else D) else (if q.2 then u else d)
  let x := fun q=>rankedCDF μ (O q)
  obtain ⟨L,hL,z,place,hz,hz0,hzL,hStrict,hContain,hOrder⟩ :=
    finite_curve_refinement N hN x (fun q=>rankedCDF_mono μ (O q))
      (fun q=>by simp [x,rankedCDF]) (fun q=>rankedCDF_total μ (O q))
  let w := fun k => if k<L then z (k+1)-z k else 1
  let f := fun b k => if k<L then F b (O (false,b) (place (false,b) k)) else 0
  let m := fun b k => if k<L then M b (O (true,b) (place (true,b) k)) else 0
  have hw (k : ℕ) : 0<w k := by
    by_cases h : k<L
    · simpa [w,h] using sub_pos.mpr (hStrict k h)
    · simp [w,h]
  have hf (b : Bool) (k : ℕ) : 0≤f b k := by dsimp [f]; split; exact hF _ _; exact le_rfl
  have hm (b : Bool) (k : ℕ) : 0≤m b k := by dsimp [m]; split; exact hM _ _; exact le_rfl
  have hFsort (b : Bool) : Antitone (F b ∘ O (false,b)) := by cases b; exact hd; exact hu
  have hMsort (b : Bool) : Antitone (M b ∘ O (true,b)) := by cases b; exact hD; exact hU
  have hfMono (b : Bool) : Antitone (f b) := by
    intro i j hij
    by_cases hj : j<L
    · have hi := hij.trans_lt hj
      simp only [f,if_pos hi,if_pos hj]
      exact hFsort b (hOrder _ hij)
    · simpa [f,hj] using hf b i
  have hMass (k : ℕ) (hk : k≤L) : hardyPrefixMass w k=z k := by
    unfold hardyPrefixMass
    have hEq : (∑ j∈range k,w j) = ∑ j∈range k, (z (j+1)-z j) :=
      sum_congr rfl (fun j hj=>if_pos ((mem_range.mp hj).trans_le hk))
    rw [hEq,← Nat.Ico_zero_eq_range,sum_Ico_sub z (Nat.zero_le k),hz0,sub_zero]
  have hDom (b : Bool) (k : ℕ) : m b k≤hardyWeightedAverage w (f b) (k+1) := by
    by_cases hk : k<L
    · have hk' : k+1≤L := Nat.succ_le_iff.mpr hk
      let j := place (false,b) k
      let r := place (true,b) k
      have hR : 0<z (k+1) := (hz0 ▸ hz (Nat.zero_le k)).trans_lt (hStrict k hk)
      have hR' : z (k+1)≤1 := hzL ▸ hz hk'
      have hU' : x (false,b) j≤z (k+1) ∧ z (k+1)≤x (false,b) (j.val+1) :=
        ⟨(hContain (false,b) k hk).1.trans (hz (Nat.le_succ k)),(hContain (false,b) k hk).2⟩
      have hM' : z (k+1)≤x (true,b) (r.val+1) := (hContain (true,b) k hk).2
      have hd' := pointwise_ranked_max_dominated μ (F b) (M b) (O (true,b)) (O (false,b))
        (hMax b) (hF b) (hFsort b) (hMsort b) (z (k+1)) hR hR' j r hU' hM'
      have hcs (i : Fin N) : rankTake (x (false,b)) (z (k+1)) i.val =
          rankClip (x (false,b) i) (x (false,b) (i.val+1)) (z (k+1))-x (false,b) i := rfl
      let value := rankedValue (F b) (O (false,b))
      have hLoad := grid_prefix_load_exact (x (false,b)) z (rankedCDF_mono μ (O (false,b))) hz
        N (k+1) (place (false,b)) value (fun j hj=>hContain _ j (hj.trans_le hk'))
        (by simp [x,rankedCDF]) hz0
      simp only [value,rankValue_on_support] at hLoad
      unfold hardyWeightedAverage
      rw [show hardyPrefixLoad w (f b) (k+1) =
          ∑ i∈range (k+1), (z (i+1)-z i)*F b (O (false,b) (place (false,b) i)) by
          unfold hardyPrefixLoad
          apply sum_congr rfl
          intro i hi
          have hh := (mem_range.mp hi).trans_le hk'
          rw [show w i=z (i+1)-z i from if_pos hh,
            show f b i=F b (O (false,b) (place (false,b) i)) from if_pos hh]]
      rw [hMass (k+1) hk', le_div_iff₀ hR,hLoad]
      simpa only [m,if_pos hk,hcs] using hd'
    · simpa [m,hk] using hardyWeightedAverage_nonneg w (f b) hw (hf b) (k+1)
  have hHard := hHardy w (fun k=>f false k*f true k) hw (fun k=>mul_nonneg (hf false k) (hf true k)) L
  have hSparse : (∑ k∈range L,w k*(m false k*m true k)^p) ≤
      K*∑ k∈range L,w k*(f false k*f true k)^p := by
    apply (sum_le_sum (s := range L) (fun k _ => ?_)).trans hHard
    apply mul_le_mul_of_nonneg_left _ (hw k).le
    apply rpow_le_rpow (mul_nonneg (hm false k) (hm true k)) _ hp
    apply le_trans _ (weighted_average_product w (f false) (f true) hw (hfMono false) (hfMono true) k)
    exact mul_le_mul (hDom false k) (hDom true k) (hm true k)
      (hardyWeightedAverage_nonneg w (f false) hw (hf false) _)
  have hExact (b : Bool) :
      (∑ k∈range L,w k*(((if b then m else f) false k)*((if b then m else f) true k))^p) =
      (rankLaw μ (O (b,false)) (O (b,true))).ev (fun ij =>
        (((if b then M else F) false (O (b,false) ij.1))*
          ((if b then M else F) true (O (b,true) ij.2)))^p) := by
    have h := grid_pair_push_expectation (x (b,false)) (x (b,true)) z L
      (rankedCDF_mono μ (O (b,false))) (rankedCDF_mono μ (O (b,true))) hz
      (by simp [x,rankedCDF]) (rankedCDF_total μ _) (by simp [x,rankedCDF]) (rankedCDF_total μ _)
      hz0 hzL (place (b,false)) (place (b,true)) (hContain (b,false)) (hContain (b,true))
      (fun ij=>(((if b then M else F) false (O (b,false) ij.1))*
        ((if b then M else F) true (O (b,true) ij.2)))^p)
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    cases b <;> simp [w,hk',m,f]
  have hTrue := hExact true
  have hFalse := hExact false
  simp only [Bool.false_eq_true,if_false,if_true,O] at hTrue hFalse
  rw [hTrue,hFalse] at hSparse
  have hEv := ev_mono μ hPoint
  have hOut : μ.ev (fun y=>2*(M false y*M true y)^p)=2*μ.ev (fun y=>(M false y*M true y)^p) := by
    unfold Law.ev
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  rw [hOut] at hEv
  exact hEv.trans ((mul_le_mul_of_nonneg_left (hRe.trans hSparse) (by norm_num)).trans_eq (by ring))

end OneExponent
namespace OneExponent
open Finset

theorem finite_conditional_multiplier {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (Z : Y→ℝ) (W : H→ℝ) :
    μ.ev (fun y=>W (obs y)*Z y) =
      μ.ev (fun y=>W (obs y)*historyConditionalValue μ obs Z (obs y)) := by
  unfold Law.ev
  rw [← sum_fiberwise univ obs (fun y=>μ.prob y*(W (obs y)*Z y)),
    ← sum_fiberwise univ obs (fun y=>μ.prob y*(W (obs y)*historyConditionalValue μ obs Z (obs y)))]
  apply sum_congr rfl
  intro h _
  let S := univ.filter (fun y=>obs y=h)
  have hL : (∑ y∈S,μ.prob y*(W (obs y)*Z y))=
      W h*∑ y∈S,μ.prob y*Z y := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
    ring
  have hR : (∑ y∈S,μ.prob y*(W (obs y)*historyConditionalValue μ obs Z (obs y)))=
      W h*historyFiberMass μ obs h*historyConditionalValue μ obs Z h := by
    rw [mul_assoc]
    unfold historyFiberMass
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
    ring
  rw [hL,hR,mul_assoc,historyConditionalValue_mul]

end OneExponent

namespace OneExponent
open Finset

theorem historyConditionalValue_tower_exact {Y F H : Type} [Fintype Y] [Fintype F]
    [DecidableEq F] [DecidableEq H] (μ : Law Y) (fine : Y→F) (coarse : F→H)
    (f : Y→ℝ) (h : H) :
    historyConditionalValue μ (coarse ∘ fine) (fun y=>historyConditionalValue μ fine f (fine y)) h =
      historyConditionalValue μ (coarse ∘ fine) f h := by
  by_cases hp : 0<historyFiberMass μ (coarse ∘ fine) h
  · apply (mul_right_inj' hp.ne').mp
    rw [historyConditionalValue_mul,historyConditionalValue_mul]
    exact historyConditionalValue_tower μ fine coarse f h
  · simp [historyConditionalValue,hp]

end OneExponent
namespace OneExponent
open Finset Real

def processPosteriorMax {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : ℕ→Y→H) (T : ℕ) (F : Y→ℝ) (y : Y) : ℝ :=
  ((range (T+1)).image (fun t => historyConditionalValue μ (obs t) F (obs t y))).max'
    (by exact ⟨_,mem_image.mpr ⟨0,mem_range.mpr (Nat.zero_lt_succ _),rfl⟩⟩)

theorem processPosteriorMax_cut_iff {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : ℕ→Y→H) (T : ℕ) (F : Y→ℝ) (y : Y) (cut : ℝ) :
    cut≤processPosteriorMax μ obs T F y ↔
      ∃ t<T+1, cut≤historyConditionalValue μ (obs t) F (obs t y) := by
  classical
  constructor
  · intro h
    have he := max'_mem ((range (T+1)).image (fun t => historyConditionalValue μ (obs t) F (obs t y)))
      (by exact ⟨_,mem_image.mpr ⟨0,mem_range.mpr (Nat.zero_lt_succ _),rfl⟩⟩)
    change processPosteriorMax μ obs T F y ∈ _ at he
    obtain ⟨t,ht,heq⟩ := mem_image.mp he
    exact ⟨t,mem_range.mp ht,heq ▸ h⟩
  · rintro ⟨t,ht,h⟩
    unfold processPosteriorMax
    exact h.trans (le_max' ((range (T+1)).image (fun t => historyConditionalValue μ (obs t) F (obs t y))) _ (mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩))

theorem processPosteriorMax_selected_mass {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (μ : Law Y) (obs : ℕ→Y→H) (T : ℕ) (F : Y→ℝ) (cut : ℝ)
    (hHistory : ∀ t x y, obs t x=obs t y → prefixAgrees obs x y t) :
    cut*(∑ y∈univ.filter (fun y=>cut≤processPosteriorMax μ obs T F y), μ.prob y) ≤
      ∑ y∈univ.filter (fun y=>cut≤processPosteriorMax μ obs T F y), μ.prob y*F y := by
  classical
  let post := fun t => historyConditionalValue μ (obs t) F
  let τ := nextSelected obs (fun j h=>cut≤post j h) 0 (T+1)
  have hp := process_first_crossing_weight μ obs (T+1) post F cut hHistory
    (fun t _ h=> by simpa only [post,mul_comm (historyConditionalValue μ (obs t) F h)] using (historyConditionalValue_mul μ (obs t) F h).le)
  have hiff (y : Y) : τ y<T+1 ↔ cut≤processPosteriorMax μ obs T F y := by
    rw [processPosteriorMax_cut_iff]
    constructor
    · intro h
      have h' := nextSelected_spec obs (fun j h => cut≤post j h) 0 (T+1) y
      exact ⟨τ y,h,(h'.2.1 h).2⟩
    · rintro ⟨t,ht,hh⟩
      have h' := nextSelected_spec obs (fun j h => cut≤post j h) 0 (T+1) y
      have H : t<τ y → False := fun he => h'.2.2 t (Nat.zero_le _) he hh
      exact (le_of_not_gt H).trans_lt ht
  change cut*(∑ y∈univ.filter (fun y=>τ y<T+1), μ.prob y) ≤
      ∑ y∈univ.filter (fun y=>τ y<T+1), μ.prob y*F y at hp
  simpa only [hiff] using hp

end OneExponent
namespace OneExponent
open Finset Real

def restrictRunFingerprint {H : Type} {T : ℕ} (j : ℕ)
    (e : RunFingerprint T H) : RunFingerprint T H :=
  (⟨min j e.1.val,(min_le_right _ _).trans_lt e.1.isLt⟩,
    fun t => if t.val ≤ j then e.2 t else none)

theorem restrictRunFingerprint_nested {H : Type} {T : ℕ} (i j : ℕ) (h : i ≤ j)
    (e : RunFingerprint T H) :
    restrictRunFingerprint i (restrictRunFingerprint j e)=restrictRunFingerprint i e := by
  apply Prod.ext
  · apply Fin.ext
    change min i (min j e.1.val)=min i e.1.val
    rw [← min_assoc,min_eq_left h]
  · funext t
    by_cases ht : t.val ≤ i
    · simp [restrictRunFingerprint,ht,ht.trans h]
    · simp [restrictRunFingerprint,ht]

theorem restrictRunFingerprint_observation_prefix {Y H : Type} {T : ℕ}
    (φ : Y→RunFingerprint T H) (t : ℕ) (x y : Y)
    (h : restrictRunFingerprint t (φ x)=restrictRunFingerprint t (φ y)) :
    prefixAgrees (fun j y=>restrictRunFingerprint j (φ y)) x y t := by
  intro j hj
  simpa only [restrictRunFingerprint_nested j t hj] using congrArg (restrictRunFingerprint j) h

theorem restrictRunFingerprint_terminal {H : Type} {T : ℕ} (e : RunFingerprint T H) :
    restrictRunFingerprint T e=e := by
  apply Prod.ext
  · apply Fin.ext
    exact min_eq_right (Nat.lt_succ_iff.mp e.1.isLt)
  · funext j
    exact if_pos (Nat.lt_succ_iff.mp j.isLt)

theorem historyPushLaw_ev {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (f : H→ℝ) :
    (historyPushLaw μ obs).ev f=μ.ev (fun y=>f (obs y)) := by
  unfold Law.ev
  rw [← sum_fiberwise univ obs (fun y=>μ.prob y*f (obs y))]
  apply sum_congr rfl
  intro h _
  change historyFiberMass μ obs h*f h = _
  unfold historyFiberMass
  rw [sum_mul]
  apply sum_congr rfl
  intro y hy
  rw [(mem_filter.mp hy).2]

theorem historyConditionalValue_known_atom {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (g : H→ℝ) (h : H)
    (hp : 0 < historyFiberMass μ obs h) :
    historyConditionalValue μ obs (fun y=>g (obs y)) h=g h := by
  unfold historyConditionalValue
  rw [dif_pos hp]
  rw [← ev_const (historyFiberLaw μ obs h hp) (g h)]
  apply finite_ev_congr_support
  intro y hy
  exact congrArg g (historyFiber_positive_imp μ obs h hp y hy).2

theorem processPosteriorMax_nonneg {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : ℕ→Y→H) (T : ℕ) (F : Y→ℝ) (y : Y)
    (hF : ∀ y, 0 ≤ F y) : 0 ≤ processPosteriorMax μ obs T F y := by
  have hVal : 0≤historyConditionalValue μ (obs 0) F (obs 0 y) := by
    unfold historyConditionalValue
    split
    · exact (ev_const _ 0).symm.le.trans (ev_mono _ hF)
    · exact le_rfl
  unfold processPosteriorMax
  exact hVal.trans (le_max' ((range (T+1)).image (fun t=>historyConditionalValue μ (obs t) F (obs t y))) _
    (mem_image.mpr ⟨0,mem_range.mpr (Nat.zero_lt_succ _),rfl⟩))

def exitMaximum {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H] {T : ℕ}
    (μ : Law Y) (φ : Y→RunFingerprint T H) (g : RunFingerprint T H→ℝ) (e : RunFingerprint T H) :
    ℝ :=
  ((range (T+1)).image (fun t =>
    historyConditionalValue μ (fun y=>restrictRunFingerprint t (φ y)) (g ∘ φ)
      (restrictRunFingerprint t e))).max'
      (by exact ⟨_,mem_image.mpr ⟨0,mem_range.mpr (Nat.zero_lt_succ _),rfl⟩⟩)

theorem exitMaximum_actual {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H] {T : ℕ}
    (μ : Law Y) (φ : Y→RunFingerprint T H) (g : RunFingerprint T H→ℝ) (y : Y) :
    exitMaximum μ φ g (φ y) =
      processPosteriorMax μ (fun t y=>restrictRunFingerprint t (φ y)) T (g ∘ φ) y := rfl

theorem exitMaximum_dominates {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H] {T : ℕ}
    (μ : Law Y) (φ : Y→RunFingerprint T H) (g : RunFingerprint T H→ℝ)
    (e : RunFingerprint T H) (hp : 0 < historyFiberMass μ φ e) :
    g e ≤ exitMaximum μ φ g e := by
  unfold exitMaximum
  apply le_trans _ (le_max' ((range (T+1)).image _) _ (mem_image.mpr
    ⟨T,mem_range.mpr (Nat.lt_succ_self _),rfl⟩))
  simp_rw [restrictRunFingerprint_terminal]
  exact (historyConditionalValue_known_atom μ φ g e hp).symm.le

theorem exitMaximum_selected_moment {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H] {T : ℕ}
    (μ : Law Y) (φ : Y→RunFingerprint T H) (g : RunFingerprint T H→ℝ) (cut : ℝ) :
    cut * (historyPushLaw μ φ).ev (fun e=>if cut ≤ exitMaximum μ φ g e then 1 else 0) ≤
      (historyPushLaw μ φ).ev (fun e=>if cut ≤ exitMaximum μ φ g e then g e else 0) := by
  classical
  rw [historyPushLaw_ev,historyPushLaw_ev]
  simp_rw [exitMaximum_actual]
  have h := processPosteriorMax_selected_mass μ (fun j y=>restrictRunFingerprint j (φ y)) T
    (g ∘ φ) cut (restrictRunFingerprint_observation_prefix φ)
  simp_rw [Law.ev,mul_ite,mul_one,mul_zero,← sum_filter]
  exact h

end OneExponent
namespace OneExponent
open Finset

/-- Any prefix actually receiving a positive path has positive mass. -/
theorem fiber_positive_of_atom {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (y : Y) (h : 0<μ.prob y) :
    0<historyFiberMass μ obs (obs y) :=
  h.trans_le (single_le_sum (fun z _=>μ.nonneg z) (mem_filter.mpr ⟨mem_univ _,rfl⟩))

def historyConditionalOr {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (f : Y→ℝ) (fallback : ℝ) (h : H) : ℝ :=
  if hp : 0<historyFiberMass μ obs h then (historyFiberLaw μ obs h hp).ev f else fallback

theorem historyConditionalOr_pos {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (f : Y→ℝ) (fallback : ℝ) (h : H)
    (hp : 0<historyFiberMass μ obs h) :
    historyConditionalOr μ obs f fallback h=historyConditionalValue μ obs f h := by
  simp [historyConditionalOr,historyConditionalValue,hp]

theorem historyConditionalValue_respects_positive_support {Y H : Type}
    [Fintype Y] [DecidableEq H] (μ : Law Y) (obs : Y→H) (f g : Y→ℝ)
    (h : ∀ y, 0<μ.prob y → f y=g y) (e : H) :
    historyConditionalValue μ obs f e=historyConditionalValue μ obs g e := by
  unfold historyConditionalValue
  split
  · apply finite_ev_congr_support
    intro y hy
    exact h y (historyFiber_positive_imp μ obs e _ y hy).1
  · rfl

theorem historyConditionalValue_at_most_one {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (f : Y→ℝ) (hf : ∀ y, f y≤1) (h : H) :
    historyConditionalValue μ obs f h≤1 := by
  unfold historyConditionalValue
  split
  · exact (ev_mono _ hf).trans (ev_const _ _).le
  · norm_num

end OneExponent
namespace OneExponent
open Finset Real

theorem exitMaximum_is_nonnegative {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H] {T : ℕ}
    (μ : Law Y) (φ : Y→RunFingerprint T H) (g : RunFingerprint T H→ℝ)
    (hg : ∀ e, 0 ≤ g e) (e : RunFingerprint T H) :
    0 ≤ exitMaximum μ φ g e := by
  have hu : 0 ≤ historyConditionalValue μ (fun y=>restrictRunFingerprint T (φ y)) (g ∘ φ)
    (restrictRunFingerprint T e) := by
    unfold historyConditionalValue
    split
    · exact (ev_const _ 0).symm.le.trans (ev_mono _ (fun y=>hg (φ y)))
    · exact le_rfl
  unfold exitMaximum
  apply hu.trans
  exact le_max' ((range (T+1)).image (fun t =>
    historyConditionalValue μ (fun y=>restrictRunFingerprint t (φ y)) (g ∘ φ)
      (restrictRunFingerprint t e))) _ (mem_image.mpr ⟨T,mem_range.mpr (Nat.lt_succ_self _),rfl⟩)

theorem historyConditionalValue_nonnegative {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (f : Y→ℝ) (hf : ∀ y, 0 ≤ f y) (h : H) :
    0 ≤ historyConditionalValue μ obs f h := by
  unfold historyConditionalValue
  split
  · exact (ev_const _ 0).symm.le.trans (ev_mono _ hf)
  · exact le_rfl

/-- The Appendix B run estimate for a causal coupon count and two
stopped-directional events, with a law-independent constant.
The declared fuel is the true finite observation horizon. -/
theorem coupon_run_to_rank_gain {s : ℝ} (hs : 0 < s) :
    ∃ K>0, ∀ {Y H J : Type} [Fintype Y] [Fintype H] [Fintype J] [DecidableEq H] {T : ℕ}
      (μ : Law Y) (φ : Y→RunFingerprint T H) (E : Bool→Y→Prop) [∀ b, DecidablePred (E b)]
      (clock : J→ℕ) (R : J→RunFingerprint T H→ℝ) (coupon : J→Y→ℝ)
      {h γ : ℝ}, 0 < h → 0 < γ →
      (∀ t e, 0 ≤ R t e) → (∀ t y, 0 ≤ coupon t y) →
      (∀ y, ∑ t,coupon t y ≤ 4*((if E false y then (1:ℝ) else 0)+(if E true y then (1:ℝ) else 0))) →
      (∀ t e, (∑ y∈univ.filter (fun y=>restrictRunFingerprint (clock t) (φ y)=e), μ.prob y*R t e)
        ≤ (4*γ/h)*∑ y∈univ.filter (fun y=>restrictRunFingerprint (clock t) (φ y)=e), μ.prob y*coupon t y) →
      (∀ t, clock t ≤ T) →
      (∀ t y b, R t (restrictRunFingerprint (clock t) (φ y)) ≤
        2*h*historyConditionalValue μ (fun x=>restrictRunFingerprint (clock t) (φ x))
          (fun x=>if E b x then (1:ℝ) else 0) (restrictRunFingerprint (clock t) (φ y))) →
      let ν := historyPushLaw μ φ
      let F := fun b => historyConditionalOr μ φ (fun x=>if E b x then (1:ℝ) else 0) 1
      ∀ d u : Fin (Fintype.card (RunFingerprint T H)) ≃ RunFingerprint T H,
        Antitone (F false ∘ d) → Antitone (F true ∘ u) →
        μ.ev (fun y=>∑ t, (R t (restrictRunFingerprint (clock t) (φ y)))^(2+s)) ≤
          K*γ*h^s*(rankLaw ν d u).ev (fun ij=>((F false (d ij.1)*F true (u ij.2))/4)^(1+s/2)) := by
  classical
  obtain ⟨C,hC,hU⟩ := u3_coupled_maximal hs
  let a := 1+s/2
  let K := 16*(2:ℝ)^(1+s)*C*(4:ℝ)^a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro Y H J Fy Fh Fj Dh T μ φ E DecE clock R coupon h γ hh hγ hR hCoupon hBudget hPay hClock hRsurv ν F d u hd hu
  let obs := fun t y=>restrictRunFingerprint (clock t) (φ y)
  let U := fun b y=>if E b y then (1:ℝ) else 0
  let F₀ := fun b=>historyConditionalValue μ φ (U b)
  let M₀ := fun b=>exitMaximum μ φ (F₀ b)
  let M := fun b e=>if 0<historyFiberMass μ φ e then M₀ b e else 1
  have hCons (b : Bool) (e : RunFingerprint T H) (he : 0<historyFiberMass μ φ e) :
      F b e=F₀ b e := historyConditionalOr_pos μ φ (U b) 1 e he
  have hF₀ (b : Bool) (e : RunFingerprint T H) : 0≤F₀ b e :=
    historyConditionalValue_nonnegative μ φ (U b) (fun y=>by unfold U; split <;> norm_num) e
  have hF (b : Bool) (e : RunFingerprint T H) : 0≤F b e := by
    by_cases hp : 0<historyFiberMass μ φ e
    · rw [hCons b e hp]; exact hF₀ b e
    · change 0≤historyConditionalOr μ φ (U b) 1 e
      simp [historyConditionalOr,hp]
  have hM (b : Bool) (e : RunFingerprint T H) : 0≤M b e := by
    unfold M
    split
    · exact exitMaximum_is_nonnegative μ φ (F₀ b) (hF₀ b) e
    · norm_num
  have hFM (b : Bool) (e : RunFingerprint T H) : F b e≤M b e := by
    by_cases hp : 0<historyFiberMass μ φ e
    · rw [hCons b e hp]
      simpa [M,hp,M₀] using exitMaximum_dominates μ φ (F₀ b) e hp
    · change historyConditionalOr μ φ (U b) 1 e≤M b e
      simp [M,historyConditionalOr,hp]
  have hStop (t : J) (y : Y) (b : Bool) :
      historyConditionalValue μ (obs t) (U b) (obs t y)≤M b (φ y) := by
    by_cases hp : 0<historyFiberMass μ φ (φ y)
    · have h' := historyConditionalValue_tower_exact μ φ (restrictRunFingerprint (clock t)) (U b) (obs t y)
      change historyConditionalValue μ (obs t) (fun y=>F₀ b (φ y)) (obs t y)=
        historyConditionalValue μ (obs t) (U b) (obs t y) at h'
      rw [← h',show M b (φ y)=M₀ b (φ y) from if_pos hp]
      unfold M₀ exitMaximum
      exact le_max' ((range (T+1)).image (fun j => historyConditionalValue μ
        (fun y=>restrictRunFingerprint j (φ y)) (F₀ b ∘ φ) (restrictRunFingerprint j (φ y)))) _
        (mem_image.mpr ⟨clock t,mem_range.mpr (Nat.lt_succ_iff.mpr (hClock t)),rfl⟩)
    · rw [show M b (φ y)=1 from if_neg hp]
      exact historyConditionalValue_at_most_one μ (obs t) (U b)
        (fun x=>by unfold U; split <;> norm_num) (obs t y)
  let V := fun y => min (M false (φ y)) (M true (φ y))
  let B := fun y => 4*(U false y+U true y)
  have hv (y : Y) : 0 ≤ V y := le_min (hM false _) (hM true _)
  have hRM (t : J) (y : Y) : R t (obs t y)≤2*h*V y := by
    have hP (b : Bool) : R t (obs t y)≤2*h*M b (φ y) :=
      (hRsurv t y b).trans (mul_le_mul_of_nonneg_left (hStop t y b) (by positivity))
    by_cases h1 : M false (φ y) ≤ M true (φ y)
    · simpa only [V,min_eq_left h1] using hP false
    · simpa only [V,min_eq_right (le_of_not_ge h1)] using hP true
  have hMom := conditional_run_coupon_charge μ obs R coupon (fun y=>2*h*V y) B hs.le
    (by positivity : 0 ≤ 4*γ/h) hR (fun y=>mul_nonneg (by positivity) (hv y)) hCoupon hRM hBudget hPay
  have hLoc (b : Bool) (c : ℝ) :=
    exitMaximum_selected_moment μ φ (F₀ b) c
  have hMax' (b : Bool) (c : ℝ) :
       c*(∑ e∈univ.filter (fun e=>c≤M b e),ν.prob e) ≤
         ∑ e∈univ.filter (fun e=>c≤M b e),ν.prob e*F b e := by
    have hI : ν.ev (fun e=>if c≤M b e then (1:ℝ) else 0) =
        ν.ev (fun e=>if c≤M₀ b e then (1:ℝ) else 0) := by
      apply finite_ev_congr_support
      intro e he
      change 0<historyFiberMass μ φ e at he
      rw [show M b e=M₀ b e from if_pos he]
    have hZ : ν.ev (fun e=>if c≤M b e then F b e else 0) =
        ν.ev (fun e=>if c≤M₀ b e then F₀ b e else 0) := by
      apply finite_ev_congr_support
      intro e he
      change 0<historyFiberMass μ φ e at he
      rw [show M b e=M₀ b e from if_pos he,hCons b e he]
    have hh := hLoc b c
    change c*ν.ev (fun e=>if c≤M₀ b e then 1 else 0) ≤
      ν.ev (fun e=>if c≤M₀ b e then F₀ b e else 0) at hh
    rw [← hI,← hZ] at hh
    simpa only [Law.ev,mul_ite,mul_zero,mul_one,← sum_filter] using hh
  have hRank := hU ν F M d u (fun b e=>⟨hF b e,hFM b e⟩) hd hu hMax'
  let A := fun e : RunFingerprint T H => (min (M false e) (M true e))^(1+s)
  have hCond (b : Bool) :
      μ.ev (fun y=>A (φ y)*U b y) = ν.ev (fun e=>A e*F b e) := by
    rw [historyPushLaw_ev]
    rw [finite_conditional_multiplier μ φ (U b) A]
    apply finite_ev_congr_support
    intro y hy
    rw [hCons b (φ y) (fiber_positive_of_atom μ φ y hy)]
  have hCoeff : (4*γ/h)*(2*h)^(1+s)*4=16*(2:ℝ)^(1+s)*γ*h^s := by
    rw [mul_rpow (by norm_num : (0:ℝ)≤2) hh.le,rpow_add hh,rpow_one]
    field_simp [hh.ne']
    ring
  have hUnfold : (4*γ/h)*μ.ev (fun y=>(2*h*V y)^(1+s)*B y) =
      16*(2:ℝ)^(1+s)*γ*h^s*ν.ev (fun e=>(F false e+F true e)*A e) := by
    rw [← hCoeff]
    have hRewrite :
        μ.ev (fun y=>(2*h*V y)^(1+s)*B y) =
          (2*h)^(1+s)*4*(μ.ev (fun y=>A (φ y)*U false y)+μ.ev (fun y=>A (φ y)*U true y)) := by
      unfold Law.ev
      rw [← sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro y _
      dsimp only
      rw [mul_rpow (by positivity : 0≤2*h) (hv y)]
      dsimp only [A,V,B]
      ring
    rw [hRewrite,hCond false,hCond true]
    have hA : ν.ev (fun e=>A e*F false e)+ν.ev (fun e=>A e*F true e)
        = ν.ev (fun e=>(F false e+F true e)*A e) := by
      unfold Law.ev
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      ring
    rw [hA]
    ring
  rw [hUnfold] at hMom
  have hScaled :
      (rankLaw ν d u).ev (fun ij=>(F false (d ij.1)*F true (u ij.2))^a) =
      (4:ℝ)^a*(rankLaw ν d u).ev (fun ij=>((F false (d ij.1)*F true (u ij.2))/4)^a) := by
    unfold Law.ev
    rw [mul_sum]
    apply sum_congr rfl
    intro ij _
    have hmul := mul_rpow (by norm_num : (0:ℝ)≤4)
      (div_nonneg (mul_nonneg (hF false (d ij.1)) (hF true (u ij.2))) (by norm_num : (0:ℝ)≤4)) (z := a)
    rw [show 4*((F false (d ij.1)*F true (u ij.2))/4)=F false (d ij.1)*F true (u ij.2) by ring] at hmul
    dsimp only
    rw [hmul]
    ring
  change ν.ev (fun e=>(F false e+F true e)*A e) ≤ C*_ at hRank
  rw [hScaled] at hRank
  exact hMom.trans ((mul_le_mul_of_nonneg_left hRank (by positivity)).trans_eq (by dsimp [K]; ring))
end OneExponent

namespace OneExponent
open Finset

theorem runExit_later_than_prefix {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (rank : ℕ→H→A) (a : A) (start T j : ℕ) (x y : Y)
    (ha : j < runExit obs keep rank a start T x)
    (hp : prefixAgrees obs x y j) :
    j < runExit obs keep rank a start T y := by
  by_contra! h
  let τ := runExit obs keep rank a start T
  have hτx := nextSelected_spec obs (fun t h=>keep t h ∧ rank t h≠a) start T x
  have hτy := nextSelected_spec obs (fun t h=>keep t h ∧ rank t h≠a) start T y
  have ht : τ y < T := h.trans_lt (ha.trans_le hτx.1)
  obtain ⟨hstart,hdiff⟩ := hτy.2.1 ht
  change keep (τ y) (obs (τ y) y) ∧ rank (τ y) (obs (τ y) y) ≠ a at hdiff
  rw [← hp (τ y) h] at hdiff
  exact hτx.2.2 (τ y) hstart (h.trans_lt ha) hdiff

theorem runFingerprint_restrict_plain {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→A)
    (a : A) (start T j : ℕ) (y : Y) (hj : j≤runExit obs keep rank a start T y) :
    restrictRunFingerprint j (runFingerprint obs keep rank a start T y) =
      ⟨⟨j,hj.trans_lt ((nextSelected_spec obs (fun t h=>keep t h ∧ rank t h≠a) start T y).1.trans_lt
        (Nat.lt_succ_self T))⟩,observedVector obs T j y⟩ := by
  apply Prod.ext
  · apply Fin.ext
    exact min_eq_left hj
  · funext k
    by_cases hk : k.val≤j
    · simp [restrictRunFingerprint,runFingerprint,observedVector,hk,hk.trans hj]
    · simp [restrictRunFingerprint,runFingerprint,observedVector,hk]

/-- Before the true differing arrival, conditioning on the stopped
observation is exactly conditioning on the current raw prefix. -/
theorem run_active_prefix_fiber {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→A)
    (a : A) (start T j : ℕ) (x y : Y)
    (ha : j<runExit obs keep rank a start T x) :
    restrictRunFingerprint j (runFingerprint obs keep rank a start T x) =
      restrictRunFingerprint j (runFingerprint obs keep rank a start T y) ↔
      prefixAgrees obs x y j := by
  have hT : j≤T := ha.le.trans (nextSelected_spec obs (fun t h=>keep t h ∧ rank t h≠a) start T x).1
  constructor
  · intro h
    have hTime := congrArg (fun p=>p.1.val) h
    change min j (runExit obs keep rank a start T x) =
      min j (runExit obs keep rank a start T y) at hTime
    rw [min_eq_left ha.le] at hTime
    have hj : j≤runExit obs keep rank a start T y :=
      hTime.le.trans (min_le_right _ _)
    rw [runFingerprint_restrict_plain obs keep rank a start T j x ha.le,
      runFingerprint_restrict_plain obs keep rank a start T j y hj] at h
    exact (observedVector_eq_iff obs T j hT x y).mp (congrArg Prod.snd h)
  · intro h
    have hj := runExit_later_than_prefix obs keep rank a start T j x y ha h
    rw [runFingerprint_restrict_plain obs keep rank a start T j x ha.le,
      runFingerprint_restrict_plain obs keep rank a start T j y hj.le]
    congr 1
    exact (observedVector_eq_iff obs T j hT x y).mpr h

theorem actual_run_survival_event_same {Y H : Type} {n : ℕ}
    (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→Fin n)
    (i : Fin n) (t j T : ℕ) (y : Y) (ht : t≤j)
    (hj : j < runExit obs keep rank i (t+1) T y)
    (P : Fin n→Prop) (hPi : P i) :
    (∀ k, t<k → k<T → keep k (obs k y) → P (rank k (obs k y))) ↔
      ∀ k, j<k → k<T → keep k (obs k y) → P (rank k (obs k y)) := by
  constructor
  · intro h k hk hT hkeep
    exact h k (ht.trans_lt hk) hT hkeep
  · intro h k htk hkT hkeep
    by_cases hjk : j<k
    · exact h k hjk hkT hkeep
    · have hspec := nextSelected_spec obs (fun t h=>keep t h ∧ rank t h≠i) (t+1) T y
      have hRank : rank k (obs k y)=i := Classical.not_not.mp (fun hneq =>
        hspec.2.2 k htk ((not_lt.mp hjk).trans_lt hj) ⟨hkeep,hneq⟩)
      exact hRank ▸ hPi

end OneExponent

namespace OneExponent
open Finset Real

def requestDepth (T : ℕ) : ℕ := ⌈logb 2 (Real.sqrt T)⌉₊

theorem requestDepth_scales {T : ℕ} (hT : 1≤T) :
    Real.sqrt T ≤ (2:ℝ)^requestDepth T ∧
      (2:ℝ)^requestDepth T ≤ 2*Real.sqrt T ∧
      ((requestDepth T+1:ℕ):ℝ) ≤ L T := by
  let z := Real.logb 2 (Real.sqrt T)
  have ht : (1:ℝ)≤T := by exact_mod_cast hT
  have hs : 1≤Real.sqrt T := by simpa using Real.sqrt_le_sqrt ht
  have hz : 0≤z := Real.logb_nonneg (by norm_num) hs
  have hd₁ : z≤(requestDepth T:ℝ) := Nat.le_ceil _
  have hd₂ : (requestDepth T:ℝ)≤z+1 := (Nat.ceil_lt_add_one hz).le
  have he : (2:ℝ)^z=Real.sqrt T := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hsqrt : Real.sqrt T≤T := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hc := Nat.ceil_mono ((Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr hsqrt : z≤Real.logb 2 T)
  refine ⟨?_,?_,?_⟩
  · rw [← Real.rpow_natCast]
    rw [← he]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd₁
  · rw [← Real.rpow_natCast,← he, mul_comm]
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hd₂
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one] at hh
    exact hh
  · unfold L
    change (_:ℝ) ≤ 1 + (⌈Real.logb 2 T⌉₊:ℝ)
    push_cast
    dsimp [requestDepth]
    have hcr : (⌈z⌉₊:ℝ) ≤ (⌈Real.logb 2 T⌉₊:ℝ) := by exact_mod_cast hc
    linarith

theorem requestSmall_cost {T : ℕ} (hT : 1≤T) :
    (T:ℝ)*transferWidth (requestDepth T) ≤ (T:ℝ)^(1/2:ℝ) := by
  rw [← Real.sqrt_eq_rpow,transferWidth,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hp : 0≤Real.sqrt T := Real.sqrt_nonneg _
  have hh := mul_le_mul_of_nonneg_left (requestDepth_scales hT).1 hp
  simpa [Real.mul_self_sqrt (by positivity : (0:ℝ)≤T)] using hh

theorem sum_dyadic_label_widths (depth : ℕ) :
    (∑ i : DyadicCouponLabel depth, transferWidth i.1.val)=2*(depth+1:ℝ) := by
  classical
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hh (i : Fin (depth+1)) : (2:ℝ)^i.val*2*transferWidth i.val=2 := by
    unfold transferWidth
    field_simp
  simp_rw [hh]
  simp [nsmul_eq_mul,card_univ]
  ring

theorem sum_scaled_run_charges {T depth : ℕ} {s C : ℝ}
    (hs : 0≤s) (hT : 1≤T) (hD : ((depth+1:ℕ):ℝ)≤L T) (hC : 0≤C)
    (J : Fin (depth+1)→Fin 8→ℝ)
    (hJ : ∀ l d, J l d≤ C*(((((2:ℕ)^l.val)*(2*overflowDepth T+1):ℕ):ℝ)^s+1)) :
    (∑ l, ∑ d, (transferWidth l.val)^s * J l d) ≤ 16*C*(7:ℝ)^s*(L T)^(1+s) := by
  let H : ℝ := ((2*overflowDepth T+1:ℕ):ℝ)
  have hH : 1≤H := by dsimp [H]; exact_mod_cast (show 1≤2*overflowDepth T+1 by omega)
  have hpoint (l : Fin (depth+1)) (d : Fin 8) :
      (transferWidth l.val)^s*J l d≤2*C*(7:ℝ)^s*(L T)^s := by
    have hw := transferWidth_pos l.val
    have hn : 1≤((2:ℝ)^l.val) := one_le_pow₀ (by norm_num) (n:=l.val)
    have hc := coupon_width_cancels hs hw hn hH (by unfold transferWidth; field_simp)
    have h' := mul_le_mul_of_nonneg_left (hJ l d) (rpow_nonneg hw.le s)
    have hxy := mul_le_mul_of_nonneg_left hc hC
    have hLift : H^s≤(7:ℝ)^s*(L T)^s := by
      rw [← mul_rpow (by norm_num : (0:ℝ)≤7) (L_pos T).le]
      exact rpow_le_rpow (zero_le_one.trans hH) (censor_lift_overhead hT) hs
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h'
    change _ ≤ (transferWidth l.val)^s * (C*(((2:ℝ)^l.val*H)^s+1)) at h'
    have h'' := mul_le_mul_of_nonneg_left hLift (by positivity : 0≤2*C)
    nlinarith only [h',hxy,h'']
  calc
    _ ≤ ∑ _ : Fin (depth+1), ∑ _ : Fin 8, 2*C*(7:ℝ)^s*(L T)^s :=
      sum_le_sum (fun l _ => sum_le_sum (fun d _ => hpoint l d))
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      rw [rpow_add (L_pos T),rpow_one]
      have hh := mul_le_mul_of_nonneg_right hD (mul_nonneg (mul_nonneg (by positivity : 0≤16*C) (rpow_nonneg (by norm_num : (0:ℝ)≤7) s)) (rpow_nonneg (L_pos T).le s))
      nlinarith only [hh]
end OneExponent

namespace OneExponent
open Finset Real

abbrev DyadicForecastBook (depth : ℕ) :=
  ForecastBook (DyadicCouponLabel depth) (Fin (2^depth))

def dyadicForecastTrace {depth : ℕ} (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bit : ℕ→Bool) : ℕ→DyadicForecastBook depth
  | 0 => ⟨fun _=>0,[]⟩
  | t+1 =>
    let B := dyadicForecastTrace place e bit t
    let A := forecastAction gridForecastPrice (fun i=>transferWidth i.1.val)
      place (finestRequest depth) B (e t)
    B.step gridForecastPrice (finestRequest depth) (e t) A (bit t)

def dyadicForecastAct {depth : ℕ} (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bit : ℕ→Bool) (t : ℕ) : ForecastAction (DyadicCouponLabel depth) :=
  forecastAction gridForecastPrice (fun i=>transferWidth i.1.val) place (finestRequest depth)
    (dyadicForecastTrace place e bit t) (e t)

def forecastIsPlacement {I : Type} (a : ForecastAction I) (i : I) : Prop := a=.place i

def forecastIsRemoval {I : Type} (a : ForecastAction I) (i : I) : Prop := ∃ d, a=.remove i d

def forecastActualIncrement {depth : ℕ} (a : ForecastAction (DyadicCouponLabel depth))
    (i : DyadicCouponLabel depth) (d : Bool) (b : Bool) : ℝ := by
  classical
  exact if a.label=i then forecastSigned d (gridForecastPrice i) b else 0

theorem forecastActualIncrement_abs {depth : ℕ} (a : ForecastAction (DyadicCouponLabel depth))
    (i : DyadicCouponLabel depth) (d : Bool) (b : Bool) :
    |forecastActualIncrement a i d b|≤1 := by
  classical
  unfold forecastActualIncrement
  split
  · exact forecastSigned_abs_le_one _ _ _
  · norm_num

theorem dyadicForecastTrace_step_signed {depth : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bit : ℕ→Bool) (i : DyadicCouponLabel depth) (d : Bool) (t : ℕ) :
    forecastBalance d (dyadicForecastTrace place e bit (t+1)) i =
      forecastBalance d (dyadicForecastTrace place e bit t) i +
      forecastActualIncrement (dyadicForecastAct place e bit t) i d (bit t) := by
  classical
  simp only [dyadicForecastTrace,forecastBalance,ForecastBook.step,signedScalar,
    forecastActualIncrement,dyadicForecastAct]
  by_cases H : (forecastAction gridForecastPrice (fun i : DyadicCouponLabel depth=>transferWidth i.1.val)
    place (finestRequest depth) (dyadicForecastTrace place e bit t) (e t)).label=i
  all_goals cases d <;> simp [forecastSigned,H] <;> ring

theorem dyadicForecastTrace_removal_guard {depth : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bit : ℕ→Bool) (i : DyadicCouponLabel depth) (d : Bool) (t : ℕ)
    (h : dyadicForecastAct place e bit t=.remove i d) :
    1<forecastBalance d (dyadicForecastTrace place e bit t) i := by
  have hg := forecastAction_removal_safe gridForecastPrice (fun i : DyadicCouponLabel depth=>transferWidth i.1.val)
    place (finestRequest depth) (dyadicForecastTrace place e bit t) (e t) i d h
  cases d
  · have H := (show (dyadicForecastTrace place e bit t).balance i < -1 ∧ _ from hg).1
    change 1 < -(dyadicForecastTrace place e bit t).balance i
    linarith
  · exact (show 1 < (dyadicForecastTrace place e bit t).balance i ∧ _ from hg).1

theorem dyadicForecastTrace_bucket_balance {depth T : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bit : ℕ→Bool) (i : DyadicCouponLabel depth) :
    (dyadicForecastTrace place e bit T).balance i =
      labelBucket gridForecastPrice (fun t : Fin T=>(dyadicForecastAct place e bit t.val).label)
        (fun t=>bit t.val) i := by
  classical
  have hSum (n : ℕ) :
      (dyadicForecastTrace place e bit n).balance i =
      ∑ t∈range n, if (dyadicForecastAct place e bit t).label=i then
          bitValue (bit t)-(gridForecastPrice i).val else 0 := by
    induction n with
    | zero => simp [dyadicForecastTrace]
    | succ n ih =>
      have h := dyadicForecastTrace_step_signed place e bit i true n
      change (dyadicForecastTrace place e bit (n+1)).balance i =
        (dyadicForecastTrace place e bit n).balance i + _ at h
      rw [h,ih,sum_range_succ]
      simp only [forecastActualIncrement,forecastSigned,if_true]
  rw [hSum]
  unfold labelBucket
  rw [sum_filter]
  exact (Fin.sum_univ_eq_sum_range (fun t => if (dyadicForecastAct place e bit t).label=i then
          bitValue (bit t)-(gridForecastPrice i).val else 0) T).symm

/-- The opening is a genuine placement of this label. A different label
does not change the balance, and neither removal direction can cross from
a balance at most one into its positive terminal stretch. -/
theorem dyadicForecastTrace_terminal_opening {depth T : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bit : ℕ→Bool) (i : DyadicCouponLabel depth) (d : Bool)
    (hActive : 1<forecastBalance d (dyadicForecastTrace place e bit T) i) :
    ∃ k<T, dyadicForecastAct place e bit k=.place i ∧
      (∀ j, k<j → j≤T → 1<forecastBalance d (dyadicForecastTrace place e bit j) i) := by
  classical
  let B := fun t=>forecastBalance d (dyadicForecastTrace place e bit t) i
  let X := fun t=>forecastActualIncrement (dyadicForecastAct place e bit t) i d (bit t)
  have h0 : B 0≤1 := by cases d <;> simp [B,forecastBalance,signedScalar,dyadicForecastTrace]
  obtain ⟨k,hk,hLow,_,hAll⟩ := forecast_final_stretch B X h0 hActive
    (fun t _=>dyadicForecastTrace_step_signed place e bit i d t) (fun t _=>
      (le_abs_self _).trans (forecastActualIncrement_abs _ _ _ _))
  have hh := hAll (k+1) (by omega) (by omega)
  have hStep := dyadicForecastTrace_step_signed place e bit i d k
  change B (k+1)=B k+X k at hStep
  have hLab : (dyadicForecastAct place e bit k).label=i := by
    by_contra he
    have hX : X k=0 := if_neg he
    linarith
  refine ⟨k,hk,?_,hAll⟩
  cases hA : dyadicForecastAct place e bit k with
  | place j =>
    rw [hA] at hLab
    exact congrArg ForecastAction.place hLab
  | remove j side =>
    rw [hA] at hLab
    change j=i at hLab
    subst j
    have hR := dyadicForecastTrace_removal_guard place e bit i side k hA
    by_cases hd : side=d
    · rw [hd] at hR
      exact False.elim ((not_lt_of_ge hLow) hR)
    · have hOpp : B k= -forecastBalance side (dyadicForecastTrace place e bit k) i := by
        cases side <;> cases d <;> simp [B,forecastBalance,signedScalar] at hd ⊢
      have hX : X k≤1 := (le_abs_self _).trans (forecastActualIncrement_abs _ _ _ _)
      linarith
end OneExponent

namespace OneExponent
open Finset Real

theorem parallelCoupon_root_pay {T depth : ℕ} (w : ParallelDecoratedWord T depth)
    (t : Fin T) (d : Bool) (γ : ℝ) :
    parallelCouponPaid γ t w (rootSignedCoupon depth d) =
      1+γ*(if w.2.val (rootSignedCoupon depth d)=some t then 1 else 0) := by
  classical
  unfold parallelCouponPaid
  dsimp only
  rw [if_pos (root_survival_all w t d)]
  simp only [rootSignedCoupon,transferWidth,pow_zero,inv_one,div_one]
  split <;> ring

theorem couponBook_fixed_label_once {T depth : ℕ} (w : ParallelDecoratedWord T depth)
    (i : DyadicCouponLabel depth) :
    ∑ t : Fin T, (if w.2.val i=some t then (1:ℝ) else 0) ≤ 1 := by
  classical
  cases he : w.2.val i with
  | none => simp
  | some k =>
    simp_rw [Option.some.injEq]
    rw [sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp

theorem root_legal_at_every_prefix {T depth : ℕ} (t : Fin T) (hist : CouponPrefix T depth)
    (d : Bool) : decoratedPrefixLegal t hist (rootSignedCoupon depth d) := by
  rw [← root_history_label t hist d]
  rfl

/-- The actual finite Bayes request policy, under a decorated prior.
No positive probability assumption is made for counterfactual histories. -/
theorem parallel_best_response {T depth : ℕ} (μ : Law (ParallelDecoratedWord T depth))
    {γ : ℝ} (hγ : 0≤γ) :
    ∃ plan : CouponPolicy (@decoratedPrefixLegal T depth),
      let price := fun t h => historyConditionalValue μ (decoratedPrefix t)
        (fun y=>parallelCouponPaid γ t y (plan t h).val) h
      let clipped := fun t h => min 1 (price t h)
      (∀ t h, 0≤price t h) ∧
      (∀ t h a, decoratedPrefixLegal t h a →
        price t h ≤ historyConditionalValue μ (decoratedPrefix t)
          (fun y=>parallelCouponPaid γ t y a) h) ∧
      μ.ev (couponPolicyPay decoratedPrefix decoratedPrefixLegal (parallelCouponPaid γ) plan) ≤
        γ + μ.ev (fun y=>∑ t,clipped t (decoratedPrefix t y)) := by
  classical
  obtain ⟨plan,hmin⟩ := coupon_argmin_policy decoratedPrefix decoratedPrefixLegal
    decoratedPrefix_has_legal μ (parallelCouponPaid γ)
  refine ⟨plan,?_⟩
  dsimp only
  let r := fun t h => historyConditionalValue μ (decoratedPrefix t)
    (fun y=>parallelCouponPaid γ t y (plan t h).val) h
  have hR (t : Fin T) (h : CouponPrefix T depth) : 0≤r t h := by
    unfold r historyConditionalValue
    split
    · exact (ev_const _ 0).symm.le.trans (ev_mono _ (fun y=>parallelCoupon_paid_nonneg hγ t y _))
    · exact le_rfl
  refine ⟨hR,?_,?_⟩
  · intro t h l hl
    have hm := hmin t h l hl
    unfold couponCellPay at hm
    by_cases hp : 0<historyFiberMass μ (decoratedPrefix t) h
    · have hL := historyConditionalValue_mul μ (decoratedPrefix t)
        (fun y=>parallelCouponPaid γ t y (plan t h).val) h
      have hR' := historyConditionalValue_mul μ (decoratedPrefix t)
        (fun y=>parallelCouponPaid γ t y l) h
      rw [← hL,← hR'] at hm
      exact (mul_le_mul_left hp).mp hm
    · simp [r,historyConditionalValue,hp]
  · have hRaw (t : Fin T) :
        μ.ev (fun y=>parallelCouponPaid γ t y (plan t (decoratedPrefix t y)).val) =
          μ.ev (fun y=>r t (decoratedPrefix t y)) := by
      unfold Law.ev
      rw [← sum_fiberwise univ (decoratedPrefix t), ← sum_fiberwise univ (decoratedPrefix t)]
      apply sum_congr rfl
      intro h _
      have hObj (y : ParallelDecoratedWord T depth) (hy : y∈univ.filter (fun y=>decoratedPrefix t y=h)) :
        decoratedPrefix t y=h := (mem_filter.mp hy).2
      simp only [sum_congr rfl (fun y hy=>show μ.prob y*
          parallelCouponPaid γ t y (plan t (decoratedPrefix t y)).val =
          μ.prob y * parallelCouponPaid γ t y (plan t h).val from by rw [hObj y hy])]
      have hEq : (∑ y ∈ univ.filter (fun y=>decoratedPrefix t y=h),μ.prob y*r t (decoratedPrefix t y)) =
          historyFiberMass μ (decoratedPrefix t) h*r t h := by
        unfold historyFiberMass
        rw [sum_mul]
        apply sum_congr rfl
        intro y hy
        rw [hObj y hy]
      rw [hEq]
      exact (historyConditionalValue_mul μ (decoratedPrefix t) _ h).symm
    let C := fun t (y : ParallelDecoratedWord T depth) =>
      if y.2.val (rootSignedCoupon depth true)=some t then (1:ℝ) else 0
    have hClip (t : Fin T) : μ.ev (fun y=>r t (decoratedPrefix t y)-min 1 (r t (decoratedPrefix t y))) ≤
        γ*μ.ev (C t) := by
      apply coupon_clip_excess μ (decoratedPrefix t) (r t) (C t) hγ
        (fun y=>by unfold C; split <;> norm_num)
      intro h
      have hm := hmin t h (rootSignedCoupon depth true) (root_legal_at_every_prefix t h true)
      unfold couponCellPay at hm
      rw [← historyConditionalValue_mul μ (decoratedPrefix t) _ h] at hm
      change _ * r t h ≤ _ at hm
      simp_rw [parallelCoupon_root_pay, mul_add, mul_one, sum_add_distrib,
        ← mul_assoc, mul_comm _ γ, mul_assoc, ← mul_sum] at hm
      exact hm
    have evSum (G : Fin T→ParallelDecoratedWord T depth→ℝ) :
        μ.ev (fun y=>∑ t,G t y) = ∑ t,μ.ev (G t) := by
      unfold Law.ev
      simp_rw [mul_sum]
      exact sum_comm
    change μ.ev (fun y=>∑ t,parallelCouponPaid γ t y (plan t (decoratedPrefix t y)).val)≤ _
    rw [evSum,evSum]
    simp_rw [hRaw]
    have hSum := sum_le_sum (s:=univ) (fun t _=>hClip t)
    have hSub (t : Fin T) : μ.ev (fun y=>r t (decoratedPrefix t y)-min 1 (r t (decoratedPrefix t y))) =
        μ.ev (fun y=>r t (decoratedPrefix t y))- μ.ev (fun y=>min 1 (r t (decoratedPrefix t y))) := by
      unfold Law.ev
      simp only [mul_sub,sum_sub_distrib]
    simp_rw [hSub] at hSum
    rw [sum_sub_distrib,← mul_sum] at hSum
    rw [← evSum C] at hSum
    change (∑ t, μ.ev (fun y=>r t (decoratedPrefix t y))) ≤
      γ+(∑ t, μ.ev (fun y=>min 1 (r t (decoratedPrefix t y))))
    have hBudget := ev_mono μ (g:=fun _=>1) (fun y=>couponBook_fixed_label_once y (rootSignedCoupon depth true))
    rw [ev_const] at hBudget
    change μ.ev (fun y=>∑ t,C t y) ≤ 1 at hBudget
    have hΓ := mul_le_mul_of_nonneg_left hBudget hγ
    linarith

end OneExponent

namespace OneExponent
open Finset Real

def selectedLabelCount (depth : ℕ) : ℕ := 2*(depth+1)

def selectedPlacementLabels {depth : ℕ} (x : Fin (2^depth)) :
    Fin (depth+1)×Bool → DyadicCouponLabel depth :=
  fun z=>⟨z.1,dyadicCell z.1 x,z.2⟩

theorem selectedPlacementLabels_inj {depth : ℕ} (x : Fin (2^depth)) :
    Function.Injective (selectedPlacementLabels x) := by
  intro a b h
  have h₁ := congrArg (fun j : DyadicCouponLabel depth=>j.1) h
  have h₂ := congrArg (fun j : DyadicCouponLabel depth=>j.2.2) h
  exact Prod.ext h₁ h₂

instance decoratedPrefixLegalDecidable {T depth : ℕ} (t : Fin T) (h : CouponPrefix T depth)
    (l : DyadicCouponLabel depth) : Decidable (decoratedPrefixLegal t h l) :=
  inferInstanceAs (Decidable (l.2.1 = dyadicCell l.1 ((h t).getD ⟨0,by positivity⟩)))

theorem legal_support_card {T depth : ℕ} (t : Fin T) (h : CouponPrefix T depth) :
    (univ.filter (fun a=>decoratedPrefixLegal t h a)).card≤selectedLabelCount depth := by
  classical
  let x := (h t).getD (⟨0,by positivity⟩ : Fin (2^depth))
  have hsub :
      univ.filter (fun a=>decoratedPrefixLegal t h a) ⊆ (univ : Finset (Fin (depth+1)×Bool)).image (selectedPlacementLabels x) := by
    intro a ha
    have hh : a.2.1=dyadicCell a.1 x := (mem_filter.mp ha).2
    refine mem_image.mpr ⟨(a.1,a.2.2),mem_univ _,?_⟩
    cases a with
    | mk i v =>
      change v.1=dyadicCell i x at hh
      simp [selectedPlacementLabels,← hh]
  have hc := card_le_card hsub
  rw [card_image_of_injective _ (selectedPlacementLabels_inj x),card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hc
  simpa [selectedLabelCount,Nat.mul_comm] using hc

def proposalOfRequestLaw {T depth : ℕ}
    (t : Fin T) (h : CouponPrefix T depth) (μ : Law (DyadicCouponLabel depth))
    (hμ : ∀ i, 0<μ.prob i → decoratedPrefixLegal t h i) :
    Proposal (DyadicCouponLabel depth) (selectedLabelCount depth) where
  toLaw := μ
  sparse := (card_le_card (fun i hi=>mem_filter.mpr ⟨mem_univ _,hμ i (mem_filter.mp hi).2⟩)).trans
    (legal_support_card t h)

def fractionalSurvivalCharge {T depth : ℕ} (x : DyadicRequests T depth)
    (m : Fin T→DyadicCouponLabel depth→ℝ) : ℝ := by
  classical
  exact ∑ t,∑ l, m t l*(if requestSurvival x t l then transferWidth l.1.val else 0)

def fractionalCouponCharge {T depth : ℕ} (γ : ℝ) (x : DyadicRequests T depth)
    (m : Fin T→DyadicCouponLabel depth→ℝ) : ℝ :=
  fractionalSurvivalCharge x m + ∑ l, γ/(transferWidth l.1.val)*couponMaxMass x m l

/-- A worst allowable coupon decoration realizes the exact fractional charge
of an already fixed raw request word, even with simultaneous maximizing times. -/
theorem fractional_charge_attained {T depth : ℕ} (γ : ℝ)
    (x : DyadicRequests T depth) (m : Fin T→DyadicCouponLabel depth→ℝ) :
    ∃ w : ParallelDecoratedWord T depth, w.1=x ∧
      ∑ t, ∑ l, m t l*parallelCouponPaid γ t w l = fractionalCouponCharge γ x m := by
  classical
  obtain ⟨c,hc,hMax⟩ := couponBook_realizes_all_maxima x m
  let w : ParallelDecoratedWord T depth := ⟨x,⟨c,hc⟩⟩
  refine ⟨w,rfl,?_⟩
  unfold fractionalCouponCharge fractionalSurvivalCharge parallelCouponPaid
  dsimp only [w]
  simp only [mul_add,sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  cases h : c l with
  | none =>
    have hn := hMax l
    rw [h] at hn
    change 0=couponMaxMass x m l at hn
    simp [h,← hn]
  | some t =>
    have ht := hMax l
    rw [h] at ht
    change m t l=couponMaxMass x m l at ht
    rw [← ht]
    rw [sum_eq_single t]
    · simp [h,mul_comm]
    · intro j hj hne; simp [h,Ne.symm hne]
    · simp

end OneExponent

namespace OneExponent
open Finset

def finReindex {n m : ℕ} (h : n=m) : Fin n ≃ Fin m :=
  ⟨Fin.cast h,Fin.cast h.symm,fun _=>Fin.ext rfl,fun _=>Fin.ext rfl⟩

def transportOrder {A B : Type} [Fintype A] [Fintype B] (p : A≃B) (d : Fin (Fintype.card A)≃A) :
    Fin (Fintype.card B) ≃ B :=
  (finReindex (Fintype.card_congr p).symm).trans (d.trans p)

theorem transportOrder_apply {A B : Type} [Fintype A] [Fintype B]
    (p : A≃B) (d : Fin (Fintype.card A)≃A) (i : Fin (Fintype.card A)) :
    transportOrder p d (Fin.cast (Fintype.card_congr p) i)=p (d i) := by
  rfl

theorem rankedCDF_reindex {A B : Type} [Fintype A] [Fintype B]
    (μ : Law B) (p : A≃B) (d : Fin (Fintype.card A)≃A) :
    rankedCDF (reindexLaw μ p) d=rankedCDF μ (transportOrder p d) := by
  funext k
  unfold rankedCDF
  apply sum_congr rfl
  intro i _
  have hc := Fintype.card_congr p
  by_cases h : i < Fintype.card A
  · have hB : i < Fintype.card B := hc ▸ h
    rw [dif_pos h,dif_pos hB]
    change μ.prob (p (d ⟨i,h⟩))=μ.prob (transportOrder p d (Fin.cast hc ⟨i,h⟩))
    rw [transportOrder_apply]
  · have hB : ¬i < Fintype.card B := hc ▸ h
    rw [dif_neg h,dif_neg hB]

theorem rankLaw_ev_reindex {A B : Type} [Fintype A] [Fintype B]
    (μ : Law B) (p : A≃B) (d u : Fin (Fintype.card A)≃A) (g : B→B→ℝ) :
    (rankLaw (reindexLaw μ p) d u).ev (fun z=>g (p (d z.1)) (p (u z.2))) =
      (rankLaw μ (transportOrder p d) (transportOrder p u)).ev
        (fun z=>g (transportOrder p d z.1) (transportOrder p u z.2)) := by
  unfold Law.ev
  let cast := finReindex (Fintype.card_congr p)
  apply Fintype.sum_equiv (Equiv.prodCongr cast cast)
  intro z
  have h := rankedCDF_reindex μ p d
  have h' := rankedCDF_reindex μ p u
  change rankOverlap (rankedCDF (reindexLaw μ p) d z.1) (rankedCDF (reindexLaw μ p) d (z.1.val+1))
    (rankedCDF (reindexLaw μ p) u z.2) (rankedCDF (reindexLaw μ p) u (z.2.val+1)) *
    g (p (d z.1)) (p (u z.2)) =
    rankOverlap (rankedCDF μ (transportOrder p d) z.1.val) (rankedCDF μ (transportOrder p d) (z.1.val+1))
      (rankedCDF μ (transportOrder p u) z.2.val) (rankedCDF μ (transportOrder p u) (z.2.val+1)) *
      g (transportOrder p d (Fin.cast (Fintype.card_congr p) z.1))
        (transportOrder p u (Fin.cast (Fintype.card_congr p) z.2))
  rw [h,h',transportOrder_apply,transportOrder_apply]

theorem transportOrder_antitone {A B : Type} [Fintype A] [Fintype B]
    (p : A≃B) (d : Fin (Fintype.card A)≃A) (g : B→ℝ)
    (h : Antitone (fun i=>g (p (d i)))) : Antitone (g ∘ transportOrder p d) := by
  intro i j hij
  let i' := Fin.cast (Fintype.card_congr p).symm i
  let j' := Fin.cast (Fintype.card_congr p).symm j
  have hi : Fin.cast (Fintype.card_congr p) i'=i := by apply Fin.ext; rfl
  have hj : Fin.cast (Fintype.card_congr p) j'=j := by apply Fin.ext; rfl
  change g (transportOrder p d j)≤g (transportOrder p d i)
  rw [← hi,← hj,transportOrder_apply,transportOrder_apply]
  exact h (show i'≤j' from hij)

end OneExponent

namespace OneExponent
open Finset Real

/-- Turns the normalized posterior calculation into the exact
unnormalized exponential-recursion premise, including empty histories. -/
theorem conditional_exponential_to_fibers {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (X : Y→ℝ)
    (h : ∀ (j : H) (hp : 0<historyFiberMass μ obs j),
        (historyFiberLaw μ obs j hp).ev (fun y=>exp (X y))≤1) :
    ∀ j, ∑ y∈univ.filter (fun y=>obs y=j), μ.prob y*exp (X y) ≤
      historyFiberMass μ obs j := by
  intro j
  by_cases hp : 0<historyFiberMass μ obs j
  · rw [← historyFiberMultiply μ obs j hp]
    exact mul_le_of_le_one_right hp.le (h j hp)
  · have hz : historyFiberMass μ obs j=0 :=
      le_antisymm (not_lt.mp hp) (sum_nonneg (fun y _=>μ.nonneg y))
    rw [hz]
    have hS : ∑ y∈univ.filter (fun y=>obs y=j), μ.prob y*exp (X y)=0 := by
      apply sum_eq_zero
      intro y hy
      have hh := single_le_sum (f:=μ.prob) (fun y _=>μ.nonneg y) hy
      change μ.prob y≤historyFiberMass μ obs j at hh
      rw [hz] at hh
      rw [le_antisymm hh (μ.nonneg y),zero_mul]
    exact hS.le

def realizePredictable {Y H : Type} (obs : ℕ→Y→H) (A : ℕ→Y→ℝ) (t : ℕ) (h : H) : ℝ := by
  classical
  exact if hE : ∃ y, obs t y=h then A t (Classical.choose hE) else 0

theorem realizePredictable_eq {Y H : Type} (obs : ℕ→Y→H) (A : ℕ→Y→ℝ)
    (hA : ∀ t x y, obs t x=obs t y → A t x=A t y) (t : ℕ) (y : Y) :
    realizePredictable obs A t (obs t y)=A t y := by
  classical
  unfold realizePredictable
  let hE : ∃ v, obs t v=obs t y := ⟨y,rfl⟩
  rw [dif_pos hE]
  exact hA t _ y (Classical.choose_spec hE)

theorem finite_interval_tail_from_conditionals {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    (μ : Law Y) (obs : ℕ→Y→H) (X : ℕ→Y→ℝ) (lo hi : ℕ) (q : ℝ)
    (hPred : ∀ t x y, obs t x=obs t y → (∀ j<t, X j x=X j y))
    (hOpt : ∀ t (k : H) (hp : 0<historyFiberMass μ (obs t) k),
      (historyFiberLaw μ (obs t) k hp).ev (fun y=>exp (X t y))≤1) :
    μ.ev (fun y=>if q≤∑ j∈Ico lo hi,X j y then (1:ℝ) else 0)≤exp (-q) := by
  classical
  let G := fun t y=>if lo≤t then X t y else 0
  let B := fun t y=>∑ j∈range t,G j y
  have hB (t : ℕ) (y z : Y) (hyz : obs t y=obs t z) : B t y=B t z := by
    unfold B
    apply sum_congr rfl
    intro j hj
    by_cases he : lo≤j
    · simpa [G,he] using hPred t y z hyz j (mem_range.mp hj)
    · simp [G,he]
  have hh := finite_history_exponential_iteration μ obs (realizePredictable obs B) G
    (fun y=>by rw [realizePredictable_eq obs B hB]; simp [B])
    (fun t y=>by rw [realizePredictable_eq obs B hB,realizePredictable_eq obs B hB]; exact sum_range_succ _ _)
    (fun t =>
      conditional_exponential_to_fibers μ (obs t) (G t) (fun j hp=>by
        by_cases ht : lo≤t
        · simpa [G,ht] using hOpt t j hp
        · simp [G,ht,ev_const])) hi
  have hS (y : Y) : B hi y=∑ j∈Ico lo hi,X j y := by
    unfold B G
    rw [← sum_filter]
    congr 1
    ext j
    simp [and_comm]
  simp_rw [realizePredictable_eq obs B hB,hS] at hh
  exact exponential_markov_finite μ _ q hh
end OneExponent

namespace OneExponent
open Finset

theorem historyFiberLaw_eq_of_same_fiber {Y H I : Type}
    [Fintype Y] [DecidableEq H] [DecidableEq I] (μ : Law Y)
    (obs₁ : Y→H) (obs₂ : Y→I) (h : H) (i : I)
    (h₁ : 0 < historyFiberMass μ obs₁ h) (h₂ : 0 < historyFiberMass μ obs₂ i)
    (he : ∀ y, obs₁ y=h ↔ obs₂ y=i) :
    historyFiberLaw μ obs₁ h h₁=historyFiberLaw μ obs₂ i h₂ := by
  classical
  have hFilt : univ.filter (fun y=>obs₁ y=h)=univ.filter (fun y=>obs₂ y=i) := by
    ext y; simp [he]
  have hm : historyFiberMass μ obs₁ h=historyFiberMass μ obs₂ i := by
    unfold historyFiberMass
    rw [hFilt]
  have hExt (a b : Law Y) (hh : a.prob=b.prob) : a=b := by
    cases a; cases b; cases hh; rfl
  apply hExt
  funext y
  simp only [historyFiberLaw,he,hm]

theorem runFingerprint_fiber_eq_prefix {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (rank : ℕ→H→A) (i : A) (start T : ℕ) (x y : Y) :
    let φ := runFingerprint obs keep rank i start T
    φ x=φ y ↔ observedVector obs T ((φ x).1.val) x=observedVector obs T ((φ x).1.val) y := by
  intro φ
  have h := runExit_fingerprint_fiber obs keep rank i start T x y
  change stoppedFingerprint obs T (runExit obs keep rank i start T) x =
    stoppedFingerprint obs T (runExit obs keep rank i start T) y ↔
      observedVector obs T ((φ x).1.val) x=observedVector obs T ((φ x).1.val) y at h
  constructor
  · intro he
    apply h.mp
    have htime : (φ x).1.val=(φ y).1.val := congrArg (fun z : RunFingerprint T H=>z.1.val) he
    have hvalue : (φ x).2=(φ y).2 := congrArg (fun z : RunFingerprint T H=>z.2) he
    exact Prod.ext htime hvalue
  · intro he
    have h' := h.mpr he
    have htime : (φ x).1.val=(φ y).1.val :=
      congrArg (fun z : ℕ×(Fin (T+1)→Option H)=>z.1) h'
    have hvalue : (φ x).2=(φ y).2 :=
      congrArg (fun z : ℕ×(Fin (T+1)→Option H)=>z.2) h'
    exact Prod.ext (Fin.ext htime) hvalue

theorem historyFiberLaw_congr_base {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ ν : Law Y) (h : μ=ν) (obs : Y→H) (e : H)
    (hp : 0<historyFiberMass μ obs e) (hq : 0<historyFiberMass ν obs e) :
    historyFiberLaw μ obs e hp=historyFiberLaw ν obs e hq := by
  subst ν
  rfl

/-- Restricting a conditional entry law to a genuine exit yields the
original prior conditioned on the observed exit prefix, with the same
normalization (not a posterior conditioned on a future endpoint). -/
theorem run_recondition_is_raw_prefix {Y H A : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→A)
    (i : A) (t T : ℕ) (ht : t < T) (h : Fin (T+1)→Option H)
    (hp : 0 < historyFiberMass μ (observedVector obs T t) h) :
    let φ := runFingerprint obs keep rank i (t+1) T
    let ν := historyFiberLaw μ (observedVector obs T t) h hp
    ∀ e : RunFingerprint T H, ∀ hE : 0 < historyFiberMass ν φ e,
      ∃ hQ : 0 < historyFiberMass μ (observedVector obs T e.1.val) e.2,
        historyFiberLaw ν φ e hE = historyFiberLaw μ (observedVector obs T e.1.val) e.2 hQ := by
  classical
  intro φ ν e hE
  let co := fun e : RunFingerprint T H => (restrictRunFingerprint t e).2
  have ht' (y : Y) : t ≤ runExit obs keep rank i (t+1) T y := by
    have hs := nextSelected_spec obs (fun j h=>keep j h ∧ rank j h≠i) (t+1) T y
    by_cases hb : runExit obs keep rank i (t+1) T y < T
    · have hh := (hs.2.1 hb).1
      exact (Nat.le_succ _).trans hh
    · exact ht.le.trans (le_of_not_gt hb)
  have hco : co ∘ φ=observedVector obs T t := by
    funext y
    exact congrArg Prod.snd (runFingerprint_restrict_plain obs keep rank i (t+1) T t y (ht' y))
  obtain ⟨y,hy,hey⟩ := historyFiber_positive_witness ν φ e hE
  have hyOrig := historyFiber_positive_imp μ (observedVector obs T t) h hp y hy
  have hCH : co e = h := by
    rw [← hey]
    exact (congrFun hco y).trans hyOrig.2
  have hPE : 0 < historyFiberMass μ φ e :=
    hey ▸ fiber_positive_of_atom μ φ y hyOrig.1
  have hObs : observedVector obs T e.1.val y=e.2 := by
    rw [← hey]
    rfl
  have hQ : 0 < historyFiberMass μ (observedVector obs T e.1.val) e.2 :=
    hObs ▸ fiber_positive_of_atom μ (observedVector obs T e.1.val) y hyOrig.1
  refine ⟨hQ,?_⟩
  have hSame (z : Y) : φ z=e ↔ observedVector obs T e.1.val z=e.2 := by
    have hx := runFingerprint_fiber_eq_prefix obs keep rank i (t+1) T y z
    change φ y=φ z ↔ observedVector obs T ((φ y).1.val) y = observedVector obs T ((φ y).1.val) z at hx
    rw [hey,hObs] at hx
    exact ⟨fun h=> (hx.mp h.symm).symm,fun h=>(hx.mpr h.symm).symm⟩
  have he : historyFiberLaw μ φ e hPE=historyFiberLaw μ (observedVector obs T e.1.val) e.2 hQ :=
    historyFiberLaw_eq_of_same_fiber μ φ _ e e.2 hPE hQ hSame
  rw [← he]
  have hp' : 0 < historyFiberMass μ (co ∘ φ) (co e) := by simpa [hco,hCH] using hp
  have hν : historyFiberLaw μ (co ∘ φ) (co e) hp'=ν := by
    apply historyFiberLaw_eq_of_same_fiber
    intro z
    rw [hco,hCH]
  have hE' : 0 < historyFiberMass (historyFiberLaw μ (co ∘ φ) (co e) hp') φ e := by rw [hν]; exact hE
  have hN := history_nested_conditioning μ φ co e hPE hp' hE'
  exact (historyFiberLaw_congr_base _ _ hν φ e hE' hE).symm.trans hN

end OneExponent
namespace OneExponent
open Finset

theorem historyFiberMass_eq_of_fibers {Y H I : Type} [Fintype Y] [DecidableEq H] [DecidableEq I]
    (μ : Law Y) (obs₁ : Y→H) (obs₂ : Y→I) (h : H) (i : I)
    (he : ∀ y, obs₁ y=h ↔ obs₂ y=i) :
    historyFiberMass μ obs₁ h=historyFiberMass μ obs₂ i := by
  have hFilt : univ.filter (fun y=>obs₁ y=h)=univ.filter (fun y=>obs₂ y=i) := by
    ext y; simp [he]
  unfold historyFiberMass
  rw [hFilt]

theorem historyConditional_eq_of_same_fiber {Y H I : Type}
    [Fintype Y] [DecidableEq H] [DecidableEq I] (μ : Law Y)
    (obs₁ : Y→H) (obs₂ : Y→I) (h : H) (i : I) (f : Y→ℝ)
    (he : ∀ y, obs₁ y=h ↔ obs₂ y=i) :
    historyConditionalValue μ obs₁ f h=historyConditionalValue μ obs₂ f i := by
  have hm := historyFiberMass_eq_of_fibers μ obs₁ obs₂ h i he
  by_cases hpos : 0 < historyFiberMass μ obs₁ h
  · have hpos' : 0 < historyFiberMass μ obs₂ i := hm ▸ hpos
    rw [historyConditionalValue,dif_pos hpos,historyConditionalValue,dif_pos hpos',
      historyFiberLaw_eq_of_same_fiber μ obs₁ obs₂ h i hpos hpos' he]
  · have hpos' : ¬0 < historyFiberMass μ obs₂ i := hm ▸ hpos
    simp [historyConditionalValue,hpos,hpos']

def beforeRunExit {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→A)
    (i : A) (start T j : ℕ) (y : Y) : Prop :=
  start ≤ j ∧ j < runExit obs keep rank i (start+1) T y ∧ keep j (obs j y)

noncomputable instance beforeRunExit_decidable {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (rank : ℕ→H→A) (i : A) (start T j : ℕ) (y : Y) :
    Decidable (beforeRunExit obs keep rank i start T j y) := Classical.propDecidable _

theorem runActive_within_same_current_fiber {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (rank : ℕ→H→A) (i : A) (start T j : ℕ) (x y : Y)
    (hObs : obs j x=obs j y → prefixAgrees obs x y j)
    (hA : beforeRunExit obs keep rank i start T j x) :
    (restrictRunFingerprint j (runFingerprint obs keep rank i (start+1) T x) =
      restrictRunFingerprint j (runFingerprint obs keep rank i (start+1) T y)) ↔
      obs j x=obs j y := by
  rw [run_active_prefix_fiber obs keep rank i (start+1) T j x y hA.2.1]
  exact ⟨fun h=>h j le_rfl,hObs⟩

theorem runActive_preserved_in_fiber {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (rank : ℕ→H→A) (i : A) (start T j : ℕ) (x y : Y)
    (hObs : obs j x=obs j y → prefixAgrees obs x y j)
    (hA : beforeRunExit obs keep rank i start T j x) (hy : obs j x=obs j y) :
    beforeRunExit obs keep rank i start T j y := by
  exact ⟨hA.1,runExit_later_than_prefix obs keep rank i (start+1) T j x y hA.2.1 (hObs hy),
    hy ▸ hA.2.2⟩

/-- Current-price and coupon inequalities hold on actual chronological
fibers; outside the active run all the mass is correctly masked out. -/
theorem runConditional_snapshot_bridge {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {n : ℕ} (μ : Law Y) (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→Fin n)
    (i : Fin n) (start T : ℕ) (price : ℕ→H→ℝ)
    (hPrice : ∀ j h, 0  ≤  price j h)
    (hHist : ∀ j x y, obs j x=obs j y → prefixAgrees obs x y j)
    (Ev : Bool→Y→Prop) [∀ b, DecidablePred (Ev b)] (coupon : ℕ→Y→ℝ)
    {k h : ℝ} (hk : 0  ≤  k) (hh : 0  ≤  h)
    (hCoupon : ∀ j x, 0  ≤  coupon j x)
    (hRawPay : ∀ j x, 0<μ.prob x → beforeRunExit obs keep rank i start T j x →
      historyFiberMass μ (obs j) (obs j x)*price j (obs j x)  ≤
        k*∑ y∈univ.filter (fun y=>obs j y=obs j x), μ.prob y*coupon j y)
    (hRawSurv : ∀ j x d, 0<μ.prob x → beforeRunExit obs keep rank i start T j x →
      0 < historyFiberMass μ (obs j) (obs j x) →
      price j (obs j x)  ≤  h*historyConditionalValue μ (obs j)
        (fun y=>if Ev d y then 1 else 0) (obs j x)) :
    let φ := runFingerprint obs keep rank i (start+1) T
    let shot := fun j y=>restrictRunFingerprint j (φ y)
    ∃ R : ℕ→RunFingerprint T H→ℝ,
      (∀ j e, 0 ≤ R j e) ∧
      (∀ j y, 0 < μ.prob y → R j (shot j y) =
        if beforeRunExit obs keep rank i start T j y then price j (obs j y) else 0) ∧
      (∀ j e, ∑ y∈univ.filter (fun y=>shot j y=e), μ.prob y*R j e  ≤
         k*∑ y∈univ.filter (fun y=>shot j y=e), μ.prob y*
           (if beforeRunExit obs keep rank i start T j y then coupon j y else 0)) ∧
      ∀ j y d, R j (shot j y) ≤  h*historyConditionalValue μ (shot j)
        (fun z=>if Ev d z then 1 else 0) (shot j y) := by
  classical
  intro φ shot
  let Act := beforeRunExit obs keep rank i start T
  let Good := fun j e => ∃ y, shot j y=e ∧ Act j y ∧ 0 < μ.prob y
  let rep := fun j e (h : Good j e)=>Classical.choose h
  let R := fun j e => if h : Good j e then price j (obs j (rep j e h)) else 0
  have hs (j : ℕ) (e : RunFingerprint T H) (h : Good j e) :
      shot j (rep j e h)=e ∧ Act j (rep j e h) ∧ 0 < μ.prob (rep j e h) :=
    Classical.choose_spec h
  have hF (j : ℕ) (e : RunFingerprint T H) (h : Good j e) (y : Y) :
      shot j y=e ↔ obs j y=obs j (rep j e h) := by
    have hv := runActive_within_same_current_fiber obs keep rank i start T j (rep j e h) y
      (hHist j _ _) (hs j e h).2.1
    change shot j (rep j e h)=shot j y ↔ obs j (rep j e h)=obs j y at hv
    rw [(hs j e h).1] at hv
    exact ⟨fun he=>(hv.mp he.symm).symm,fun he=>(hv.mpr he.symm).symm⟩
  have hAct (j : ℕ) (e : RunFingerprint T H) (h : Good j e) (y : Y) (hy : shot j y=e) : Act j y :=
    runActive_preserved_in_fiber obs keep rank i start T j (rep j e h) y (hHist j _ _) (hs j e h).2.1
      ((hF j e h y).mp hy).symm
  refine ⟨R,?_,?_,?_,?_⟩
  · intro j e
    unfold R
    split
    · exact hPrice _ _
    · exact le_rfl
  · intro j y hy
    change R j (shot j y) = if Act j y then price j (obs j y) else 0
    by_cases hG : Good j (shot j y)
    · rw [if_pos (hAct j _ hG y rfl)]
      simp only [R,dif_pos hG,(hF j _ hG y).mp rfl]
    · simp only [R,dif_neg hG,if_neg (fun h=>hG ⟨y,rfl,h,hy⟩)]
  · intro j e
    by_cases hG : Good j e
    · let y := rep j e hG
      have hEq : univ.filter (fun y=>shot j y=e)=univ.filter (fun z=>obs j z=obs j y) := by
        ext z; simp [y,hF j e hG z]
      have hC : (∑ z∈univ.filter (fun y=>shot j y=e), μ.prob z*
          (if Act j z then coupon j z else 0)) =
          ∑ z∈univ.filter (fun z=>obs j z=obs j y), μ.prob z*coupon j z := by
        rw [← hEq]
        apply sum_congr rfl
        intro z hz
        rw [if_pos (hAct j e hG z (mem_filter.mp hz).2)]
      change (∑ z∈univ.filter (fun z=>shot j z=e), μ.prob z*R j e) ≤
        k*∑ z∈univ.filter (fun z=>shot j z=e), μ.prob z*(if Act j z then coupon j z else 0)
      rw [hC,hEq,← sum_mul]
      simp only [R,dif_pos hG]
      exact hRawPay j y (hs j e hG).2.2 (hs j e hG).2.1
    · simp only [R,dif_neg hG]
      simp only [mul_zero,sum_const_zero]
      exact mul_nonneg hk (sum_nonneg (fun z _=>mul_nonneg (μ.nonneg z)
        (by split; exact hCoupon _ _; exact le_rfl)))
  · intro j y d
    by_cases hG : Good j (shot j y)
    · let x := rep j (shot j y) hG
      have hEq := historyConditional_eq_of_same_fiber μ (shot j) (obs j)
        (shot j y) (obs j x) (fun y=>if Ev d y then 1 else 0) (hF j _ hG)
      simp only [R,dif_pos hG,hEq]
      exact hRawSurv j x d (hs j _ hG).2.2 (hs j _ hG).2.1 (fiber_positive_of_atom μ (obs j) x (hs j _ hG).2.2)
    · simp only [R,dif_neg hG]
      exact mul_nonneg hh (historyConditionalValue_nonnegative μ (shot j) _
        (fun y=>by split <;> norm_num) _)

end OneExponent
namespace OneExponent
open Finset

def dyadicObservation {T depth : ℕ} (t : ℕ) (y : ParallelDecoratedWord T depth) :
    CouponPrefix T depth := fun j=>if j.val≤t then some (y.1 j) else none

theorem dyadicObservation_fin {T depth : ℕ} (t : Fin T) (y : ParallelDecoratedWord T depth) :
    dyadicObservation t.val y=decoratedPrefix t y := rfl

def restrictDyadicObservation {T depth : ℕ} (t : ℕ) (h : CouponPrefix T depth) :
    CouponPrefix T depth := fun j=>if j.val≤t then h j else none

theorem dyadicObservation_restrict {T depth : ℕ} {a b : ℕ} (hab : a≤b)
    (y : ParallelDecoratedWord T depth) :
    restrictDyadicObservation a (dyadicObservation b y)=dyadicObservation a y := by
  funext j
  by_cases hj : j.val≤a
  · simp [restrictDyadicObservation,dyadicObservation,hj,hj.trans hab]
  · simp [restrictDyadicObservation,dyadicObservation,hj]

theorem dyadicObservation_is_history {T depth : ℕ} (j : ℕ)
    (x y : ParallelDecoratedWord T depth) (h : dyadicObservation j x=dyadicObservation j y) :
    prefixAgrees dyadicObservation x y j := by
  intro t ht
  simpa only [dyadicObservation_restrict ht] using congrArg (restrictDyadicObservation t) h

theorem dyadicObservation_current {T depth : ℕ} (t : Fin T) (y : ParallelDecoratedWord T depth) :
    ((dyadicObservation t.val y) t).getD ⟨0,by positivity⟩=y.1 t := by
  simp [dyadicObservation]

theorem dyadicObservation_vector_fiber {T depth : ℕ} (t : ℕ) (ht : t≤T)
    (x y : ParallelDecoratedWord T depth) :
    observedVector dyadicObservation T t x=observedVector dyadicObservation T t y ↔
      dyadicObservation t x=dyadicObservation t y := by
  rw [observedVector_eq_iff dyadicObservation T t ht x y]
  exact ⟨fun h=>h t le_rfl,dyadicObservation_is_history t x y⟩

theorem dyadicObservation_recondition {T depth : ℕ} (μ : Law (ParallelDecoratedWord T depth))
    (i j : ℕ) (hij : i≤j) (h : CouponPrefix T depth)
    (hi : 0<historyFiberMass μ (dyadicObservation i) h)
    (x : ParallelDecoratedWord T depth)
    (hx : 0<(historyFiberLaw μ (dyadicObservation i) h hi).prob x) :
    let μ' := historyFiberLaw μ (dyadicObservation i) h hi
    ∃ hp : 0<historyFiberMass μ (dyadicObservation j) (dyadicObservation j x),
      ∃ hp' : 0<historyFiberMass μ' (dyadicObservation j) (dyadicObservation j x),
        historyFiberLaw μ' (dyadicObservation j) (dyadicObservation j x) hp' =
          historyFiberLaw μ (dyadicObservation j) (dyadicObservation j x) hp := by
  intro μ'
  have he := historyFiber_positive_imp μ (dyadicObservation i) h hi x hx
  have hj := fiber_positive_of_atom μ (dyadicObservation j) x he.1
  have hj' := fiber_positive_of_atom μ' (dyadicObservation j) x hx
  refine ⟨hj,hj',?_⟩
  let co : CouponPrefix T depth→CouponPrefix T depth := restrictDyadicObservation i
  have hco : co ∘ dyadicObservation j=dyadicObservation i :=
    funext (dyadicObservation_restrict hij)
  have hC : co (dyadicObservation j x)=h :=
    (dyadicObservation_restrict hij x).trans he.2
  have hA : 0<historyFiberMass μ (co ∘ dyadicObservation j) (co (dyadicObservation j x)) := by
    rwa [hco,hC]
  have hμ : historyFiberLaw μ (co ∘ dyadicObservation j) (co (dyadicObservation j x)) hA=μ' := by
    change _=historyFiberLaw μ (dyadicObservation i) h hi
    apply historyFiberLaw_eq_of_same_fiber
    intro z
    rw [hco,hC]
  have hE : 0<historyFiberMass (historyFiberLaw μ (co ∘ dyadicObservation j) (co (dyadicObservation j x)) hA)
      (dyadicObservation j) (dyadicObservation j x) := by rw [hμ]; exact hj'
  exact (historyFiberLaw_congr_base _ _ hμ (dyadicObservation j) (dyadicObservation j x) hE hj').symm.trans
    (history_nested_conditioning μ (dyadicObservation j) co (dyadicObservation j x) hj hA hE)

end OneExponent
namespace OneExponent
open Finset

structure CouponBayesTable {T depth : ℕ} (μ : Law (ParallelDecoratedWord T depth)) (γ : ℝ) where
  plan : CouponPolicy (@decoratedPrefixLegal T depth)
  clipped : Fin T→CouponPrefix T depth→ℝ
  selected : Fin T→CouponPrefix T depth→Option (Fin depth×Bool)
  clipped_nonneg : ∀ t h, 0≤clipped t h
  bayes_bound :
    μ.ev (couponPolicyPay decoratedPrefix decoratedPrefixLegal (parallelCouponPaid γ) plan) ≤
      γ+μ.ev (fun y=>∑ t,clipped t (decoratedPrefix t y))
  none_small : ∀ t h, 0<historyFiberMass μ (decoratedPrefix t) h → selected t h=none →
    clipped t h < 4*transferWidth depth
  selected_good : ∀ t h j d, selected t h=some (j,d) →
    ∀ hp : 0<historyFiberMass μ (decoratedPrefix t) h,
      let ν := historyFiberLaw μ (decoratedPrefix t) h hp
      (∀ b, clipped t h/(2*transferWidth j.val) ≤ couponEventProbability ν
        (fun y=>requestSurvival y.1 t (terminalHistoryLabel t h ⟨j.val,by omega⟩ b))) ∧
      clipped t h*transferWidth j.val/(4*γ) ≤ couponEventProbability ν
        (fun y=>y.2.val (terminalHistoryLabel t h ⟨j.val+1,by omega⟩ d)=some t)

theorem coupon_bayes_table_exists {T depth : ℕ} (μ : Law (ParallelDecoratedWord T depth))
    {γ : ℝ} (hγ : 0<γ) : Nonempty (CouponBayesTable μ γ) := by
  classical
  obtain ⟨plan,has⟩ := parallel_best_response μ hγ.le
  dsimp only at has
  let price := fun t h => historyConditionalValue μ (decoratedPrefix t)
        (fun y=>parallelCouponPaid γ t y (plan t h).val) h
  let R := fun t h=>min 1 (price t h)
  have hChoice (t : Fin T) (h : CouponPrefix T depth) :
      ∃ a : Option (Fin depth×Bool),
        (0<historyFiberMass μ (decoratedPrefix t) h → a=none → R t h<4*transferWidth depth) ∧
        ∀ j d, a=some (j,d) → ∀ hp : 0<historyFiberMass μ (decoratedPrefix t) h,
          let ν := historyFiberLaw μ (decoratedPrefix t) h hp
          (∀ b, R t h/(2*transferWidth j.val) ≤ couponEventProbability ν
            (fun y=>requestSurvival y.1 t (terminalHistoryLabel t h ⟨j.val,by omega⟩ b))) ∧
          R t h*transferWidth j.val/(4*γ) ≤ couponEventProbability ν
            (fun y=>y.2.val (terminalHistoryLabel t h ⟨j.val+1,by omega⟩ d)=some t) := by
    by_cases hp : 0<historyFiberMass μ (decoratedPrefix t) h
    · by_cases hlarge : 4*transferWidth depth ≤ R t h
      · have H := actual_conditional_finest_coupon μ t h hp hγ (min_le_left _ _) hlarge
          (fun l hl => by
            have he := has.2.1 t h l hl
            change price t h ≤ _ at he
            simpa only [historyConditionalValue,dif_pos hp] using (min_le_right (1:ℝ) (price t h)).trans he)
        obtain ⟨j,hj,hpS,d,hpC⟩ := H
        refine ⟨some (⟨j.val,hj⟩,d),fun _ h=>False.elim (by contradiction),?_⟩
        intro j' d' h hp'
        have hEq := Option.some.inj h
        injection hEq with hjEq hdEq
        subst j'
        subst d'
        exact ⟨hpS,hpC⟩
      · exact ⟨none,fun _ _=>lt_of_not_ge hlarge,fun _ _ h=>False.elim (by contradiction)⟩
    · exact ⟨none,fun h _=>False.elim (hp h),fun _ _ h=>False.elim (by contradiction)⟩
  choose sel hSel using hChoice
  exact ⟨⟨plan,R,sel,(fun t h=>le_min zero_le_one (has.1 t h)),has.2.2,
    (fun t h=>(hSel t h).1),(fun t h=>(hSel t h).2)⟩⟩

end OneExponent
namespace OneExponent
open Finset Real

def runSliceCharge {Y H : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (benefit : ℕ→Y→ℝ) (a b : ℕ) (y : Y) : ℝ := by
  classical
  exact ∑ j∈Ico a b, if keep j (obs j y) then benefit j y else 0

def runExitSide {Y H : Type} {n : ℕ} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (rank : ℕ→H→Fin n) (i : Fin n) (T exit : ℕ) (y : Y) (d : Bool) : Prop :=
  ∀ j, exit  ≤  j → j < T → keep j (obs j y) →
    if d then i  ≤  rank j (obs j y) else rank j (obs j y)  ≤  i

theorem runSliceCharge_split {Y H : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (benefit : ℕ→Y→ℝ) (a b c : ℕ) (hab : a  ≤  b) (hbc : b  ≤  c) (y : Y) :
    runSliceCharge obs keep benefit a c y =
      runSliceCharge obs keep benefit a b y + runSliceCharge obs keep benefit b c y := by
  classical
  unfold runSliceCharge
  exact (sum_Ico_consecutive _ hab hbc).symm

/-- The exact nodeCharge obligation for each supported run entry. It identifies
the exit posteriors with the true surviving suffix directions, including a
terminal empty continuation. -/
def runLocallyPaid {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {n : ℕ} (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→Fin n)
    (T : ℕ) (a scale : ℝ) (benefit : ℕ→Y→ℝ)
    (t : ℕ) (i : Fin n) (μ : Law Y) : Prop := by
  classical
  let φ := runFingerprint obs keep rank i (t+1) T
  let ρ := historyPushLaw μ φ
  let F := fun b => historyConditionalOr μ φ
    (fun y=>if runExitSide obs keep rank i T ((φ y).1.val) y b then 1 else 0) 1
  exact ∀ d u : Fin (Fintype.card (RunFingerprint T H)) ≃ RunFingerprint T H,
    Antitone (F false ∘ d) → Antitone (F true ∘ u) →
    μ.ev (fun y=>runSliceCharge obs keep benefit t ((φ y).1.val) y)/scale   ≤
      (rankLaw ρ d u).ev (fun z=>((F false (d z.1)*F true (u z.2))/4)^a)

theorem runExitSide_eq_path {Y H : Type} {n : ℕ} (obs : ℕ→Y→H) (keep : ℕ→H→Prop)
    (rank : ℕ→H→Fin n) (i : Fin n) (T j fuel : ℕ) (y : Y) (d : Bool)
    (hFuel : T  ≤  fuel+j) (hStart : j < T → keep j (obs j y)) :
    runExitSide obs keep rank i T j y d ↔
      ∀ e∈selectedRunPath obs keep rank T y fuel j, if d then i  ≤  e else e  ≤  i := by
  rw [selectedRunPath_forall_iff obs keep rank T y _ fuel j hFuel hStart]
  rfl

end OneExponent

namespace OneExponent
open Finset Real

/-- Quantitative chronological gluing. It does not assume an independence of
entry/exit or let later rank tags inspect unobserved requests. The nodeCharge
obligation can be verified separately for the actual reconditioned laws. -/
theorem actual_paid_run_tree {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {n : ℕ} (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→Fin n)
    (T : ℕ) (a scale : ℝ) (_hscale : 0 < scale) (benefit : ℕ→Y→ℝ)
    (Inv : ℕ→Fin n→Law Y→Prop)
    (hLocal : ∀ t < T, ∀ i μ, Inv t i μ → runLocallyPaid obs keep rank T a scale benefit t i μ)
    (hNext : ∀ t < T, ∀ i μ, Inv t i μ →
      let φ := runFingerprint obs keep rank i (t+1) T
      ∀ (e : RunFingerprint T H) (hp : 0 < historyFiberMass μ φ e),
      ∀ j : Fin n, (∀ y, φ y=e → rank e.1.val (obs e.1.val y)=j) →
        e.1.val < T → Inv e.1.val j (historyFiberLaw μ φ e hp))
    (fuel : ℕ) :
    ∀ (t : ℕ) (i : Fin n) (μ : Law Y) (P : Fin n→Prop),
      T  ≤  fuel+t → P i → (t < T → Inv t i μ) →
      (∀ y, 0 < μ.prob y → t < T → keep t (obs t y) ∧ rank t (obs t y)=i) →
      ∃ tree : RankedRunTree n, tree.valid a P fuel ∧
        (∀ f : List (Fin n)→ℝ,
          tree.ev f = μ.ev (fun y=>f (selectedRunPath obs keep rank T y fuel t))) ∧
        tree.charge = μ.ev (fun y=>runSliceCharge obs keep benefit t T y)/scale := by
  classical
  induction fuel with
  | zero =>
    intro t i μ P hFuel hi hInv hStart
    have ht : T  ≤  t := by omega
    refine ⟨.stop,trivial,fun f=>(ev_const μ (f [])).symm,?_⟩
    have h0 : Ico t T=∅ := Ico_eq_empty_of_le ht
    simp [RankedRunTree.charge,runSliceCharge,h0,ev_const]
  | succ fuel ih =>
    intro t i μ P hFuel hi hInv hStart
    by_cases ht : t < T
    · let F := RunFingerprint T H
      let φ : Y→F := runFingerprint obs keep rank i (t+1) T
      let E := (Fintype.equivFin F).symm
      let ρ := reindexLaw (historyPushLaw μ φ) E
      let nodeCharge := μ.ev (fun y=>runSliceCharge obs keep benefit t ((φ y).1.val) y)/scale
      let pDir := fun b : Bool => historyConditionalOr μ φ
        (fun y=>if runExitSide obs keep rank i T ((φ y).1.val) y b then 1 else 0) 1
      have chooseChild (e : F) :
          ∃ q : RankedRunTree n, q.valid a (· ≠ i) fuel ∧
            (∀ b, q.surv (fun j=>if b then i  ≤  j else j  ≤  i)=pDir b e) ∧
            (∀ (hp : 0 < historyFiberMass μ φ e) (f : List (Fin n)→ℝ),
              q.ev f = (historyFiberLaw μ φ e hp).ev
                (fun y=>f (selectedRunPath obs keep rank T y fuel e.1.val))) ∧
            ∀ hp : 0 < historyFiberMass μ φ e,
              q.charge=(historyFiberLaw μ φ e hp).ev
                (fun y=>runSliceCharge obs keep benefit e.1.val T y)/scale := by
        by_cases hpos : 0 < historyFiberMass μ φ e
        · by_cases heT : e.1.val < T
          · let j := ((e.2 e.1).map (rank e.1.val)).getD i
            have hJ (y : Y) (he : φ y=e) : rank e.1.val (obs e.1.val y)=j := by
              have hf := runFingerprint_contains_observation obs keep rank i (t+1) T y e he
              simp [j,hf]
            have hChild (y : Y) (hy : 0 < μ.prob y) (he : φ y=e) :
                t < e.1.val ∧ keep e.1.val (obs e.1.val y) ∧ j≠i := by
              have hs := hStart y hy ht
              have hr := runExit_strict_progress obs keep rank T y t ht
              have he' := runFingerprint_eq_time obs keep rank i (t+1) T y e he
              change t < runExit obs keep rank (rank t (obs t y)) (t+1) T y ∧ _ at hr
              rw [hs.2,he'] at hr
              have c := hr.2.2.1 heT
              exact ⟨hr.1,c.1,hJ y he ▸ c.2⟩
            obtain ⟨y,hy,he⟩ := historyFiber_positive_witness μ φ e hpos
            have hc := hChild y hy he
            obtain ⟨q,hq,hTruth,hCharge⟩ := ih e.1.val j (historyFiberLaw μ φ e hpos) (· ≠ i)
              (by omega) hc.2.2 (fun _=>hNext t ht i μ (hInv ht) e hpos j hJ heT) (fun y hpy _ => by
                obtain ⟨hy,he⟩ := historyFiber_positive_imp μ φ e hpos y hpy
                exact ⟨(hChild y hy he).2.1,hJ y he⟩)
            refine ⟨q,hq,?_,fun _=>hTruth,fun _=>hCharge⟩
            intro b
            unfold RankedRunTree.surv
            rw [hTruth]
            change _=historyConditionalOr μ φ _ 1 e
            rw [historyConditionalOr,dif_pos hpos]
            apply finite_ev_congr_support
            intro y hy
            obtain ⟨hy',hyE⟩ := historyFiber_positive_imp μ φ e hpos y hy
            rw [hyE,runExitSide_eq_path obs keep rank i T e.1.val fuel y b (by omega)
              (fun _=>(hChild y hy' hyE).2.1)]
            by_cases hSide : (∀ z : Fin n, z ∈ selectedRunPath obs keep rank T y fuel e.1.val →
                (if b then i ≤ z else z ≤ i))
            · exact (if_pos hSide).trans (if_pos hSide).symm
            · exact (if_neg hSide).trans (if_neg hSide).symm
          · refine ⟨.stop,trivial,?_,?_,?_⟩
            · intro b
              change (if ∀ j∈([] : List (Fin n)), (if b then i  ≤  j else j  ≤  i) then (1:ℝ) else 0)=_
              simp only [List.not_mem_nil,false_implies,implies_true,if_true]
              change 1=historyConditionalOr μ φ _ 1 e
              rw [historyConditionalOr,dif_pos hpos,← ev_const (historyFiberLaw μ φ e hpos) 1]
              apply finite_ev_congr_support
              intro y hy
              obtain ⟨_,he⟩ := historyFiber_positive_imp μ φ e hpos y hy
              have hYes : runExitSide obs keep rank i T ((φ y).1.val) y b := by
                rw [he]
                intro j hj hT
                omega
              simp [hYes]
              exact (ev_const _ _).symm
            · intro hPa f
              simp_rw [selectedRunPath_outside obs keep rank T _ fuel e.1.val (le_of_not_gt heT)]
              exact (ev_const _ _).symm
            · intro hp
              have h0 : Ico e.1.val T=∅ := Ico_eq_empty_of_le (le_of_not_gt heT)
              simp [RankedRunTree.charge,runSliceCharge,h0,ev_const]
        · refine ⟨.stop,trivial,?_,fun hp=>False.elim (hpos hp),fun hp=>False.elim (hpos hp)⟩
          intro b
          change (if ∀ j∈([] : List (Fin n)), (if b then i  ≤  j else j  ≤  i) then (1:ℝ) else 0)=
            historyConditionalOr μ φ _ 1 e
          simp [historyConditionalOr,hpos]
      choose q hq using chooseChild
      let tree := RankedRunTree.run i (Fintype.card F) ρ (q ∘ E) nodeCharge
      refine ⟨tree, ?_,?_,?_⟩
      · refine ⟨hi,⟨fuel,Nat.lt_succ_self _,fun e=>(hq (E e)).1⟩,?_⟩
        intro de ue hd hu
        have hD : Antitone (pDir false ∘ transportOrder E de) := by
          apply transportOrder_antitone
          have hEq (e : F) : (q e).surv (· ≤ i)=pDir false e := (hq e).2.1 false
          change Antitone (fun j=>(q (E (de j))).surv (· ≤ i)) at hd
          simpa only [hEq] using hd
        have hU : Antitone (pDir true ∘ transportOrder E ue) := by
          apply transportOrder_antitone
          have hEq (e : F) : (q e).surv (i ≤ ·)=pDir true e := (hq e).2.1 true
          change Antitone (fun j=>(q (E (ue j))).surv (i ≤ ·)) at hu
          simpa only [hEq] using hu
        have h := hLocal t ht i μ (hInv ht) (transportOrder E de) (transportOrder E ue) hD hU
        change nodeCharge   ≤   _ at h
        have hS₀ (e : F) : (q e).surv (· ≤ i)=pDir false e := (hq e).2.1 false
        have hS₁ (e : F) : (q e).surv (i ≤ ·)=pDir true e := (hq e).2.1 true
        change nodeCharge ≤ (rankLaw (reindexLaw (historyPushLaw μ φ) E) de ue).ev
            (fun z=>(((q (E (ue z.2))).surv (i ≤ ·)*(q (E (de z.1))).surv (· ≤ i))/4)^a)
        simp_rw [hS₀,hS₁]
        rw [rankLaw_ev_reindex (historyPushLaw μ φ) E de ue
          (fun x y=>((pDir true y*pDir false x)/4)^a)]
        simpa only [mul_comm (pDir true _) (pDir false _)] using h
      · intro f
        let G := fun z => f (i::z)
        change (reindexLaw (historyPushLaw μ φ) E).ev ((fun e => (q e).ev G) ∘ E) = _
        rw [reindexLaw_ev (historyPushLaw μ φ) E (fun e => (q e).ev G)]
        rw [historyDisintegration μ φ (fun y => f (selectedRunPath obs keep rank T y (fuel+1) t))]
        unfold Law.ev
        apply sum_congr rfl
        intro e _
        by_cases hp : 0 < historyFiberMass μ φ e
        · rw [dif_pos hp]
          change historyFiberMass μ φ e*(q e).ev G=_
          apply congrArg (fun x : ℝ => historyFiberMass μ φ e*x)
          rw [(hq e).2.2.1 hp G]
          apply finite_ev_congr_support
          intro y hy
          obtain ⟨hm,hφ⟩ := historyFiber_positive_imp μ φ e hp y hy
          have he := runFingerprint_eq_time obs keep rank i (t+1) T y e hφ
          have hi' := (hStart y hm ht).2
          simp only [selectedRunPath,if_pos ht,G,hi',he]
        · have hz : historyFiberMass μ φ e = 0 :=
            le_antisymm (not_lt.mp hp) ((historyPushLaw μ φ).nonneg e)
          rw [dif_neg hp]
          change historyFiberMass μ φ e*(q e).ev G=0
          rw [hz,zero_mul]
      · change nodeCharge + (reindexLaw (historyPushLaw μ φ) E).ev ((fun e => (q e).charge) ∘ E) = _
        rw [reindexLaw_ev (historyPushLaw μ φ) E (fun e => (q e).charge)]
        have hSum : ∀ y, runSliceCharge obs keep benefit t T y =
            runSliceCharge obs keep benefit t ((φ y).1.val) y +
            runSliceCharge obs keep benefit ((φ y).1.val) T y := by
          intro y
          have h := nextSelected_spec obs (fun j h=>keep j h ∧ rank j h≠i) (t+1) T y
          have he : (φ y).1.val  ≤  T := Nat.lt_succ_iff.mp (φ y).1.isLt
          have he' : t  ≤  (φ y).1.val := by
            by_cases hb : (φ y).1.val < T
            · exact (Nat.le_succ _).trans (h.2.1 hb).1
            · omega
          exact runSliceCharge_split obs keep benefit t _ T he' he y
        simp_rw [hSum]
        have hAdd (f g : Y→ℝ) : μ.ev (fun y=>f y+g y)=μ.ev f+μ.ev g := by
          unfold Law.ev
          simp only [mul_add,sum_add_distrib]
        rw [hAdd,add_div]
        congr 1
        rw [historyDisintegration μ φ (fun y => runSliceCharge obs keep benefit (φ y).1.val T y)]
        unfold Law.ev
        rw [sum_div]
        apply sum_congr rfl
        intro e _
        by_cases hp : 0 < historyFiberMass μ φ e
        · rw [dif_pos hp]
          change historyFiberMass μ φ e*(q e).charge=_
          rw [(hq e).2.2.2 hp,← mul_div_assoc]
          congr 2
          apply finite_ev_congr_support
          intro y hy
          rw [(historyFiber_positive_imp μ φ e hp y hy).2]
        · have hz : historyFiberMass μ φ e=0 :=
            le_antisymm (not_lt.mp hp) ((historyPushLaw μ φ).nonneg e)
          rw [dif_neg hp]
          change historyFiberMass μ φ e*(q e).charge=0/scale
          rw [hz,zero_mul,zero_div]
    · refine ⟨.stop,trivial,?_,?_⟩
      · intro f
        simp_rw [selectedRunPath_outside obs keep rank T _ (fuel+1) t (le_of_not_gt ht)]
        exact (ev_const _ _).symm
      · have h0 : Ico t T=∅ := Ico_eq_empty_of_le (le_of_not_gt ht)
        simp [RankedRunTree.charge,runSliceCharge,h0,ev_const]

end OneExponent
namespace OneExponent
open Finset

def selectedWeakSide {T depth : ℕ} (w : ParallelDecoratedWord T depth)
    (l : Fin (depth+1)) (i : Fin (2^l.val)) (J : Finset (Fin T)) (b : Bool) : Prop :=
  ∀ j∈J, if b then i  ≤  dyadicCell l (w.1 j) else dyadicCell l (w.1 j) ≤ i

/-- Actual coupon cap and directional support for a fixed chronological
selected run, with the later selected hits at the same residue class. -/
theorem colored_run_coupon_budget {T depth : ℕ}
    (w : ParallelDecoratedWord T depth) (l : Fin (depth+1)) (hL : l.val < depth)
    (i : Fin (2^l.val)) (S J : Finset (Fin T)) (d : Fin T→Bool)
    (hParent : ∀ t∈S, dyadicCell l (w.1 t)=i)
    (hJ : ∀ t∈S, ∀ j∈J, t < j ∧ (i.val:ℤ)%8=((dyadicCell l (w.1 j)).val:ℤ)%8) :
    let paid := S.filter (fun t=> w.2.val (signedCellLabel w.1 ⟨l.val+1,by omega⟩ t (d t))=some t)
    paid.card  ≤  4 ∧
      (paid.Nonempty → selectedWeakSide w l i J false ∨ selectedWeakSide w l i J true) := by
  classical
  intro paid
  have hS (t : Fin T) (ht : t∈paid) : t∈S := (mem_filter.mp ht).1
  have hC (t : Fin T) (ht : t∈paid) :
      w.2.val (signedCellLabel w.1 ⟨l.val+1,by omega⟩ t (d t))=some t := (mem_filter.mp ht).2
  refine ⟨parallel_run_four_coupon_limit w paid l hL i.val d
    (fun t ht=>congrArg Fin.val (hParent t (hS t ht))) hC,?_⟩
  rintro ⟨t,ht⟩
  have h := parallel_actual_coupon_has_survival w l hL t (d t) J
    (fun j hj=> by simpa only [hParent t (hS t ht)] using hJ t (hS t ht) j hj) (hC t ht)
  rcases h with hh|hh
  · right
    intro j hj
    simpa only [if_true, hParent t (hS t ht)] using hh j hj
  · left
    intro j hj
    simpa only [Bool.false_eq_true,if_false,hParent t (hS t ht)] using hh j hj

end OneExponent
namespace OneExponent
open Finset Real

def CouponBayesTable.clockPrice {T depth : ℕ} {μ : Law (ParallelDecoratedWord T depth)} {γ : ℝ}
    (Q : CouponBayesTable μ γ) (j : ℕ) (h : CouponPrefix T depth) : ℝ :=
  if hj : j < T then Q.clipped ⟨j,hj⟩ h else 0

def CouponBayesTable.clockPick {T depth : ℕ} {μ : Law (ParallelDecoratedWord T depth)} {γ : ℝ}
    (Q : CouponBayesTable μ γ) (j : ℕ) (h : CouponPrefix T depth) : Option (Fin depth×Bool) :=
  if hj : j < T then Q.selected ⟨j,hj⟩ h else none

def CouponBayesTable.chosenSign {T depth : ℕ} {μ : Law (ParallelDecoratedWord T depth)} {γ : ℝ}
    (Q : CouponBayesTable μ γ) (j : ℕ) (h : CouponPrefix T depth) : Bool :=
  ((Q.clockPick j h).map Prod.snd).getD false

def pickedRank {T depth : ℕ} (l : Fin depth) (j : ℕ) (h : CouponPrefix T depth) :
    Fin (2^l.val) :=
  if hj : j < T then dyadicCell ⟨l.val,by omega⟩ ((h ⟨j,hj⟩).getD ⟨0,by positivity⟩) else ⟨0,by positivity⟩

theorem pickedRank_actual {T depth : ℕ} (l : Fin depth) (j : Fin T) (y : ParallelDecoratedWord T depth) :
    pickedRank l j.val (dyadicObservation j.val y)=dyadicCell ⟨l.val,by omega⟩ (y.1 j) := by
  unfold pickedRank
  rw [dif_pos j.isLt,dyadicObservation_current j y]

def pickedKeep {T depth : ℕ} {μ : Law (ParallelDecoratedWord T depth)} {γ : ℝ}
    (Q : CouponBayesTable μ γ) (l : Fin depth) (color : Fin 8) (j : ℕ)
    (h : CouponPrefix T depth) : Prop :=
  j < T ∧ ∃ d, Q.clockPick j h=some (l,d) ∧ (pickedRank l j h).val%8=color.val

noncomputable instance pickedKeep_decidable {T depth : ℕ} {μ : Law (ParallelDecoratedWord T depth)}
    {γ : ℝ} (Q : CouponBayesTable μ γ) (l : Fin depth) (color : Fin 8) (j : ℕ)
    (h : CouponPrefix T depth) : Decidable (pickedKeep Q l color j h) := Classical.propDecidable _

theorem pickedKeep_same_color {T depth : ℕ} {μ : Law (ParallelDecoratedWord T depth)} {γ : ℝ}
    (Q : CouponBayesTable μ γ) (l : Fin depth) (color : Fin 8) (j k : Fin T)
    (y : ParallelDecoratedWord T depth)
    (hj : pickedKeep Q l color j.val (dyadicObservation j.val y))
    (hk : pickedKeep Q l color k.val (dyadicObservation k.val y)) :
    ((dyadicCell ⟨l.val,by omega⟩ (y.1 j)).val:ℤ)%8 =
      ((dyadicCell ⟨l.val,by omega⟩ (y.1 k)).val:ℤ)%8 := by
  obtain ⟨_,d,hd,hColor⟩ := hj
  obtain ⟨_,s,hs,hColor'⟩ := hk
  rw [pickedRank_actual l j y] at hColor
  rw [pickedRank_actual l k y] at hColor'
  exact_mod_cast hColor.trans hColor'.symm

def pickedCoupon {T depth : ℕ} {μ : Law (ParallelDecoratedWord T depth)} {γ : ℝ}
    (Q : CouponBayesTable μ γ) (l : Fin depth) (j : ℕ) (y : ParallelDecoratedWord T depth) : ℝ :=
  if hj : j < T then
    if y.2.val (signedCellLabel y.1 ⟨l.val+1,by omega⟩ ⟨j,hj⟩
      (Q.chosenSign j (dyadicObservation j y)))=some ⟨j,hj⟩ then 1 else 0
  else 0

theorem runExitSide_of_later_selected {Y H : Type} {n : ℕ}
    (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→Fin n) (i : Fin n)
    (start T j : ℕ) (y : Y) (b : Bool)
    (hJ : beforeRunExit obs keep rank i start T j y)
    (h : ∀ k, j < k → k < T → keep k (obs k y) →
       if b then i ≤ rank k (obs k y) else rank k (obs k y) ≤ i) :
    runExitSide obs keep rank i T (runExit obs keep rank i (start+1) T y) y b := by
  intro k hk hT hSel
  exact h k (hJ.2.1.trans_le hk) hT hSel

theorem active_rank_eq_entry {Y H A : Type} (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→A)
    (i : A) (start T j : ℕ) (y : Y) (h : beforeRunExit obs keep rank i start T j y)
    (hStart : rank start (obs start y)=i) :
    rank j (obs j y)=i := by
  by_cases hj : start=j
  · simpa [hj] using hStart
  · have hlt : start < j := lt_of_le_of_ne h.1 hj
    have hs := nextSelected_spec obs (fun k z=>keep k z ∧ rank k z≠i) (start+1) T y
    exact Classical.not_not.mp (fun hn=>hs.2.2 j hlt h.2.1 ⟨h.2.2,hn⟩)

theorem priced_coupon_mass_identity {T depth : ℕ}
    {μ : Law (ParallelDecoratedWord T depth)} {γ : ℝ} (Q : CouponBayesTable μ γ)
    (ν : Law (ParallelDecoratedWord T depth)) (l : Fin depth) (d : Bool) (j : Fin T)
    (x : ParallelDecoratedWord T depth) (hSel : Q.selected j (decoratedPrefix j x)=some (l,d))
    (hOn : ∀ y, 0 < ν.prob y → decoratedPrefix j y=decoratedPrefix j x) :
    couponEventProbability ν (fun y=>y.2.val (terminalHistoryLabel j (decoratedPrefix j x)
      ⟨l.val+1,by omega⟩ d)=some j) =
      ν.ev (pickedCoupon Q l j.val) := by
  classical
  unfold couponEventProbability
  apply finite_ev_congr_support
  intro y hy
  have he := hOn y hy
  unfold pickedCoupon
  rw [dif_pos j.isLt]
  have hd : Q.chosenSign j.val (dyadicObservation j.val y)=d := by
    simp [CouponBayesTable.chosenSign,CouponBayesTable.clockPick,j.isLt,dyadicObservation_fin,he,hSel]
  rw [hd,← he]
  simp [terminalHistoryLabel,decoratedPrefix,signedCellLabel]

theorem priced_parent_event_to_run_side {T depth : ℕ}
    {μ : Law (ParallelDecoratedWord T depth)} {γ : ℝ} (Q : CouponBayesTable μ γ)
    (l : Fin depth) (color : Fin 8) (i : Fin (2^l.val)) (start : ℕ) (j : Fin T)
    (y : ParallelDecoratedWord T depth) (b : Bool)
    (hA : beforeRunExit dyadicObservation (pickedKeep Q l color) (pickedRank l) i start T j.val y)
    (hRank : pickedRank l j.val (dyadicObservation j.val y)=i)
    (h : requestSurvival y.1 j (terminalHistoryLabel j (decoratedPrefix j y) ⟨l.val,by omega⟩ b)) :
    runExitSide dyadicObservation (pickedKeep Q l color) (pickedRank l) i T
      (runExit dyadicObservation (pickedKeep Q l color) (pickedRank l) i (start+1) T y) y b := by
  apply runExitSide_of_later_selected dyadicObservation (pickedKeep Q l color) (pickedRank l) i start T j.val y b hA
  intro k hjk hk hKeep
  let k' : Fin T := ⟨k,hk⟩
  have hColor := pickedKeep_same_color Q l color j k' y hA.2.2 hKeep
  have H : terminalHistoryLabel j (decoratedPrefix j y) ⟨l.val,by omega⟩ b =
      signedCellLabel y.1 ⟨l.val,by omega⟩ j b := by simp [terminalHistoryLabel,signedCellLabel,decoratedPrefix]
  rw [H] at h
  have hh := parent_survival_implies_color_order y.1 ⟨l.val,by omega⟩ j k' hjk b hColor h
  rw [pickedRank_actual l j y] at hRank
  change (if b then i ≤ pickedRank l k'.val (dyadicObservation k'.val y) else _ ≤ i)
  rw [pickedRank_actual l k' y,← hRank]
  exact hh

end OneExponent
namespace OneExponent
open Finset Real

theorem couponBayes_color_local_paid {s : ℝ} (hs : 0 < s) :
    ∃ K>0, ∀ {T depth : ℕ} (μ : Law (ParallelDecoratedWord T depth)) {γ : ℝ} (_hγ : 0 < γ)
      (Q : CouponBayesTable μ γ) (l : Fin depth) (color : Fin 8) (start : ℕ) (i : Fin (2^l.val))
      (h : CouponPrefix T depth) (hp : 0 < historyFiberMass μ (dyadicObservation start) h),
      let ν := historyFiberLaw μ (dyadicObservation start) h hp
      (∀ y, 0 < ν.prob y → pickedRank l start (dyadicObservation start y)=i) →
      runLocallyPaid dyadicObservation (pickedKeep Q l color) (pickedRank l) T (1+s/2)
        (K*γ*(transferWidth l.val)^s) (fun j y=>(Q.clockPrice j (dyadicObservation j y))^(2+s)) start i ν := by
  classical
  obtain ⟨K,hK,hLocal⟩ := coupon_run_to_rank_gain hs
  refine ⟨K,hK,?_⟩
  intro T depth μ γ hγ Q l color start i h hp ν hEntry
  let obs := @dyadicObservation T depth
  let keep := pickedKeep Q l color
  let rank := @pickedRank T depth l
  let w := transferWidth l.val
  have hw : 0 < w := transferWidth_pos _
  let φ := runFingerprint obs keep rank i (start+1) T
  let E := fun b y=>runExitSide obs keep rank i T (φ y).1.val y b
  let C := fun j (y : ParallelDecoratedWord T depth)=>if 0 < ν.prob y then pickedCoupon Q l j y else 0
  let Act := beforeRunExit obs keep rank i start T
  have hC (j : ℕ) (y : ParallelDecoratedWord T depth) : 0 ≤ C j y := by
    unfold C pickedCoupon
    split <;> try norm_num
    split <;> try norm_num
    split <;> norm_num
  have hn (j : ℕ) (h : CouponPrefix T depth) : 0 ≤ Q.clockPrice j h := by
    unfold CouponBayesTable.clockPrice
    split; exact Q.clipped_nonneg _ _; exact le_rfl
  have hPick (j : Fin T) (x : ParallelDecoratedWord T depth) (hA : Act j.val x) :
      Q.selected j (decoratedPrefix j x)=some (l,Q.chosenSign j.val (obs j.val x)) := by
    obtain ⟨_,d,hd,_⟩ := hA.2.2
    have he : Q.selected j (decoratedPrefix j x)=some (l,d) := by
      simpa [CouponBayesTable.clockPick,j.isLt,obs,dyadicObservation_fin] using hd
    simpa [CouponBayesTable.chosenSign,hd,obs] using he
  have hRawPay (j : ℕ) (x : ParallelDecoratedWord T depth) (hx : 0 < ν.prob x) (hA : Act j x) :
      historyFiberMass ν (obs j) (obs j x)*Q.clockPrice j (obs j x)  ≤
        (4*γ/w)*∑ y∈univ.filter (fun y=>obs j y=obs j x),ν.prob y*C j y := by
    have hj : j < T := hA.2.2.1
    let t : Fin T := ⟨j,hj⟩
    let d := Q.chosenSign j (obs j x)
    obtain ⟨g₁,g₂,heq⟩ := dyadicObservation_recondition μ start j hA.1 h hp x hx
    have hSel := hPick t x hA
    have hc := (Q.selected_good t (decoratedPrefix t x) l d hSel g₁).2
    have hOn (y : ParallelDecoratedWord T depth)
        (hy : 0 < (historyFiberLaw μ (decoratedPrefix t) (decoratedPrefix t x) g₁).prob y) :
        decoratedPrefix t y=decoratedPrefix t x :=
      (historyFiber_positive_imp μ (decoratedPrefix t) (decoratedPrefix t x) g₁ y hy).2
    rw [priced_coupon_mass_identity Q _ l d t x hSel hOn] at hc
    change Q.clipped t (decoratedPrefix t x)*w/(4*γ)  ≤
      (historyFiberLaw μ (obs j) (obs j x) g₁).ev (pickedCoupon Q l j) at hc
    rw [← heq] at hc
    have hExp : (historyFiberLaw ν (obs j) (obs j x) g₂).ev (pickedCoupon Q l j) =
        (historyFiberLaw ν (obs j) (obs j x) g₂).ev (C j) := by
      apply finite_ev_congr_support
      intro y hy
      exact (if_pos (historyFiber_positive_imp ν (obs j) (obs j x) g₂ y hy).1).symm
    rw [hExp] at hc
    let mass := historyFiberMass ν (obs j) (obs j x)
    have hMass := historyFiberMultiply ν (obs j) (obs j x) g₂ (C j)
    change mass*(historyFiberLaw ν (obs j) (obs j x) g₂).ev (C j)=_ at hMass
    rw [← hMass]
    rw [CouponBayesTable.clockPrice,dif_pos hj]
    have hn₁ := (div_le_iff₀ (by positivity : 0 < 4*γ)).mp hc
    have hn₂ : Q.clipped t (decoratedPrefix t x) ≤ (4*γ/w)*
        (historyFiberLaw ν (obs j) (obs j x) g₂).ev (C j) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hw]
      simpa [mul_comm] using hn₁
    change mass*Q.clipped t (decoratedPrefix t x) ≤ (4*γ/w)*(mass*_)
    calc
      _ ≤ mass*((4*γ/w)*((historyFiberLaw ν (obs j) (obs j x) g₂).ev (C j))) :=
        mul_le_mul_of_nonneg_left hn₂ g₂.le
      _ = _ := by ring
  have hRawSurv (j : ℕ) (x : ParallelDecoratedWord T depth) (b : Bool) (hx : 0 < ν.prob x)
      (hA : Act j x) (hPx : 0 < historyFiberMass ν (obs j) (obs j x)) :
      Q.clockPrice j (obs j x) ≤ 2*w*historyConditionalValue ν (obs j)
        (fun y=>if E b y then 1 else 0) (obs j x) := by
    have hj : j < T := hA.2.2.1
    let t : Fin T := ⟨j,hj⟩
    let d := Q.chosenSign j (obs j x)
    obtain ⟨g₁,g₂,heq⟩ := dyadicObservation_recondition μ start j hA.1 h hp x hx
    have hSel := hPick t x hA
    have hc := (Q.selected_good t (decoratedPrefix t x) l d hSel g₁).1 b
    unfold couponEventProbability at hc
    change Q.clipped t (decoratedPrefix t x)/(2*w)  ≤
      (historyFiberLaw μ (obs j) (obs j x) g₁).ev
        (fun y=>if requestSurvival y.1 t (terminalHistoryLabel t (decoratedPrefix t x) ⟨l.val,by omega⟩ b)
                then 1 else 0) at hc
    rw [← heq] at hc
    have hEv : Q.clipped t (decoratedPrefix t x)/(2*w)  ≤
        (historyFiberLaw ν (obs j) (obs j x) g₂).ev (fun y=>if E b y then 1 else 0) := by
      apply hc.trans
      have hMonoSupport (f g : ParallelDecoratedWord T depth→ℝ)
          (h : ∀ y, 0 < (historyFiberLaw ν (obs j) (obs j x) g₂).prob y → f y ≤ g y) :
          (historyFiberLaw ν (obs j) (obs j x) g₂).ev f  ≤
            (historyFiberLaw ν (obs j) (obs j x) g₂).ev g := by
        apply sum_le_sum
        intro y _
        rcases ((historyFiberLaw ν (obs j) (obs j x) g₂).nonneg y).eq_or_lt with hz|hz
        · simp [hz.symm]
        · exact mul_le_mul_of_nonneg_left (h y hz) hz.le
      apply hMonoSupport
      intro y hy
      obtain ⟨hyP,hyObs⟩ := historyFiber_positive_imp ν (obs j) (obs j x) g₂ y hy
      have hA' := runActive_preserved_in_fiber obs keep rank i start T j x y
        (dyadicObservation_is_history j x y) hA hyObs.symm
      have hRank := active_rank_eq_entry obs keep rank i start T j y hA' (hEntry y hyP)
      by_cases hSurv : requestSurvival y.1 t (terminalHistoryLabel t (decoratedPrefix t x) ⟨l.val,by omega⟩ b)
      · have hy' : decoratedPrefix t y=decoratedPrefix t x := hyObs
        have hWas := hSurv
        rw [← hy'] at hSurv
        have hEv := priced_parent_event_to_run_side Q l color i start t y b hA' hRank hSurv
        have hE : E b y := hEv
        rw [if_pos hWas,if_pos hE]
      · simp [hSurv]
        split <;> norm_num
    rw [CouponBayesTable.clockPrice,dif_pos hj,historyConditionalValue,dif_pos hPx]
    exact (div_le_iff₀ (by positivity : 0 < 2*w)).mp hEv |>.trans_eq (mul_comm _ _)
  obtain ⟨R,hR,hRA,hPay,hSurv⟩ := runConditional_snapshot_bridge ν obs keep rank i start T Q.clockPrice hn
    dyadicObservation_is_history E C (by positivity : 0 ≤ 4*γ/w) (by positivity : 0 ≤ 2*w)
    hC hRawPay hRawSurv
  let shot := fun j y=>restrictRunFingerprint j (φ y)
  let clippedCoupon := fun (t : Fin T) y=>if Act t.val y then C t.val y else 0
  have hBudget (y : ParallelDecoratedWord T depth) :
      ∑ j : Fin T,clippedCoupon j y ≤ 4*((if E false y then (1:ℝ) else 0)+(if E true y then (1:ℝ) else 0)) := by
    by_cases hy : 0 < ν.prob y
    · let S := univ.filter (fun j : Fin T=> Act j.val y)
      let J := univ.filter (fun j : Fin T=> (φ y).1.val ≤ j.val ∧ keep j.val (obs j.val y))
      let sign := fun j : Fin T=>Q.chosenSign j.val (obs j.val y)
      let paid := S.filter (fun j=>y.2.val (signedCellLabel y.1 ⟨l.val+1,by omega⟩ j (sign j))=some j)
      have hPar (j : Fin T) (hj : j∈S) : dyadicCell ⟨l.val,by omega⟩ (y.1 j)=i := by
        have hh := active_rank_eq_entry obs keep rank i start T j.val y (mem_filter.mp hj).2 (hEntry y hy)
        change pickedRank l j.val (dyadicObservation j.val y)=i at hh
        rw [pickedRank_actual l j y] at hh
        exact hh
      have hLater (j : Fin T) (hj : j∈S) (k : Fin T) (hk : k∈J) :
          j < k ∧ (i.val:ℤ)%8=((dyadicCell ⟨l.val,by omega⟩ (y.1 k)).val:ℤ)%8 := by
        have hSj := (mem_filter.mp hj).2
        have hJk := (mem_filter.mp hk).2
        have hc := pickedKeep_same_color Q l color j k y hSj.2.2 hJk.2
        rw [hPar j hj] at hc
        exact ⟨hSj.2.1.trans_le hJk.1,hc⟩
      have hFour := colored_run_coupon_budget y ⟨l.val,by omega⟩ l.isLt i S J sign hPar hLater
      change paid.card ≤ 4 ∧ _ at hFour
      have hCount : (∑ j : Fin T, clippedCoupon j y) = (paid.card:ℝ) := by
        simp only [clippedCoupon,C,if_pos hy,pickedCoupon]
        have hW (j : Fin T) : (if Act j.val y then
            (if hj : j.val < T then (if y.2.val
              (signedCellLabel y.1 ⟨l.val+1,by omega⟩ ⟨j.val,hj⟩ (Q.chosenSign j.val (obs j.val y)))=some ⟨j.val,hj⟩
                then (1:ℝ) else 0) else 0) else 0)
              = if j∈paid then 1 else 0 := by
          simp [paid,S,sign,dif_pos j.isLt,ite_and]
        calc
          _ = ∑ j : Fin T, if j∈paid then (1:ℝ) else 0 := sum_congr rfl (fun j _=>hW j)
          _ = _ := by rw [← sum_filter]; simp
      rw [hCount]
      by_cases hp : paid.Nonempty
      · have hk : (paid.card:ℝ) ≤ 4 := by exact_mod_cast hFour.1
        apply hk.trans
        rcases hFour.2 hp with hh|hh
        · have he : E false y := by
            intro j hj₁ hj₂ hkeep
            let j' : Fin T := ⟨j,hj₂⟩
            have hJ : j'∈J := mem_filter.mpr ⟨mem_univ _,hj₁,hkeep⟩
            change (pickedRank l j'.val (dyadicObservation j'.val y)) ≤ i
            rw [pickedRank_actual l j' y]
            exact hh j' hJ
          rw [if_pos he]
          split <;> norm_num
        · have he : E true y := by
            intro j hj₁ hj₂ hkeep
            let j' : Fin T := ⟨j,hj₂⟩
            have hJ : j'∈J := mem_filter.mpr ⟨mem_univ _,hj₁,hkeep⟩
            change i≤pickedRank l j'.val (dyadicObservation j'.val y)
            rw [pickedRank_actual l j' y]
            exact hh j' hJ
          rw [if_pos he]
          split <;> norm_num
      · rw [not_nonempty_iff_eq_empty.mp hp,card_empty,Nat.cast_zero]
        split <;> split <;> norm_num
    · have hz : ∀ j : Fin T, clippedCoupon j y=0 := by
        intro j; simp [clippedCoupon,C,hy]
      simp only [hz,sum_const_zero]
      split <;> split <;> norm_num
  let Γ := K*γ*w^s
  have hΓ : 0 < Γ := by dsimp [Γ]; positivity
  intro d u hd hu
  have hBound := hLocal ν φ E (fun j : Fin T=>j.val) (fun j=>R j.val) clippedCoupon hw hγ
    (fun j=>hR j.val) (fun j y=>by unfold clippedCoupon; split; exact hC _ _; exact le_rfl)
    hBudget (fun j e=>hPay j.val e) (fun j=>j.isLt.le) (fun j y b=>hSurv j.val y b) d u hd hu
  change ν.ev (fun y=>runSliceCharge obs keep
      (fun j y=>(Q.clockPrice j (obs j y))^(2+s)) start (φ y).1.val y)/Γ ≤ _
  apply (div_le_iff₀ hΓ).mpr
  rw [mul_comm]
  refine (le_of_eq ?_).trans hBound
  apply finite_ev_congr_support
  intro y hy
  have hT : (φ y).1.val ≤ T := Nat.lt_succ_iff.mp (φ y).1.isLt
  rw [Fin.sum_univ_eq_sum_range (fun j=>(R j (shot j y))^(2+s))]
  unfold runSliceCharge
  have hEq (j : ℕ) : (R j (shot j y))^(2+s) =
      if start ≤ j ∧ j < (φ y).1.val then
        (if keep j (obs j y) then (Q.clockPrice j (obs j y))^(2+s) else 0) else 0 := by
    rw [hRA j y hy]
    dsimp only [Act,beforeRunExit,φ,runFingerprint]
    by_cases h : start ≤ j ∧ j < runExit obs keep rank i (start+1) T y
    · by_cases hK : keep j (obs j y) <;> simp [h,hK,zero_rpow (by linarith : 2+s≠0)]
    · simp only [if_neg h]
      have hZ : ¬(start ≤ j ∧ j < runExit obs keep rank i (start+1) T y ∧ keep j (obs j y)) :=
        fun hz=>h ⟨hz.1,hz.2.1⟩
      simp [hZ,zero_rpow (by linarith : 2+s≠0)]
  simp_rw [hEq]
  have hSet : ((range T).filter (fun j=>start≤j ∧ j<(φ y).1.val))=Ico start (φ y).1.val := by
    ext j
    simp only [mem_filter,mem_Ico,mem_range]
    omega
  rw [← hSet,sum_filter]

end OneExponent
namespace OneExponent
open Finset Real

theorem rankedRunTree_charge_bound_of_pass_positive {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hp : Pass s) (hn : 1 ≤ n) (T : ℕ) (t : RankedRunTree n)
    (hv : t.valid (1+s/2) (fun _=>True) T) :
    t.charge  ≤  (16:ℝ)^(1+s/2)*((((n*(2*overflowDepth T+1):ℕ):ℝ)^s)+1) := by
  obtain ⟨W,_,hl,hd,_,hc⟩ := rankedRunTree_replay_pressure t (by linarith) _ T hv
  have hN : 2 ≤ n*(2*overflowDepth T+1) := by
    have hK : 0 < overflowDepth T := by unfold overflowDepth; omega
    nlinarith
  have h := (weak_pressure_censoring_u1 hs T W hl hd).trans (add_le_add_right (hp _ hN) 1)
  have hpos : 0 < (16:ℝ)^(1+s/2) := by positivity
  rw [← div_eq_inv_mul,div_le_iff₀ hpos] at h
  exact hc.trans (by simpa [mul_comm] using h)

/-- The first selected arrival is another true stopped observation. All
zero-hit words contribute zero, and its positive fibers inherit the same
uniform run-word pressure envelope. -/
theorem first_run_global_moment_bound {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H]
    {n : ℕ} (obs : ℕ→Y→H) (keep : ℕ→H→Prop) (rank : ℕ→H→Fin n)
    (T : ℕ) {s scale : ℝ} (hs : 0 ≤ s) (hp : Pass s) (hn : 1 ≤ n)
    (hScale : 0 < scale) (benefit : ℕ→Y→ℝ) (μ : Law Y)
    (Inv : ℕ→Fin n→Law Y→Prop)
    (hLocal : ∀ t < T, ∀ i ν, Inv t i ν → runLocallyPaid obs keep rank T (1+s/2) scale benefit t i ν)
    (hNext : ∀ t < T, ∀ i ν, Inv t i ν →
      let φ := runFingerprint obs keep rank i (t+1) T
      ∀ (e : RunFingerprint T H) (hp : 0 < historyFiberMass ν φ e),
      ∀ j : Fin n, (∀ y, φ y=e → rank e.1.val (obs e.1.val y)=j) →
        e.1.val < T → Inv e.1.val j (historyFiberLaw ν φ e hp))
    (hFirst :
      let φ := runFingerprint obs keep (fun _ _=>true) false 0 T
      ∀ (e : RunFingerprint T H) (hp : 0 < historyFiberMass μ φ e),
      ∀ j : Fin n, (∀ y, φ y=e → rank e.1.val (obs e.1.val y)=j) →
        e.1.val < T → Inv e.1.val j (historyFiberLaw μ φ e hp)) :
    μ.ev (fun y=>runSliceCharge obs keep benefit 0 T y)  ≤
      scale*(16:ℝ)^(1+s/2)*((((n*(2*overflowDepth T+1):ℕ):ℝ)^s)+1) := by
  classical
  let φ := runFingerprint obs keep (fun _ _=>true) false 0 T
  let B := (16:ℝ)^(1+s/2)*((((n*(2*overflowDepth T+1):ℕ):ℝ)^s)+1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAtom (e : RunFingerprint T H) (hp' : 0 < historyFiberMass μ φ e) :
      (historyFiberLaw μ φ e hp').ev (fun y=>runSliceCharge obs keep benefit 0 T y) ≤ scale*B := by
    let ν := historyFiberLaw μ φ e hp'
    have hIdentity (y : Y) (hE : φ y=e) :
        e.1.val=nextSelected obs keep 0 T y := by
      rw [← hE]
      change runExit obs keep (fun _ _=>true) false 0 T y=_
      simp [runExit]
    have hNoEarly (y : Y) (hE : φ y=e) :
        runSliceCharge obs keep benefit 0 e.1.val y=0 := by
      unfold runSliceCharge
      apply sum_eq_zero
      intro j hj
      have h := (nextSelected_spec obs keep 0 T y).2.2
      rw [← hIdentity y hE] at h
      rw [if_neg (h j (Nat.zero_le _) (mem_Ico.mp hj).2)]
    by_cases hT : e.1.val < T
    · let i := ((e.2 e.1).map (rank e.1.val)).getD ⟨0,by omega⟩
      have hI (y : Y) (he : φ y=e) : rank e.1.val (obs e.1.val y)=i := by
        have hf := runFingerprint_contains_observation obs keep (fun _ _=>true) false 0 T y e he
        simp [i,hf]
      have hStart (y : Y) (hy : 0 < ν.prob y) :
          keep e.1.val (obs e.1.val y) ∧ rank e.1.val (obs e.1.val y)=i := by
        have he := (historyFiber_positive_imp μ φ e hp' y hy).2
        have H := (nextSelected_spec obs keep 0 T y).2.1
        rw [← hIdentity y he] at H
        exact ⟨(H hT).2,hI y he⟩
      obtain ⟨u,hU,_,hMass⟩ := actual_paid_run_tree obs keep rank T (1+s/2) scale hScale benefit Inv
        hLocal hNext T e.1.val i ν (fun _=>True) (by omega) trivial
        (fun _=>hFirst e hp' i hI hT) (fun y hy _=>hStart y hy)
      have hP := rankedRunTree_charge_bound_of_pass_positive hs hp hn T u hU
      change u.charge ≤ B at hP
      rw [hMass] at hP
      have heq : ν.ev (fun y=>runSliceCharge obs keep benefit 0 T y)=
          ν.ev (fun y=>runSliceCharge obs keep benefit e.1.val T y) := by
        apply finite_ev_congr_support
        intro y hy
        rw [runSliceCharge_split obs keep benefit 0 e.1.val T (Nat.zero_le _) hT.le y,
          hNoEarly y (historyFiber_positive_imp μ φ e hp' y hy).2,zero_add]
      rw [heq]
      exact ((div_le_iff₀ hScale).mp hP).trans_eq (mul_comm _ _)
    · have hE : e.1.val=T := le_antisymm (Nat.lt_succ_iff.mp e.1.isLt) (not_lt.mp hT)
      rw [← ev_const ν (scale*B)]
      apply sum_le_sum
      intro y _
      rcases (ν.nonneg y).eq_or_lt with hz|hy
      · simp [ν, hz.symm]
      · apply mul_le_mul_of_nonneg_left _ hy.le
        dsimp only
        rw [← hE,hNoEarly y (historyFiber_positive_imp μ φ e hp' y hy).2]
        exact mul_nonneg hScale.le hB
  rw [historyDisintegration μ φ]
  calc
    _  ≤  ∑ e, historyFiberMass μ φ e*(scale*B) := by
      apply sum_le_sum
      intro e _
      by_cases h : 0 < historyFiberMass μ φ e
      · simp only [dif_pos h]
        exact mul_le_mul_of_nonneg_left (hAtom e h) h.le
      · simp only [dif_neg h]
        exact mul_nonneg ((historyPushLaw μ φ).nonneg e) (mul_nonneg hScale.le hB)
    _ = _ := by
      rw [← sum_mul]
      have h := (historyPushLaw μ φ).total
      change ∑ e,historyFiberMass μ φ e=1 at h
      rw [h,one_mul]
      unfold B
      ring

end OneExponent
namespace OneExponent
open Finset Real

def DyadicPriorAt {T depth : ℕ} (μ : Law (ParallelDecoratedWord T depth)) (j : ℕ)
    (ν : Law (ParallelDecoratedWord T depth)) : Prop :=
  ∃ h : CouponPrefix T depth, ∃ hp : 0 < historyFiberMass μ (dyadicObservation j) h,
    ν=historyFiberLaw μ (dyadicObservation j) h hp

theorem dyadicPrior_from_vector {T depth : ℕ} (μ : Law (ParallelDecoratedWord T depth))
    (j : ℕ) (hj : j ≤ T) (e : Fin (T+1)→Option (CouponPrefix T depth))
    (hp : 0 < historyFiberMass μ (observedVector dyadicObservation T j) e) :
    DyadicPriorAt μ j (historyFiberLaw μ (observedVector dyadicObservation T j) e hp) := by
  obtain ⟨y,hy,he⟩ := historyFiber_positive_witness μ (observedVector dyadicObservation T j) e hp
  let h := dyadicObservation j y
  have hpos : 0 < historyFiberMass μ (dyadicObservation j) h :=
    fiber_positive_of_atom μ (dyadicObservation j) y hy
  refine ⟨h,hpos,historyFiberLaw_eq_of_same_fiber μ _ _ _ _ hp hpos (fun z=>?_ )⟩
  rw [← he]
  exact dyadicObservation_vector_fiber j hj z y

theorem dyadicPrior_exit_invariant {T depth : ℕ} {A : Type}
    (μ ν : Law (ParallelDecoratedWord T depth)) (t : ℕ) (ht : t < T)
    (hν : DyadicPriorAt μ t ν) (keep : ℕ→CouponPrefix T depth→Prop)
    (rank : ℕ→CouponPrefix T depth→A) (i : A) (e : RunFingerprint T (CouponPrefix T depth))
    (hE : 0 < historyFiberMass ν (runFingerprint dyadicObservation keep rank i (t+1) T) e) :
    DyadicPriorAt μ e.1.val (historyFiberLaw ν
      (runFingerprint dyadicObservation keep rank i (t+1) T) e hE) := by
  classical
  let φ := runFingerprint (@dyadicObservation T depth) keep rank i (t+1) T
  obtain ⟨h,hP,hN⟩ := hν
  obtain ⟨y,hy,he⟩ := historyFiber_positive_witness ν φ e hE
  have hμ := historyFiber_positive_imp μ (dyadicObservation t) h hP y (by simpa [hN] using hy)
  let g := observedVector dyadicObservation T t y
  have hG : 0 < historyFiberMass μ (observedVector dyadicObservation T t) g :=
    fiber_positive_of_atom μ (observedVector dyadicObservation T t) y hμ.1
  have hFold : ν=historyFiberLaw μ (observedVector dyadicObservation T t) g hG := by
    rw [hN]
    apply historyFiberLaw_eq_of_same_fiber
    intro z
    rw [← hμ.2]
    exact (dyadicObservation_vector_fiber t ht.le z y).symm
  have hE' : 0 < historyFiberMass (historyFiberLaw μ (observedVector dyadicObservation T t) g hG) φ e := by
    rw [← hFold]
    exact hE
  obtain ⟨hP',he'⟩ := run_recondition_is_raw_prefix μ dyadicObservation keep rank i t T ht g hG e hE'
  have hPrior := dyadicPrior_from_vector μ e.1.val (Nat.lt_succ_iff.mp e.1.isLt) e.2 hP'
  rw [← he'] at hPrior
  have hc := historyFiberLaw_congr_base ν _ hFold φ e hE hE'
  rw [hc]
  exact hPrior

theorem dyadicPrior_first_invariant {T depth : ℕ} {A : Type} (μ : Law (ParallelDecoratedWord T depth))
    (keep : ℕ→CouponPrefix T depth→Prop) (rank : ℕ→CouponPrefix T depth→A) (i : A)
    (e : RunFingerprint T (CouponPrefix T depth))
    (hp : 0 < historyFiberMass μ (runFingerprint dyadicObservation keep rank i 0 T) e) :
    DyadicPriorAt μ e.1.val (historyFiberLaw μ (runFingerprint dyadicObservation keep rank i 0 T) e hp) := by
  classical
  let φ := runFingerprint (@dyadicObservation T depth) keep rank i 0 T
  obtain ⟨y,hy,he⟩ := historyFiber_positive_witness μ φ e hp
  have heObs : observedVector dyadicObservation T e.1.val y=e.2 := by rw [← he]; rfl
  have hP : 0 < historyFiberMass μ (observedVector dyadicObservation T e.1.val) e.2 := by
    rw [← heObs]
    exact fiber_positive_of_atom μ (observedVector dyadicObservation T e.1.val) y hy
  have hLaw := historyFiberLaw_eq_of_same_fiber μ φ (observedVector dyadicObservation T e.1.val)
    e e.2 hp hP (fun z=>by
      have hF := runFingerprint_fiber_eq_prefix dyadicObservation keep rank i 0 T y z
      change φ y=φ z ↔ observedVector dyadicObservation T ((φ y).1.val) y =
        observedVector dyadicObservation T ((φ y).1.val) z at hF
      rw [he,heObs] at hF
      exact ⟨fun h=>(hF.mp h.symm).symm,fun h=>(hF.mpr h.symm).symm⟩)
  rw [hLaw]
  exact dyadicPrior_from_vector μ e.1.val (Nat.lt_succ_iff.mp e.1.isLt) e.2 hP

/-- Restrict an activated chronological posterior to one level and one color. -/
theorem coin_coupon_selected_color_moment {s : ℝ} (hs : 0 < s) (hp : Pass s) :
    ∃ K>0, ∀ {T depth : ℕ} (μ : Law (ParallelDecoratedWord T depth)) {γ : ℝ} (_hγ : 0 < γ)
      (Q : CouponBayesTable μ γ) (l : Fin depth) (color : Fin 8),
      μ.ev (fun y => runSliceCharge dyadicObservation (pickedKeep Q l color)
        (fun j y=>(Q.clockPrice j (dyadicObservation j y))^(2+s)) 0 T y)  ≤
      (transferWidth l.val)^s *
        (K*γ*(((2^(l.val)*(2*overflowDepth T+1):ℕ):ℝ)^s+1)) := by
  classical
  obtain ⟨K,hK,hLocal⟩ := couponBayes_color_local_paid hs
  let a := 1+s/2
  refine ⟨K*(16:ℝ)^a,by positivity,?_⟩
  intro T depth μ γ hγ Q l color
  let w := transferWidth l.val
  let obs := (@dyadicObservation T depth)
  let keep := pickedKeep Q l color
  let rank := @pickedRank T depth l
  let scale := K*γ*w^s
  let State := fun t i ν => DyadicPriorAt μ t ν ∧ ∀ y, 0 < ν.prob y → rank t (obs t y)=i
  have hLoc (t : ℕ) (_ht : t < T) (i : Fin (2^l.val)) (ν : Law (ParallelDecoratedWord T depth)) (H : State t i ν) :
      runLocallyPaid obs keep rank T a scale (fun j y=>(Q.clockPrice j (obs j y))^(2+s)) t i ν := by
    obtain ⟨⟨h,hp',rfl⟩,hEntry⟩ := H
    exact hLocal μ hγ Q l color t i h hp' hEntry
  have hN (t : ℕ) (ht : t < T) (i : Fin (2^l.val)) (ν : Law (ParallelDecoratedWord T depth))
      (H : State t i ν) (e : RunFingerprint T (CouponPrefix T depth))
      (he : 0 < historyFiberMass ν (runFingerprint obs keep rank i (t+1) T) e)
      (j : Fin (2^l.val)) (hj : ∀ y, runFingerprint obs keep rank i (t+1) T y=e → rank e.1.val (obs e.1.val y)=j)
      (_hT : e.1.val < T) :
      State e.1.val j (historyFiberLaw ν (runFingerprint obs keep rank i (t+1) T) e he) :=
    ⟨dyadicPrior_exit_invariant μ ν t ht H.1 keep rank i e he,
      fun y hy=>hj y (historyFiber_positive_imp ν (runFingerprint obs keep rank i (t+1) T) e he y hy).2⟩
  have hF (e : RunFingerprint T (CouponPrefix T depth))
      (he : 0 < historyFiberMass μ (runFingerprint obs keep (fun _ _=>true) false 0 T) e)
      (j : Fin (2^l.val)) (hj : ∀ y, runFingerprint obs keep (fun _ _=>true) false 0 T y=e →
        rank e.1.val (obs e.1.val y)=j) (_hT : e.1.val < T) :
      State e.1.val j (historyFiberLaw μ (runFingerprint obs keep (fun _ _=>true) false 0 T) e he) :=
    ⟨dyadicPrior_first_invariant μ keep (fun _ _=>true) false e he,
      fun y hy=>hj y (historyFiber_positive_imp μ (runFingerprint obs keep (fun _ _=>true) false 0 T) e he y hy).2⟩
  have hsP : 0<scale := mul_pos (mul_pos hK hγ) (rpow_pos_of_pos (transferWidth_pos _) _)
  have hn : 1≤(2:ℕ)^l.val := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have h := first_run_global_moment_bound obs keep rank T hs.le hp hn hsP
    (fun j y=>(Q.clockPrice j (obs j y))^(2+s)) μ State hLoc hN hF
  apply h.trans_eq
  dsimp [scale,w,a]
  ring

end OneExponent
namespace OneExponent
open Finset Real

theorem sum_three_rotate {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : I→J→K→ℝ) :
    (∑ i,∑ j,∑ k,f i j k)=∑ k,∑ i,∑ j,f i j k := by
  calc
    _ = ∑ i,∑ k,∑ j,f i j k := sum_congr rfl (fun i _=>sum_comm)
    _ = _ := sum_comm

theorem sum_picked_keeps {T depth : ℕ} {μ : Law (ParallelDecoratedWord T depth)} {γ : ℝ}
    (Q : CouponBayesTable μ γ) (t : Fin T) (h : CouponPrefix T depth) (r : ℝ) :
    ∑ l : Fin depth, ∑ color : Fin 8, (if pickedKeep Q l color t.val h then r else 0) =
      (if (Q.selected t h).isSome then r else 0) := by
  classical
  cases he : Q.selected t h with
  | none => simp [pickedKeep,CouponBayesTable.clockPick,t.isLt,he]
  | some z =>
    obtain ⟨l,d⟩ := z
    let c : Fin 8 := ⟨(pickedRank l t.val h).val%8,Nat.mod_lt _ (by decide)⟩
    rw [sum_eq_single l]
    · rw [sum_eq_single c]
      · simp [pickedKeep,CouponBayesTable.clockPick,t.isLt,he,c]
      · intro b _ hb
        have hneq : (pickedRank l t.val h).val%8≠b.val := fun he=>hb (Fin.ext he.symm)
        simp [pickedKeep,CouponBayesTable.clockPick,t.isLt,he,hneq]
      · simp
    · intro j _ hj
      have hneq : l≠j := hj.symm
      simp [pickedKeep,CouponBayesTable.clockPick,t.isLt,he,hneq]
    · simp

theorem coupon_bayes_sum_uniform {s : ℝ} (hs : 0 < s) (hp : Pass s) :
    ∃ c>0, ∀ T≥1, ∀ {γ : ℝ}, 0 < γ →
      ∀ μ : Law (ParallelDecoratedWord T (requestDepth T)), ∃ plan : CouponPolicy decoratedPrefixLegal,
      μ.ev (couponPolicyPay decoratedPrefix decoratedPrefixLegal (parallelCouponPaid γ) plan)  ≤
        γ+4*(T:ℝ)^(1/2:ℝ)+ (T:ℝ)^g_of_s_real s * (c*γ*(L T)^(1+s))^(1/(2+s)) := by
  classical
  obtain ⟨K,hK,hColor⟩ := coin_coupon_selected_color_moment hs hp
  let c := 16*K*(7:ℝ)^s
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  intro T hT γ hγ μ
  obtain ⟨Q⟩ := coupon_bayes_table_exists μ hγ
  let d := requestDepth T
  let large := fun (t : Fin T) (y : ParallelDecoratedWord T d) =>
    if (Q.selected t (decoratedPrefix t y)).isSome then Q.clipped t (decoratedPrefix t y) else 0
  have hL (t : Fin T) (y : ParallelDecoratedWord T d) : 0 ≤ large t y := by
    unfold large
    split
    · exact Q.clipped_nonneg _ _
    · exact le_rfl
  have hSmall (y : ParallelDecoratedWord T d) (hy : 0 < μ.prob y) :
      ∑ t : Fin T,Q.clipped t (decoratedPrefix t y) ≤
        (∑ t : Fin T,large t y)+4*(T:ℝ)^(1/2:ℝ) := by
    have hP (t : Fin T) : Q.clipped t (decoratedPrefix t y) ≤ large t y+4*transferWidth d := by
      cases he : Q.selected t (decoratedPrefix t y) with
      | none =>
        have h := Q.none_small t _ (fiber_positive_of_atom μ (decoratedPrefix t) y hy) he
        simpa [large,he] using h.le
      | some z =>
        simp only [large,he,Option.isSome_some,if_true]
        have h := (transferWidth_pos d).le
        linarith
    have hS := sum_le_sum (s:=(univ : Finset (Fin T))) (fun t _=>hP t)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hS
    have hh := mul_le_mul_of_nonneg_left (requestSmall_cost hT) (by norm_num : (0:ℝ) ≤ 4)
    have hn : (T:ℝ)*(4*transferWidth d) ≤ 4*(T:ℝ)^(1/2:ℝ) := by
      simpa [d,mul_left_comm] using hh
    linarith
  have hEvSmall : μ.ev (fun y=>∑ t,Q.clipped t (decoratedPrefix t y)) ≤
      μ.ev (fun y=>∑ t,large t y)+4*(T:ℝ)^(1/2:ℝ) := by
    have hS : μ.ev (fun y=>∑ t,Q.clipped t (decoratedPrefix t y)) ≤
        μ.ev (fun y=>(∑ t,large t y)+4*(T:ℝ)^(1/2:ℝ)) := by
      apply sum_le_sum
      intro y _
      rcases (μ.nonneg y).eq_or_lt with hz|hy
      · simp [hz.symm]
      · exact mul_le_mul_of_nonneg_left (hSmall y hy) hy.le
    simpa only [Law.ev,mul_add,sum_add_distrib,← sum_mul,μ.total,one_mul] using hS
  let moment := fun (l : Fin d) (color : Fin 8) (y : ParallelDecoratedWord T d) =>
    runSliceCharge dyadicObservation (pickedKeep Q l color)
      (fun j y=>(Q.clockPrice j (dyadicObservation j y))^(2+s)) 0 T y
  have hPartition (y : ParallelDecoratedWord T d) : ∑ t,(large t y)^(2+s) =
      ∑ l : Fin d, ∑ color : Fin 8, moment l color y := by
    unfold moment runSliceCharge
    simp only [Nat.Ico_zero_eq_range]
    have hConv (l : Fin d) (color : Fin 8) :
        (∑ j∈range T, if pickedKeep Q l color j (dyadicObservation j y) then
          (Q.clockPrice j (dyadicObservation j y))^(2+s) else 0) =
        ∑ t : Fin T, if pickedKeep Q l color t.val (decoratedPrefix t y) then
          (Q.clipped t (decoratedPrefix t y))^(2+s) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j=>if pickedKeep Q l color j (dyadicObservation j y) then
        (Q.clockPrice j (dyadicObservation j y))^(2+s) else 0)]
      apply sum_congr rfl
      intro t _
      rw [dyadicObservation_fin,CouponBayesTable.clockPrice,dif_pos t.isLt]
    simp_rw [hConv]
    rw [sum_three_rotate]
    apply sum_congr rfl
    intro t _
    rw [sum_picked_keeps]
    unfold large
    split <;> simp [*,Real.zero_rpow (by linarith : 2+s≠0)]
  let J := fun (l : Fin (d+1)) color =>
    if hl : l.val < d then μ.ev (moment ⟨l.val,hl⟩ color) / (transferWidth l.val)^s else 0
  have hJ (l : Fin (d+1)) (color : Fin 8) :
      J l color  ≤  K*γ*(((((2:ℕ)^l.val)*(2*overflowDepth T+1):ℕ):ℝ)^s+1) := by
    unfold J
    split
    · rename_i hl
      have hh := hColor μ hγ Q ⟨l.val,hl⟩ color
      exact (div_le_iff₀ (rpow_pos_of_pos (transferWidth_pos l.val) _)).mpr
        (by simpa [moment,mul_comm] using hh)
    · positivity
  have hTotal := sum_scaled_run_charges hs.le hT (requestDepth_scales hT).2.2 (mul_nonneg hK.le hγ.le) J hJ
  have hMomAggregate : μ.ev (fun y=>∑ t,(large t y)^(2+s))  ≤  c*γ*(L T)^(1+s) := by
    rw [show c*γ*(L T)^(1+s)=16*(K*γ)*(7:ℝ)^s*(L T)^(1+s) by dsimp [c]; ring]
    apply le_trans _ hTotal
    simp_rw [hPartition,Law.ev,mul_sum]
    change (∑ y,∑ l : Fin d,∑ color : Fin 8, μ.prob y*moment l color y)≤_
    have hSwap : (∑ y,∑ l : Fin d,∑ color : Fin 8, μ.prob y*moment l color y)=
        ∑ l : Fin d, ∑ color : Fin 8, ∑ y,μ.prob y*moment l color y :=
      (sum_three_rotate (fun l color y=>μ.prob y*moment l color y)).symm
    rw [hSwap]
    let f := fun j=>if hj : j<d then ∑ color : Fin 8, ∑ y, μ.prob y*moment ⟨j,hj⟩ color y else 0
    let g := fun j=>if hj : j<d+1 then ∑ color : Fin 8,(transferWidth j)^s*J ⟨j,hj⟩ color else 0
    have hf' : (∑ l : Fin d, ∑ color : Fin 8, ∑ y, μ.prob y*moment l color y)=∑ j∈range d,f j := by
      rw [← Fin.sum_univ_eq_sum_range f]
      exact sum_congr rfl (fun l _=>by simp [f,l.isLt])
    have hg' : (∑ l : Fin (d+1), ∑ color : Fin 8,(transferWidth l.val)^s*J l color)=∑ j∈range (d+1),g j := by
      rw [← Fin.sum_univ_eq_sum_range g]
      exact sum_congr rfl (fun l _=>by simp [g,l.isLt])
    rw [hf',hg',sum_range_succ]
    apply le_of_eq
    have hZero : g d=0 := by simp [g,J]
    rw [hZero,add_zero]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simp only [f,g,dif_pos hj',dif_pos (Nat.lt_succ_of_lt hj'),J]
    apply sum_congr rfl
    intro color _
    rw [mul_div_cancel₀ _ (rpow_pos_of_pos (transferWidth_pos j) s).ne']
    rfl
  have hc0 : 0≤c := by dsimp [c]; positivity
  have hHolder := coupon_u4_moment_to_sum μ large hs.le (mul_nonneg (mul_nonneg hc0 hγ.le) (rpow_nonneg (L_pos T).le (1+s))) hL hMomAggregate
  simp only [Fintype.card_fin] at hHolder
  exact ⟨Q.plan,Q.bayes_bound.trans (by linarith [hEvSmall,hHolder])⟩

end OneExponent
namespace OneExponent
open Finset Real

def rawRequestPrefix {T depth : ℕ} (t : Fin T) (x : DyadicRequests T depth) :
    CouponPrefix T depth := fun j=>if j≤t then some (x j) else none

theorem bounded_fractional_request_from_bayes {s C : ℝ} (_hs : 0<s) (_hC : 0<C)
    (hBayes : ∀ T≥1, ∀ {γ : ℝ}, 0<γ →
      ∀ μ : Law (ParallelDecoratedWord T (requestDepth T)), ∃ plan : CouponPolicy decoratedPrefixLegal,
      μ.ev (couponPolicyPay decoratedPrefix decoratedPrefixLegal (parallelCouponPaid γ) plan) ≤
        γ+4*(T:ℝ)^(1/2:ℝ)+ (T:ℝ)^g_of_s_real s * (C*γ*(L T)^(1+s))^(1/(2+s))) :
    ∀ T≥1, ∀ {γ : ℝ}, 0<γ →
      ∃ M : Fin T→CouponPrefix T (requestDepth T)→
        Proposal (DyadicCouponLabel (requestDepth T)) (selectedLabelCount (requestDepth T)),
        (∀ t h i, 0<(M t h).prob i → decoratedPrefixLegal t h i) ∧
        ∀ x : DyadicRequests T (requestDepth T),
          fractionalCouponCharge γ x (fun t i=>(M t (rawRequestPrefix t x)).prob i) ≤
            γ+4*(T:ℝ)^(1/2:ℝ)+(T:ℝ)^g_of_s_real s*(C*γ*(L T)^(1+s))^(1/(2+s))+1 := by
  classical
  intro T hT γ hγ
  let depth := requestDepth T
  let cap := γ+4*(T:ℝ)^(1/2:ℝ)+(T:ℝ)^g_of_s_real s*(C*γ*(L T)^(1+s))^(1/(2+s))
  obtain ⟨Q,hQ⟩ := coupon_request_minimax (@decoratedPrefix T depth) (@decoratedPrefixLegal T depth)
    decoratedPrefix_has_legal (parallelCouponPaid γ) (b:=cap) (b':=cap+1) (by linarith)
    (fun μ => by
      obtain ⟨plan,h⟩ := hBayes T hT hγ μ
      exact ⟨plan,by rw [← coupon_policy_pay_reassemble]; exact h⟩)
  let P := couponPolicyMarginal decoratedPrefixLegal Q
  have hL (t : Fin T) (h : CouponPrefix T depth) (i : DyadicCouponLabel depth)
      (hi : 0<(P t h).prob i) : decoratedPrefixLegal t h i := by
    by_contra hBad
    have hz := couponPolicyMarginal_legal decoratedPrefixLegal Q t h i hBad
    change 0<(couponPolicyMarginal decoratedPrefixLegal Q t h).prob i at hi
    linarith
  let M := fun t h=>proposalOfRequestLaw t h (P t h) (hL t h)
  refine ⟨M,hL,?_⟩
  intro x
  obtain ⟨y,hy,hCost⟩ := fractional_charge_attained γ x
    (fun t i=>(M t (rawRequestPrefix t x)).prob i)
  have hPrice (t : Fin T) : rawRequestPrefix t x=decoratedPrefix t y := by
    rw [← hy]
    rfl
  rw [← hCost]
  have h := couponPolicyMarginal_pay (T:=Fin T) (H:=CouponPrefix T depth) (A:=DyadicCouponLabel depth)
    (Y:=ParallelDecoratedWord T depth) decoratedPrefixLegal decoratedPrefix (parallelCouponPaid γ) Q y
  change _ = ∑ t,∑ i, (P t (decoratedPrefix t y)).prob i*parallelCouponPaid γ t y i at h
  simp_rw [hPrice]
  exact (le_of_eq h.symm).trans (hQ y).le

end OneExponent
namespace OneExponent
open Finset

def pointMassLaw {I : Type} [Fintype I] [DecidableEq I] (i : I) : Law I where
  prob j := if j=i then 1 else 0
  nonneg j := by split <;> norm_num
  total := by simp

def pointMassProposal {I : Type} [Fintype I] [DecidableEq I]
    (D : ℕ) (hD : 0 < D) (i : I) : Proposal I D where
  toLaw := pointMassLaw i
  sparse := by
    have hS : univ.filter (fun j=>(0:ℝ)<(pointMassLaw i).prob j)={i} := by
      ext j; by_cases h : j=i <;> simp [pointMassLaw,h]
    rw [hS,card_singleton]
    exact hD

def partialRequestPrefix {T depth : ℕ} (t : Fin T) (x : ℕ→Fin (2^depth)) : CouponPrefix T depth :=
  fun j => if j≤t then some (x j.val) else none

theorem partialRequestPrefix_eq {T depth : ℕ} (t : Fin T) (x y : ℕ→Fin (2^depth))
    (h : ∀ j≤t.val, x j=y j) : partialRequestPrefix t x=partialRequestPrefix t y := by
  funext j
  by_cases hj : j≤t
  · simp [partialRequestPrefix,hj,h j.val hj]
  · simp [partialRequestPrefix,hj]

def proposalFromMarginals {T depth : ℕ}
    (M : Fin T→CouponPrefix T depth→Proposal (DyadicCouponLabel depth) (selectedLabelCount depth))
    (x : ℕ→Fin (2^depth)) (t : ℕ) :
    Proposal (DyadicCouponLabel depth) (selectedLabelCount depth) :=
  if ht : t<T then M ⟨t,ht⟩ (partialRequestPrefix ⟨t,ht⟩ x)
  else pointMassProposal _ (by simp [selectedLabelCount]) (rootSignedCoupon depth true)

theorem proposalFromMarginals_prefix {T depth : ℕ}
    (M : Fin T→CouponPrefix T depth→Proposal (DyadicCouponLabel depth) (selectedLabelCount depth))
    (x y : ℕ→Fin (2^depth)) (t : ℕ) (h : ∀ j≤t, x j=y j) :
    issued (show 0<selectedLabelCount depth by simp [selectedLabelCount])
      (proposalFromMarginals M x) t =
      issued (show 0<selectedLabelCount depth by simp [selectedLabelCount])
      (proposalFromMarginals M y) t := by
  apply issued_causal
  intro j hj
  by_cases ht : j<T
  · simp only [proposalFromMarginals,dif_pos ht]
    rw [partialRequestPrefix_eq _ x y (fun k hk=>h k (hk.trans hj))]
  · simp [proposalFromMarginals,ht]

def pureRequestFromMarginals {T depth : ℕ}
    (M : Fin T→CouponPrefix T depth→Proposal (DyadicCouponLabel depth) (selectedLabelCount depth))
    (P : List (Fin (2^depth))) (x : Fin (2^depth)) : DyadicCouponLabel depth :=
  issued (show 0<selectedLabelCount depth by simp [selectedLabelCount])
    (proposalFromMarginals M (fun j=>((P++[x])[j]?).getD x)) P.length

theorem pureRequestFromMarginals_legal {T depth : ℕ}
    (M : Fin T→CouponPrefix T depth→Proposal (DyadicCouponLabel depth) (selectedLabelCount depth))
    (hM : ∀ t h i, 0<(M t h).prob i → decoratedPrefixLegal t h i)
    (P : List (Fin (2^depth))) (x : Fin (2^depth)) (hP : P.length < T) :
    (pureRequestFromMarginals M P x).2.1=dyadicCell (pureRequestFromMarginals M P x).1 x := by
  let data := fun j : ℕ=>((P++[x])[j]?).getD x
  let j := P.length
  let i := pureRequestFromMarginals M P x
  have hI := issued_supported (show 0<selectedLabelCount depth by simp [selectedLabelCount])
    (proposalFromMarginals M data) j
  change cutoff (selectedLabelCount depth) ≤ (proposalFromMarginals M data j).prob i at hI
  have hpos : 0<cutoff (selectedLabelCount depth) := by unfold cutoff selectedLabelCount; positivity
  change j<T at hP
  rw [proposalFromMarginals,dif_pos hP] at hI
  have hL := hM ⟨j,hP⟩ _ i (hpos.trans_le hI)
  unfold decoratedPrefixLegal at hL
  have hRead : (partialRequestPrefix ⟨j,hP⟩ data ⟨j,hP⟩).getD ⟨0,by positivity⟩=x := by
    simp [partialRequestPrefix,data,j,List.getElem?_append_right]
  rwa [hRead] at hL

end OneExponent
namespace OneExponent
open Finset Real

theorem actual_request_direction_suffix {T depth : ℕ} (x : DyadicRequests T depth)
    (i : DyadicCouponLabel depth) (a b : Fin T) (hab : a≤b) :
    requestSurvival x a i → requestSurvival x b i := by
  intro ha j hj
  exact ha j (hab.trans_lt hj)

theorem actual_request_either_suffix {T depth : ℕ} (x : DyadicRequests T depth)
    (i : DyadicCouponLabel depth) (a b : Fin T) (hab : a≤b) :
    requestEitherSurvival x a i → requestEitherSurvival x b i :=
  fun h => h.elim (fun h'=>Or.inl (actual_request_direction_suffix x _ a b hab h'))
    (fun h'=>Or.inr (actual_request_direction_suffix x _ a b hab h'))

theorem rounded_own_suffix_count {I : Type} [Fintype I] [DecidableEq I]
    {D T : ℕ} (hD : 0<D) (z : ℕ→Proposal I D) (i : I)
    (P : ℕ→Prop) [DecidablePred P] (hP : ∀ j k, j≤k → k<T → P j → P k) :
    (∑ j∈range T, if P j then if issued hD z j=i then (1:ℝ) else 0 else 0) ≤
      4*(∑ j∈range T, if P j then (z j).prob i else 0)+log ((Fintype.card I:ℝ)*(T+1)) := by
  obtain ⟨k,hk,h⟩ := nat_predicate_bounded_suffix P T hP
  rw [sum_surviving_suffix P _ h,sum_surviving_suffix P _ h]
  exact rounded_interval hD z hk i

theorem rounded_opening_charge {I : Type} [Fintype I] [DecidableEq I]
    {D T : ℕ} (hD : 0<D) (z : ℕ→Proposal I D) (i : I)
    (P : ℕ→Prop) [DecidablePred P]
    {Γ w B : ℝ} (hw : 0<w) (hΓ : 0≤Γ) (hB : 0≤B)
    (hMax : ∀ j<T, P j → issued hD z j=i → (z j).prob i≤B) :
    (if ∃ j<T, P j ∧ issued hD z j=i then Γ/w else 0) ≤ (2*D*Γ)/w*B := by
  classical
  split
  · rename_i hh
    obtain ⟨t,ht,htP,hti⟩ := hh
    have hs := issued_supported hD z t
    rw [hti,cutoff] at hs
    have hwD : (0:ℝ)<2*D := by positivity
    have hQ := (div_le_iff₀ hwD).mp (hs.trans (hMax t ht htP hti))
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hw]
    nlinarith only [mul_le_mul_of_nonneg_left hQ hΓ]
  · positivity

def pureDirectionalCount {T depth : ℕ} (x : DyadicRequests T depth)
    (labels : Fin T→DyadicCouponLabel depth) (i : DyadicCouponLabel depth) : ℝ := by
  classical
  exact ∑ t, if requestSurvival x t i ∧ labels t=i then 1 else 0

def pureOpeningFlag {T depth : ℕ} (x : DyadicRequests T depth)
    (labels : Fin T→DyadicCouponLabel depth) (i : DyadicCouponLabel depth) : ℝ := by
  classical
  exact if ∃ t, requestEitherSurvival x t i ∧ labels t=i then 1 else 0

def pureRequestCharge {T depth : ℕ} (Γ : ℝ) (x : DyadicRequests T depth)
    (labels : Fin T→DyadicCouponLabel depth) : ℝ :=
  ∑ i, (transferWidth i.1.val*pureDirectionalCount x labels i +
    Γ/(transferWidth i.1.val)*pureOpeningFlag x labels i)

/-- The pure request strategy may face different terminal survival tests for
drift and opening. The drift still uses its own sign; the larger opening
event is paid by the independent max coupon. -/
theorem pure_coupon_rounding_actual {T depth D : ℕ} (hD : 0<D)
    (z : ℕ→Proposal (DyadicCouponLabel depth) D) (x : DyadicRequests T depth)
    {Γ : ℝ} (hΓ : 0≤Γ)
    (hLegal : ∀ t : Fin T, requestCellAt x t (issued hD z t.val)) :
    pureRequestCharge Γ x (fun t=>issued hD z t.val) ≤
      4*fractionalCouponCharge (2*D*Γ) x (fun t i=>(z t.val).prob i) +
      log ((Fintype.card (DyadicCouponLabel depth):ℝ)*(T+1)) *
        ∑ i : DyadicCouponLabel depth, transferWidth i.1.val := by
  classical
  let m := fun (t : Fin T) i => (z t.val).prob i
  let label := fun t : Fin T => issued hD z t.val
  have hs (i : DyadicCouponLabel depth) :
      pureDirectionalCount x label i ≤
        4*(∑ t : Fin T, if requestSurvival x t i then m t i else 0) +
        log ((Fintype.card (DyadicCouponLabel depth):ℝ)*(T+1)) := by
    let P := fun j => ∃ hj : j<T, requestSurvival x ⟨j,hj⟩ i
    have hP (a b : ℕ) (hab : a≤b) (hb : b<T) (ha : P a) : P b := by
      obtain ⟨ha,hS⟩ := ha
      exact ⟨hb,actual_request_direction_suffix x i ⟨a,ha⟩ ⟨b,hb⟩ hab hS⟩
    have h := rounded_own_suffix_count hD z i P hP
    rw [← Fin.sum_univ_eq_sum_range (fun t=>if P t then if issued hD z t=i then (1:ℝ) else 0 else 0) T,
      ← Fin.sum_univ_eq_sum_range (fun t=>if P t then (z t).prob i else 0) T] at h
    have hEq (t : Fin T) : P t.val ↔ requestSurvival x t i :=
      ⟨fun h=>by obtain ⟨hh,he⟩ := h; exact he,fun h=>⟨t.isLt,h⟩⟩
    simpa [pureDirectionalCount,label,m,hEq,ite_and] using h
  have ho (i : DyadicCouponLabel depth) :
      Γ/(transferWidth i.1.val)*pureOpeningFlag x label i ≤
        (2*D*Γ)/(transferWidth i.1.val)*couponMaxMass x m i := by
    let P := fun j => ∃ hj : j<T, requestEitherSurvival x ⟨j,hj⟩ i
    have hMax (j : ℕ) (hj : j<T) (hp : P j) (hi : issued hD z j=i) :
        (z j).prob i≤couponMaxMass x m i := by
      obtain ⟨hj',hP⟩ := hp
      have hL := hLegal ⟨j,hj⟩
      change requestCellAt x ⟨j,hj⟩ (issued hD z j) at hL
      rw [hi] at hL
      have hh := couponMaxMass_ge x m i ⟨j,hj⟩
      simpa [validCouponMass,hL,hP,m] using hh
    have h := rounded_opening_charge hD z i P (transferWidth_pos i.1.val) hΓ
      (couponMaxMass_nonneg x m i) hMax
    have hEq : (∃ j<T, P j ∧ issued hD z j=i) ↔
        ∃ t : Fin T, requestEitherSurvival x t i ∧ label t=i := by
      constructor
      · rintro ⟨j,hj,⟨hj',hp⟩,hi⟩
        exact ⟨⟨j,hj⟩,hp,hi⟩
      · rintro ⟨t,ht,hi⟩
        exact ⟨t.val,t.isLt,⟨t.isLt,ht⟩,hi⟩
    simpa [pureOpeningFlag, hEq,mul_ite] using h
  have h0 (i : DyadicCouponLabel depth) :=
    mul_le_mul_of_nonneg_left (hs i) (transferWidth_pos i.1.val).le
  have hSum := sum_le_sum (s:=(univ : Finset (DyadicCouponLabel depth))) (fun i _=>add_le_add (h0 i) (ho i))
  unfold pureRequestCharge fractionalCouponCharge fractionalSurvivalCharge
  simp only [m] at hSum
  apply hSum.trans
  have hBase :
      (∑ i : DyadicCouponLabel depth, transferWidth i.1.val*
        (∑ t : Fin T, if requestSurvival x t i then (z t.val).prob i else 0)) =
      ∑ t : Fin T, ∑ i : DyadicCouponLabel depth,
        (z t.val).prob i*(if requestSurvival x t i then transferWidth i.1.val else 0) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro i _
    by_cases h : requestSurvival x t i <;> simp [h,mul_comm]
  let F := ∑ t : Fin T, ∑ i : DyadicCouponLabel depth, m t i *
        (if requestSurvival x t i then transferWidth i.1.val else 0)
  let K := ∑ i : DyadicCouponLabel depth, (2*D*Γ)/(transferWidth i.1.val)*couponMaxMass x m i
  let L := log ((Fintype.card (DyadicCouponLabel depth):ℝ)*(T+1))
  let W := ∑ i : DyadicCouponLabel depth, transferWidth i.1.val
  have hCharge : (∑ i : DyadicCouponLabel depth, (transferWidth i.1.val *
      (4*(∑ t : Fin T, if requestSurvival x t i then m t i else 0)+L) +
        (2*D*Γ)/(transferWidth i.1.val)*couponMaxMass x m i)) = 4*F+L*W+K := by
    simp only [mul_add,sum_add_distrib,show ∀ x y : ℝ, x*(4*y)=4*(x*y) by intro x y; ring,
      ← mul_sum,← sum_mul,hBase]
    rw [hBase]
    change 4*F+W*L+K=4*F+L*W+K
    ring
  change _ ≤ 4*(F+K)+L*W
  rw [hCharge]
  have hCost : 0≤K :=
    sum_nonneg (fun i _=>mul_nonneg (div_nonneg (by positivity) (transferWidth_pos _).le) (couponMaxMass_nonneg x m i))
  linarith
end OneExponent
namespace OneExponent
open Finset Real

def actualForecastMask {depth : ℕ} (a : ForecastAction (DyadicCouponLabel depth))
    (i : DyadicCouponLabel depth) (d : Bool) (b : Bool) : ℝ := by
  classical
  exact if a=.remove i (!d) then 0 else forecastActualIncrement a i d b

def actualForecastCharge {depth : ℕ} (a : ForecastAction (DyadicCouponLabel depth))
    (i : DyadicCouponLabel depth) (d : Bool) : ℝ := by
  classical
  exact if a=.place i ∧ d=i.2.2 then 3*transferWidth i.1.val else 0

theorem actual_masked_action_exp {Y : Type} [Fintype Y] {depth : ℕ}
    (μ : Law Y) (bits : Y→Bool) (e : Price) (balance : DyadicCouponLabel depth→ℝ)
    (a : ForecastAction (DyadicCouponLabel depth)) (i : DyadicCouponLabel depth) (d : Bool)
    (hMean : μ.ev (fun y=>bitValue (bits y))=e.val)
    (hLegal : ∀ j, a=.place j → j.2.1=dyadicCell j.1 (finestRequest depth e))
    (hSafe : ∀ j b, a=.remove j b → forecastRemovalEligible gridForecastPrice
      (fun l=>transferWidth l.1.val) balance e j b) :
    μ.ev (fun y=>exp (transferWidth i.1.val*(actualForecastMask a i d (bits y) -
      actualForecastCharge a i d))) ≤ 1 := by
  classical
  cases a with
  | place j =>
    by_cases he : j=i
    · subst j
      simpa [actualForecastMask,actualForecastCharge,forecastActualIncrement,ForecastAction.label]
        using actual_placement_exponential μ bits e i d hMean (hLegal i rfl)
    · simp [actualForecastMask,actualForecastCharge,forecastActualIncrement,ForecastAction.label,he,ev_const]
  | remove j q =>
    by_cases he : j=i
    · subst j
      cases d <;> cases q
      · simpa [actualForecastMask,actualForecastCharge,forecastActualIncrement,ForecastAction.label]
          using actual_removal_exponential μ bits e gridForecastPrice (fun l=>transferWidth l.1.val)
            balance i false (transferWidth_pos _).le (grid_price_width_le_one _) hMean (hSafe i false rfl)
      · simp [actualForecastMask,actualForecastCharge,forecastActualIncrement,ForecastAction.label,ev_const]
      · simp [actualForecastMask,actualForecastCharge,forecastActualIncrement,ForecastAction.label,ev_const]
      · simpa [actualForecastMask,actualForecastCharge,forecastActualIncrement,ForecastAction.label]
          using actual_removal_exponential μ bits e gridForecastPrice (fun l=>transferWidth l.1.val)
            balance i true (transferWidth_pos _).le (grid_price_width_le_one _) hMean (hSafe i true rfl)
    · simp [actualForecastMask,actualForecastCharge,forecastActualIncrement,ForecastAction.label,he,ev_const]

def forecastHistorySurvives {depth : ℕ} (T : ℕ) (e : ℕ→Price)
    (A : ℕ→ForecastAction (DyadicCouponLabel depth)) (i : DyadicCouponLabel depth)
    (d : Bool) (t : ℕ) : Prop :=
  ∀ j, t < j → j < T → (∃ q, A j=.place q) →
    let k := (dyadicCell i.1 (finestRequest depth (e j))).val
    if d then (i.2.1.val:ℤ) - 3  ≤  (k:ℤ) else (k:ℤ)  ≤  (i.2.1.val:ℤ)+3

theorem forecast_terminal_survival_of_active {depth T : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bits : ℕ→Bool) (t : ℕ) (ht : t < T)
    (i : DyadicCouponLabel depth) (d : Bool)
    (h : ∀ j, t < j → j < T → 1 < forecastBalance d (dyadicForecastTrace place e bits j) i) :
    forecastHistorySurvives T e (dyadicForecastAct place e bits) i d t := by
  intro j hj hT hPl
  exact forecast_postcross_placements_survive (fun j : Fin T=>e j.val)
    (fun j : Fin T=>dyadicForecastAct place e bits j.val)
    (fun j : Fin T=>dyadicForecastTrace place e bits j.val) place (fun _=>rfl) i d
    ⟨t,ht⟩ (fun a ha=>h a.val ha a.isLt) ⟨j,hT⟩ hj hPl

def forecastTraceDriftCount {depth : ℕ} (T : ℕ) (e : ℕ→Price)
    (A : ℕ→ForecastAction (DyadicCouponLabel depth)) (i : DyadicCouponLabel depth) : ℝ := by
  classical
  exact ∑ j∈range T, if A j=.place i ∧ forecastHistorySurvives T e A i i.2.2 j then 1 else 0

def forecastTraceOpening {depth : ℕ} (T : ℕ) (e : ℕ→Price)
    (A : ℕ→ForecastAction (DyadicCouponLabel depth)) (i : DyadicCouponLabel depth) : ℝ := by
  classical
  exact if ∃ t < T, A t=.place i ∧ ∃ d, forecastHistorySurvives T e A i d t then 1 else 0

theorem forecast_terminal_charge_real {depth T : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bits : ℕ→Bool) (i : DyadicCouponLabel depth) (q : ℝ) (hq : 0 ≤ q)
    (hDef : ∀ d a, a ≤ T →
      ∑ j∈Ico a T, transferWidth i.1.val*
        (actualForecastMask (dyadicForecastAct place e bits j) i d (bits j) -
          actualForecastCharge (dyadicForecastAct place e bits j) i d) ≤ q) :
    |(dyadicForecastTrace place e bits T).balance i|  ≤
      2 + 3*transferWidth i.1.val*forecastTraceDriftCount T e (dyadicForecastAct place e bits) i +
      q/transferWidth i.1.val*forecastTraceOpening T e (dyadicForecastAct place e bits) i := by
  classical
  let weight := transferWidth i.1.val
  have hw : 0 < weight := transferWidth_pos _
  let A := dyadicForecastAct place e bits
  let b := (dyadicForecastTrace place e bits T).balance i
  let d := decide (0 ≤ b)
  let B := fun j=>forecastBalance d (dyadicForecastTrace place e bits j) i
  let X := fun j=>forecastActualIncrement (A j) i d (bits j)
  let Rem := fun j=>forecastIsRemoval (A j) i
  let Opp := fun j=>A j=.remove i (!d)
  let Plc := fun j=>A j=.place i ∧ d=i.2.2
  let Surv := fun j=>A j=.place i ∧ forecastHistorySurvives T e A i i.2.2 j
  have hAbs : B T=|b| := by
    by_cases h : 0 ≤ b
    · simp [B,forecastBalance,signedScalar,d,h,abs_of_nonneg,b]
    · simp [B,forecastBalance,signedScalar,d,h,abs_of_neg (lt_of_not_ge h),b]
  have hRem (t : ℕ) (ht : Rem t) : 1 < |B t| := by
    obtain ⟨sg,hs⟩ := ht
    have hR := dyadicForecastTrace_removal_guard place e bits i sg t hs
    cases hs' : sg <;> cases hd' : d <;>
      simp [hs',hd',B,forecastBalance,signedScalar,abs_neg] at hR ⊢ <;>
      (first | exact hR.trans_le (le_abs_self _) | exact hR.trans_le (neg_le_abs _))
  have hOpp (t : ℕ) (ht : Opp t) : B t < -1 := by
    have hR := dyadicForecastTrace_removal_guard place e bits i (!d) t ht
    cases hd : d <;> simp [B,hd,forecastBalance,signedScalar] at hR ⊢ <;> linarith
  have hShort : B 0 ≤ 1 := by cases hd : d <;> simp [B,hd,forecastBalance,signedScalar,dyadicForecastTrace]
  have hInt (a : ℕ) (ha : a ≤ T) :
      (∑ j∈Ico a T, if Opp j then 0 else X j)  ≤
      (∑ j∈Ico a T, if Plc j then 3*weight else 0)+q/weight := by
    have h := hDef d a ha
    have hx (j : ℕ) : actualForecastMask (A j) i d (bits j)=if Opp j then 0 else X j := rfl
    have hc (j : ℕ) : actualForecastCharge (A j) i d=if Plc j then 3*weight else 0 := rfl
    change (∑ j∈Ico a T, weight*(actualForecastMask (A j) i d (bits j)-actualForecastCharge (A j) i d))≤q at h
    simp_rw [hx,hc,mul_sub,sum_sub_distrib,← mul_sum] at h
    apply (mul_le_mul_left hw).mp
    have he : weight*(q/weight)=q := by field_simp [hw.ne']
    linarith only [h,he]
  have hBound := terminal_stretch_charge B X Rem Opp Plc Surv weight (q/weight) hw.le (div_nonneg hq hw.le)
    hShort (fun t _=>dyadicForecastTrace_step_signed place e bits i d t)
    (fun t _=>(le_abs_self _).trans (forecastActualIncrement_abs _ _ _ _)) hRem hOpp
    (fun k hk _ hactive j hkj hjt hp=>by
      have hS := forecast_terminal_survival_of_active place e bits j hjt i d
        (fun h hjh hh=>hactive h (hkj.trans hjh) hh.le)
      exact ⟨hp.1,hp.2 ▸ hS⟩) hInt
  have hCost : (∑ j∈range T, if Surv j then 3*weight else 0)=
      3*weight*forecastTraceDriftCount T e A i := by
    unfold forecastTraceDriftCount
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : Surv j <;> simp [Surv] at h <;> simp [Surv,h]
  change |b|  ≤  _
  by_cases hActive : 1 < |b|
  · obtain ⟨k,hk,hPl,hAll⟩ := dyadicForecastTrace_terminal_opening (T:=T) place e bits i d (by change 1<B T; rw [hAbs]; exact hActive)
    have hOpen : forecastTraceOpening T e A i=1 := if_pos ⟨k,hk,hPl,d,
      forecast_terminal_survival_of_active place e bits k hk i d (fun j hj hT=>hAll j hj hT.le)⟩
    rw [← hAbs,hOpen,mul_one,← hCost]
    exact hBound
  · apply (not_lt.mp hActive).trans
    have h1 : 0 ≤ forecastTraceDriftCount T e A i := sum_nonneg (fun j _=>by split <;> norm_num)
    have h2 : 0 ≤ forecastTraceOpening T e A i := by unfold forecastTraceOpening; split <;> norm_num
    change 1 ≤ 2+3*weight*forecastTraceDriftCount T e A i + q/weight*forecastTraceOpening T e A i
    nlinarith [mul_nonneg (by positivity : 0 ≤ 3*weight) h1,mul_nonneg (div_nonneg hq hw.le) h2]

end OneExponent
namespace OneExponent
open Finset

def completeNode {T : ℕ} (x : Node T) : BinarySequence T := fun j =>
  if h : j.val < x.1.val then x.2 ⟨j.val,h⟩ else false

def naturalBits {T : ℕ} (y : BinarySequence T) (j : ℕ) : Bool :=
  if h : j < T then y ⟨j,h⟩ else false

def dyadicReplyMean {T depth : ℕ}
    (μ : Law (Reply (toPrices T (@gridForecastPrice depth))))
    (f : Node T→DyadicCouponLabel depth) (y : BinarySequence T) (j : ℕ) : Price :=
  if h : j < T then dictionaryPriorMean gridForecastPrice μ f ⟨j,h⟩ (entry y ⟨j,h⟩) else halfPrice

theorem naturalBits_agree_before_node {T : ℕ} (y : BinarySequence T) (t : Fin T) (j : ℕ)
    (hj : j < t.val) :
    naturalBits (completeNode (entry y t)) j=naturalBits y j := by
  have hT := hj.trans t.isLt
  simp [naturalBits,completeNode,entry,hT,hj]

theorem dyadicReplyMean_prefix_plans {T depth : ℕ}
    (μ : Law (Reply (toPrices T (@gridForecastPrice depth))))
    (f g : Node T→DyadicCouponLabel depth) (y : BinarySequence T) (j : ℕ)
    (h : ∀ x : Node T, x.1.val < j → g x=f x) :
    dyadicReplyMean μ f y j=dyadicReplyMean μ g y j := by
  by_cases hj : j < T
  · unfold dyadicReplyMean
    rw [dif_pos hj,dif_pos hj,dictionaryPriorMean_prefix gridForecastPrice μ f g ⟨j,hj⟩ h]
  · simp [dyadicReplyMean,hj]

theorem dyadicReplyMean_prefix_outcomes {T depth : ℕ}
    (μ : Law (Reply (toPrices T (@gridForecastPrice depth))))
    (f : Node T→DyadicCouponLabel depth) (x y : BinarySequence T) (j : ℕ)
    (h : ∀ k < j, naturalBits x k=naturalBits y k) :
    dyadicReplyMean μ f x j=dyadicReplyMean μ f y j := by
  by_cases hj : j < T
  · unfold dyadicReplyMean
    rw [dif_pos hj,dif_pos hj]
    congr 1
    apply prefix_entry
    intro k hk
    exact (by simpa [naturalBits,dif_pos k.isLt] using h k.val hk)
  · simp [dyadicReplyMean,hj]

theorem dyadicForecastTrace_prefix {depth : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e e' : ℕ→Price) (bits bits' : ℕ→Bool) (t : ℕ)
    (he : ∀ j < t, e j=e' j) (hb : ∀ j < t, bits j=bits' j) :
    dyadicForecastTrace place e bits t=dyadicForecastTrace place e' bits' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [dyadicForecastTrace]
    rw [ih (fun j hj=>he j (hj.trans (Nat.lt_succ_self _)))
      (fun j hj=>hb j (hj.trans (Nat.lt_succ_self _))),he t (Nat.lt_succ_self _),hb t (Nat.lt_succ_self _)]

theorem dyadicReplyTrace_implements {T depth : ℕ}
    (μ : Law (Reply (toPrices T (@gridForecastPrice depth))))
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth) :
    ∃ f : Node T→DyadicCouponLabel depth, ∀ (y : BinarySequence T) (t : Fin T),
      f (entry y t)=(dyadicForecastAct place (dyadicReplyMean μ f y) (naturalBits y) t.val).label := by
  let choice := fun (x : Node T) (g : Node T→DyadicCouponLabel depth) (e : Price) =>
    (forecastAction gridForecastPrice (fun i : DyadicCouponLabel depth=>transferWidth i.1.val)
      place (finestRequest depth)
      (dyadicForecastTrace place (dyadicReplyMean μ g (completeNode x)) (naturalBits (completeNode x)) x.1.val) e).label
  have hc (x : Node T) (f g : Node T→DyadicCouponLabel depth)
      (h : ∀ y : Node T, y.1 < x.1 → g y=f y) (e : Price) :
      choice x g e=choice x f e := by
    unfold choice
    rw [dyadicForecastTrace_prefix place _ _ _ _ x.1.val
      (fun j hj=>(dyadicReplyMean_prefix_plans μ f g _ j (fun k hk=>h k (hk.trans hj))).symm)
      (fun _ _=>rfl)]
  obtain ⟨f,hf⟩ := dictionary_prior_causal_plan gridForecastPrice μ choice hc
  refine ⟨f,fun y t=>?_⟩
  rw [hf (entry y t)]
  unfold choice dyadicForecastAct
  have hTrace := dyadicForecastTrace_prefix place (dyadicReplyMean μ f (completeNode (entry y t)))
    (dyadicReplyMean μ f y) (naturalBits (completeNode (entry y t))) (naturalBits y) t.val
    (fun j hj=>dyadicReplyMean_prefix_outcomes μ f _ _ j
      (fun k hk=>naturalBits_agree_before_node y t k (hk.trans hj)))
    (naturalBits_agree_before_node y t)
  change (forecastAction gridForecastPrice _ place (finestRequest depth) _ (dictionaryPriorMean gridForecastPrice μ f t (entry y t))).label =
    (forecastAction gridForecastPrice _ place (finestRequest depth) _ (dyadicReplyMean μ f y t.val)).label
  simp only [entry] at hTrace ⊢
  rw [hTrace]
  simp [dyadicReplyMean,dif_pos t.isLt,entry]

theorem conditionalMean_eq_history_fiber {Y H : Type} [Fintype Y] [DecidableEq H]
    (μ : Law Y) (obs : Y→H) (bit : Y→Bool) (e : H)
    (hp : 0 < historyFiberMass μ obs e) :
    (conditionalMean μ obs bit e).val =
      (historyFiberLaw μ obs e hp).ev (fun y=>bitValue (bit y)) := by
  unfold conditionalMean wetMass cellMass
  dsimp only
  unfold Law.ev
  simp only [historyFiberLaw,ite_mul,zero_mul,div_mul_eq_mul_div,← sum_filter,← sum_div,historyFiberMass]

end OneExponent

namespace OneExponent
open Finset Real

def dyadicReplyHistory {T : ℕ} (y : BinarySequence T) (t : ℕ) :
    Fin T→Option Bool := fun j=>if j.val < t then some (y j) else none

theorem dyadicReplyHistory_eq_prefix {T : ℕ} (x y : BinarySequence T) (t : ℕ)
    (h : dyadicReplyHistory x t=dyadicReplyHistory y t) :
    ∀ j < t, naturalBits x j=naturalBits y j := by
  intro j hj
  by_cases hT : j < T
  · simpa [naturalBits,dyadicReplyHistory,hT,hj] using congrFun h (⟨j,hT⟩ : Fin T)
  · simp [naturalBits,hT]

theorem dyadicReplyHistory_fiber {T : ℕ} (x y : BinarySequence T) (t : Fin T) :
    dyadicReplyHistory x t.val=dyadicReplyHistory y t.val ↔ entry x t=entry y t := by
  constructor
  · intro h
    exact prefix_entry (fun k hk=>by
      simpa [naturalBits,k.isLt] using dyadicReplyHistory_eq_prefix x y t.val h k.val hk)
  · intro h
    funext j
    by_cases hj : j.val < t.val
    · have h' : (entry x t).2 ⟨j.val,hj⟩=(entry y t).2 ⟨j.val,hj⟩ := by
        have he : (entry x t).2 = (entry y t).2 :=
          eq_of_heq (Sigma.ext_iff.mp h).2
        exact congrFun he ⟨j.val,hj⟩
      simpa [dyadicReplyHistory,hj,entry] using h'
    · simp [dyadicReplyHistory,hj]

theorem dyadicForecastTrace_requestLength_le {depth : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bits : ℕ→Bool) (j : ℕ) :
    (dyadicForecastTrace place e bits j).requests.length ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [dyadicForecastTrace,ForecastBook.step]
    generalize hh : forecastAction gridForecastPrice (fun l : DyadicCouponLabel depth=>transferWidth l.1.val)
      place (finestRequest depth) (dyadicForecastTrace place e bits j) (e j)=a
    cases a <;> (simp_all <;> omega)

def dyadicReplyDeficit {T depth : ℕ}
    (μ : Law (Reply (toPrices T (@gridForecastPrice depth))))
    (f : Node T→DyadicCouponLabel depth)
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (i : DyadicCouponLabel depth) (d : Bool) (t : ℕ) (y : Reply (toPrices T (@gridForecastPrice depth))) : ℝ :=
  if t < T then
    let y' := y.val f
    let a := dyadicForecastAct place (dyadicReplyMean μ f y') (naturalBits y') t
    transferWidth i.1.val*(actualForecastMask a i d (naturalBits y' t)-actualForecastCharge a i d)
  else 0

theorem dyadicReplyDeficit_tail {T depth : ℕ}
    (μ : Law (Reply (toPrices T (@gridForecastPrice depth))))
    (f : Node T→DyadicCouponLabel depth)
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (hPlace : ∀ P x, P.length < T → (place P x).2.1=dyadicCell (place P x).1 x)
    (i : DyadicCouponLabel depth) (d : Bool) (lo hi : ℕ) (q : ℝ) :
    μ.ev (fun y=>if q ≤ ∑ j∈Ico lo hi,dyadicReplyDeficit μ f place i d j y then (1:ℝ) else 0) ≤ exp (-q) := by
  classical
  let Hist := fun t (y : Reply (toPrices T (@gridForecastPrice depth)))=>dyadicReplyHistory (y.val f) t
  let X := dyadicReplyDeficit μ f place i d
  apply finite_interval_tail_from_conditionals μ Hist X lo hi q
  · intro t x y hx j hj
    have he := dyadicReplyHistory_eq_prefix (x.val f) (y.val f) t hx
    have hm (k : ℕ) (hk : k ≤ j) :
        dyadicReplyMean μ f (x.val f) k=dyadicReplyMean μ f (y.val f) k :=
      dyadicReplyMean_prefix_outcomes μ f _ _ k (fun i hi=>he i ((hi.trans_le hk).trans hj))
    have hB := dyadicForecastTrace_prefix place _ _ (naturalBits (x.val f)) (naturalBits (y.val f)) j
      (fun k hk=>hm k hk.le) (fun k hk=>he k (hk.trans hj))
    unfold X dyadicReplyDeficit
    by_cases hjT : j < T
    · rw [if_pos hjT,if_pos hjT]
      dsimp only
      unfold dyadicForecastAct
      rw [hB,hm j le_rfl,he j hj]
    · simp [hjT]
  · intro t k hp
    by_cases ht : t < T
    · let j : Fin T := ⟨t,ht⟩
      let ν := historyFiberLaw μ (Hist t) k hp
      obtain ⟨y,hy,hk⟩ := historyFiber_positive_witness μ (Hist t) k hp
      let e := dyadicReplyMean μ f (y.val f) t
      let B := dyadicForecastTrace place (dyadicReplyMean μ f (y.val f)) (naturalBits (y.val f)) t
      let A := dyadicForecastAct place (dyadicReplyMean μ f (y.val f)) (naturalBits (y.val f)) t
      have hLegal (i : DyadicCouponLabel depth) (hA : A=.place i) :
          i.2.1=dyadicCell i.1 (finestRequest depth e) := by
        have hChoice := (forecastAction_place_no_removal gridForecastPrice (fun i : DyadicCouponLabel depth=>transferWidth i.1.val)
          place (finestRequest depth) B e i hA).1
        rw [hChoice]
        exact hPlace B.requests _ ((dyadicForecastTrace_requestLength_le place _ _ _).trans_lt ht)
      have hSafe (i : DyadicCouponLabel depth) (b : Bool) (hA : A=.remove i b) :=
        forecastAction_removal_safe gridForecastPrice (fun i : DyadicCouponLabel depth=>transferWidth i.1.val)
          place (finestRequest depth) B e i b hA
      have hFib (z : Reply (toPrices T (@gridForecastPrice depth))) :
        Hist t z=k ↔ entry (z.val f) j=entry (y.val f) j := by
        rw [← hk]
        exact dyadicReplyHistory_fiber (z.val f) (y.val f) j
      have hE : 0 < historyFiberMass μ (fun z=>entry (z.val f) j) (entry (y.val f) j) :=
        (historyFiberMass_eq_of_fibers μ (Hist t) _ k _ hFib) ▸ hp
      have hν : ν=historyFiberLaw μ (fun z=>entry (z.val f) j) (entry (y.val f) j) hE :=
        historyFiberLaw_eq_of_same_fiber μ (Hist t) _ k _ hp hE hFib
      have hMean : ν.ev (fun z=>bitValue (naturalBits (z.val f) t))=e.val := by
        rw [hν,show e=dictionaryPriorMean gridForecastPrice μ f j (entry (y.val f) j) from dif_pos ht]
        unfold dictionaryPriorMean
        rw [conditionalMean_eq_history_fiber μ (fun z=>entry (z.val f) j) _ _ hE]
        congr 1
        funext z
        exact congrArg bitValue (dif_pos ht)
      have hh := actual_masked_action_exp ν (fun z=>naturalBits (z.val f) t) e B.balance A i d
        hMean hLegal hSafe
      refine (le_of_eq ?_).trans hh
      apply finite_ev_congr_support ν
      intro z hz
      have hzy := (historyFiber_positive_imp μ (Hist t) k hp z hz).2.trans hk.symm
      have he := dyadicReplyHistory_eq_prefix (z.val f) (y.val f) t hzy
      have hM := dyadicReplyMean_prefix_outcomes μ f (z.val f) (y.val f) t he
      have hB := dyadicForecastTrace_prefix place _ _ (naturalBits (z.val f)) (naturalBits (y.val f)) t
        (fun j hj=>dyadicReplyMean_prefix_outcomes μ f _ _ j (fun a ha=>he a (ha.trans hj)))
        he
      simp only [X,dyadicReplyDeficit,if_pos ht]
      unfold dyadicForecastAct A
      rw [hM,hB]
      rfl
    · simp only [X,dyadicReplyDeficit,if_neg ht,exp_zero,ev_const,le_refl]

end OneExponent
namespace OneExponent
open Finset

theorem listPrefix_option_eq {I : Type} {xs ys : List I} (h : xs <+: ys) (i : ℕ) (hi : i<xs.length) :
    ys[i]?=xs[i]? := by
  obtain ⟨z,rfl⟩ := h
  exact List.getElem?_append_left hi

theorem dyadicForecastTrace_requests_succ {depth : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bits : ℕ→Bool) (t : ℕ) :
    (dyadicForecastTrace place e bits (t+1)).requests =
      match dyadicForecastAct place e bits t with
      | .place _ => (dyadicForecastTrace place e bits t).requests++[finestRequest depth (e t)]
      | .remove _ _ => (dyadicForecastTrace place e bits t).requests := by
  simp only [dyadicForecastTrace,ForecastBook.step,dyadicForecastAct]
  generalize h : forecastAction gridForecastPrice (fun i : DyadicCouponLabel depth=>transferWidth i.1.val)
    place (finestRequest depth) (dyadicForecastTrace place e bits t) (e t)=a
  cases a <;> rfl

theorem dyadicForecastTrace_requests_prefix {depth : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bits : ℕ→Bool) (a b : ℕ) (ha : a≤b) :
    (dyadicForecastTrace place e bits a).requests <+: (dyadicForecastTrace place e bits b).requests := by
  induction b generalizing a with
  | zero =>
    have ha0 : a=0 := by omega
    rw [ha0]
  | succ b ih =>
    by_cases h : a=b+1
    · simp [h]
    · have hlt : a≤b := by omega
      apply (ih a hlt).trans
      rw [dyadicForecastTrace_requests_succ]
      generalize dyadicForecastAct place e bits b=A
      cases A
      · exact ⟨[finestRequest depth (e b)],rfl⟩
      · exact ⟨[],by simp⟩

theorem dyadicForecastTrace_slot_count_mono {depth : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bits : ℕ→Bool) :
    Monotone (fun t=>(dyadicForecastTrace place e bits t).requests.length) :=
  fun a b h=>(dyadicForecastTrace_requests_prefix place e bits a b h).length_le

theorem dyadicForecastTrace_placement_slot {depth T : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bits : ℕ→Bool) (j : ℕ) (hj : j<T)
    (i : DyadicCouponLabel depth) (hA : dyadicForecastAct place e bits j=.place i) :
    let tape := (dyadicForecastTrace place e bits T).requests
    let k := (dyadicForecastTrace place e bits j).requests.length
    k<tape.length ∧ tape[k]?=some (finestRequest depth (e j)) := by
  intro tape k
  have h := dyadicForecastTrace_requests_prefix place e bits (j+1) T (Nat.succ_le_iff.mpr hj)
  rw [dyadicForecastTrace_requests_succ,hA] at h
  have hlt : k < ((dyadicForecastTrace place e bits j).requests++[finestRequest depth (e j)]).length := by
    simp [k]
  exact ⟨hlt.trans_le h.length_le,
    (listPrefix_option_eq h k hlt).trans (by simp [k,List.getElem?_append_right])⟩

theorem dyadicForecastTrace_slot_hit {depth : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bits : ℕ→Bool) (T k : ℕ)
    (hk : k < (dyadicForecastTrace place e bits T).requests.length) :
    ∃ j<T, (dyadicForecastTrace place e bits j).requests.length=k ∧
      ∃ i, dyadicForecastAct place e bits j=.place i := by
  induction T with
  | zero => change k<0 at hk; omega
  | succ T ih =>
    rw [dyadicForecastTrace_requests_succ] at hk
    cases hh : dyadicForecastAct place e bits T with
    | place i =>
      rw [hh] at hk
      by_cases h : k<(dyadicForecastTrace place e bits T).requests.length
      · obtain ⟨j,hj,hLen,i,hA⟩ := ih h
        exact ⟨j,hj.trans (Nat.lt_succ_self _),hLen,i,hA⟩
      · have h' : (dyadicForecastTrace place e bits T).requests.length=k := by
          simp only [List.length_append,List.length_singleton] at hk
          omega
        exact ⟨T,Nat.lt_succ_self _,h',i,hh⟩
    | remove i d =>
      rw [hh] at hk
      obtain ⟨j,hj,hLen,k,hA⟩ := ih hk
      exact ⟨j,hj.trans (Nat.lt_succ_self _),hLen,k,hA⟩

def paddedForecastTape {depth : ℕ} (P : List (Fin (2^depth))) (k : ℕ) : Fin (2^depth) :=
  P[k]?.getD ((P[P.length-1]?).getD ⟨0,by positivity⟩)

theorem paddedForecastTape_has_index {depth : ℕ} (P : List (Fin (2^depth))) (k : ℕ)
    (i : Fin (2^depth)) (h : P[k]?=some i) : paddedForecastTape P k=i := by
  simp [paddedForecastTape,h]

theorem paddedForecastTape_past_end {depth : ℕ} (P : List (Fin (2^depth))) (k : ℕ)
    (hk : P.length≤k) :
    paddedForecastTape P k=paddedForecastTape P (P.length-1) := by
  unfold paddedForecastTape
  rw [List.getElem?_eq_none (by omega)]
  cases h : P[P.length-1]? <;> rfl

theorem pureForecastTape_label_eq {T depth : ℕ}
    (M : Fin T→CouponPrefix T depth→Proposal (DyadicCouponLabel depth) (selectedLabelCount depth))
    (e : ℕ→Price) (bits : ℕ→Bool) (j : ℕ) (hj : j<T)
    (i : DyadicCouponLabel depth) (hA : dyadicForecastAct (pureRequestFromMarginals M) e bits j=.place i) :
    let P := (dyadicForecastTrace (pureRequestFromMarginals M) e bits T).requests
    let k := (dyadicForecastTrace (pureRequestFromMarginals M) e bits j).requests.length
    i=issued (show 0<selectedLabelCount depth by simp [selectedLabelCount])
      (proposalFromMarginals M (paddedForecastTape P)) k := by
  intro P k
  let old := (dyadicForecastTrace (pureRequestFromMarginals M) e bits j).requests
  let x := finestRequest depth (e j)
  have hPlace := (forecastAction_place_no_removal gridForecastPrice
      (fun i : DyadicCouponLabel depth=>transferWidth i.1.val) (pureRequestFromMarginals M)
      (finestRequest depth) (dyadicForecastTrace (pureRequestFromMarginals M) e bits j) (e j) i hA).1
  rw [hPlace]
  have hPrefix := dyadicForecastTrace_requests_prefix (pureRequestFromMarginals M) e bits (j+1) T
    (Nat.succ_le_iff.mpr hj)
  rw [dyadicForecastTrace_requests_succ,hA] at hPrefix
  change old++[x]<+:P at hPrefix
  unfold pureRequestFromMarginals
  apply proposalFromMarginals_prefix M _ _ k
  intro t ht
  have ht' : t<(old++[x]).length := by simp [old,k]; omega
  have H := listPrefix_option_eq hPrefix t ht'
  unfold paddedForecastTape
  rcases H' : (old++[x])[t]? with (_|v)
  · have hb := List.getElem?_eq_getElem ht'
    simp [H'] at hb
  · change ((old++[x])[t]?).getD x = (P[t]?).getD _
    rw [H,H']
    rfl

end OneExponent

namespace OneExponent
open Finset

theorem pureForecastTape_survival {depth T : ℕ}
    (place : List (Fin (2^depth))→Fin (2^depth)→DyadicCouponLabel depth)
    (e : ℕ→Price) (bits : ℕ→Bool) (j : ℕ) (hj : j<T)
    (i : DyadicCouponLabel depth) (d : Bool)
    (hA : dyadicForecastAct place e bits j=.place i)
    (hCell : i.2.1=dyadicCell i.1 (finestRequest depth (e j)))
    (hS : forecastHistorySurvives T e (dyadicForecastAct place e bits) i d j) :
    let P := (dyadicForecastTrace place e bits T).requests
    let k := (dyadicForecastTrace place e bits j).requests.length
    ∀ (hk : k<T), requestSurvival (fun t : Fin T=>paddedForecastTape P t.val) ⟨k,hk⟩
      ⟨i.1,i.2.1,d⟩ := by
  intro P k hk t ht
  have hkt : k<t.val := ht
  have hSlot := dyadicForecastTrace_placement_slot place e bits j hj i hA
  change k<P.length ∧ P[k]?=some (finestRequest depth (e j)) at hSlot
  let target := fun m : ℕ => if d then (i.2.1.val:ℤ)-3 ≤
      ((dyadicCell i.1 (paddedForecastTape P m)).val:ℤ)
    else ((dyadicCell i.1 (paddedForecastTape P m)).val:ℤ) ≤ i.2.1.val+3
  change target t.val
  have sameSlot : target k := by
    unfold target
    rw [paddedForecastTape_has_index P k _ hSlot.2,← hCell]
    cases d <;> simp
  have later (m : ℕ) (hkm : k<m) (hm : m<P.length) : target m := by
    obtain ⟨u,hu,hSlot',i',hAct⟩ := dyadicForecastTrace_slot_hit place e bits T m hm
    have hBefore : j<u := by
      by_contra! h
      have hh := dyadicForecastTrace_slot_count_mono place e bits h
      change (dyadicForecastTrace place e bits u).requests.length≤k at hh
      omega
    have huTape := (dyadicForecastTrace_placement_slot place e bits u hu i' hAct).2
    rw [hSlot'] at huTape
    unfold target
    rw [paddedForecastTape_has_index P m _ huTape]
    exact hS u hBefore hu ⟨i',hAct⟩
  by_cases htP : t.val<P.length
  · exact later t.val hkt htP
  · have hEq := paddedForecastTape_past_end P t.val (not_lt.mp htP)
    by_cases hLast : k=P.length-1
    · simpa only [target,hEq,← hLast] using sameSlot
    · have hK : k<P.length-1 := by omega
      have hMid : P.length-1<P.length := by omega
      simpa only [target,hEq] using later (P.length-1) hK hMid

/-- Requests occur only on placement, so each realized placement maps to
a distinct tape index and the terminal survival test is unchanged by
padding with the final request. -/
theorem forecastTrace_charges_in_pure_tape {T depth : ℕ}
    (M : Fin T→CouponPrefix T depth→Proposal (DyadicCouponLabel depth) (selectedLabelCount depth))
    (hM : ∀ t h i, 0<(M t h).prob i → decoratedPrefixLegal t h i)
    (e : ℕ→Price) (bits : ℕ→Bool) (i : DyadicCouponLabel depth) :
    let place := pureRequestFromMarginals M
    let P := (dyadicForecastTrace place e bits T).requests
    let z := proposalFromMarginals M (paddedForecastTape P)
    let index := fun t : Fin T=>issued (show 0<selectedLabelCount depth by simp [selectedLabelCount]) z t.val
    let x := fun t : Fin T=>paddedForecastTape P t.val
    (forecastTraceDriftCount T e (dyadicForecastAct place e bits) i ≤ pureDirectionalCount x index i) ∧
    (forecastTraceOpening T e (dyadicForecastAct place e bits) i ≤ pureOpeningFlag x index i) := by
  classical
  intro place P z index x
  let A := dyadicForecastAct place e bits
  let slot := fun j=>(dyadicForecastTrace place e bits j).requests.length
  have hCell (j : ℕ) (hj : j<T) (hA : A j=.place i) :
      i.2.1=dyadicCell i.1 (finestRequest depth (e j)) := by
    let B := dyadicForecastTrace place e bits j
    have h' := (forecastAction_place_no_removal gridForecastPrice (fun l : DyadicCouponLabel depth=>transferWidth l.1.val)
      place (finestRequest depth) B (e j) i hA).1
    rw [h']
    exact pureRequestFromMarginals_legal M hM _ _ ((dyadicForecastTrace_requestLength_le place _ _ _).trans_lt hj)
  have hSlot (j : ℕ) (hj : j<T) (hA : A j=.place i) :
      slot j<T := (dyadicForecastTrace_placement_slot place e bits j hj i hA).1.trans_le
        (dyadicForecastTrace_requestLength_le place e bits T)
  have hEq (j : ℕ) (hj : j<T) (hA : A j=.place i) :
      index ⟨slot j,hSlot j hj hA⟩=i := (pureForecastTape_label_eq M e bits j hj i hA).symm
  have hLt (j k : ℕ) (hjk : j<k) (hA : A j=.place i) : slot j<slot k := by
    have h := dyadicForecastTrace_slot_count_mono place e bits hjk
    change slot (j+1)≤slot k at h
    have he : slot (j+1)=slot j+1 := by
      unfold slot
      rw [dyadicForecastTrace_requests_succ]
      change dyadicForecastAct place e bits j=.place i at hA
      rw [hA]
      simp
    omega
  constructor
  · let S := (range T).filter (fun j=>A j=.place i ∧ forecastHistorySurvives T e A i i.2.2 j)
    let G := univ.filter (fun t : Fin T=>requestSurvival x t i ∧ index t=i)
    have hS : forecastTraceDriftCount T e A i=(S.card:ℝ) := by
      unfold forecastTraceDriftCount
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hG : pureDirectionalCount x index i=(G.card:ℝ) := by
      unfold pureDirectionalCount
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hS,hG]
    apply Nat.cast_le.mpr
    let F := fun j : (↑S : Type) =>
      let h := mem_filter.mp j.property
      let hj := mem_range.mp h.1
      let t : Fin T := ⟨slot j.val,hSlot j.val hj h.2.1⟩
      (⟨t,mem_filter.mpr ⟨mem_univ _,by
        refine ⟨?_,hEq j.val hj h.2.1⟩
        have hh := pureForecastTape_survival place e bits j.val hj i i.2.2 h.2.1
          (hCell j.val hj h.2.1) h.2.2 (hSlot j.val hj h.2.1)
        cases i with | mk l p => cases p; exact hh⟩⟩ : (↑G : Type))
    have hInj : Function.Injective F := by
      intro j k he
      have He := congrArg (fun p : (↑G : Type)=>p.val.val) he
      change slot j.val=slot k.val at He
      have hA := (mem_filter.mp j.property).2.1
      have hB := (mem_filter.mp k.property).2.1
      have hLe : j.val≤k.val := by
        by_contra! h
        exact (ne_of_lt (hLt _ _ h hB)) He.symm
      have hGe : k.val≤j.val := by
        by_contra! h
        exact (ne_of_lt (hLt _ _ h hA)) He
      exact Subtype.ext (Nat.le_antisymm hLe hGe)
    simpa using Fintype.card_le_of_injective F hInj
  · change (if ∃ t<T, A t=.place i ∧ ∃ d, forecastHistorySurvives T e A i d t
      then (1:ℝ) else 0) ≤ (if ∃ t, requestEitherSurvival x t i ∧ index t=i then 1 else 0)
    by_cases h : ∃ t<T, A t=.place i ∧ ∃ d, forecastHistorySurvives T e A i d t
    · obtain ⟨j,hj,hA,d,hS⟩ := h
      have he : ∃ t, requestEitherSurvival x t i ∧ index t=i := by
        let k : Fin T := ⟨slot j,hSlot j hj hA⟩
        refine ⟨k,?_,hEq j hj hA⟩
        have hs := pureForecastTape_survival place e bits j hj i d hA (hCell j hj hA) hS (hSlot j hj hA)
        cases d
        · exact Or.inr hs
        · exact Or.inl hs
      rw [if_pos (show ∃ t<T, A t=.place i ∧ ∃ d, forecastHistorySurvives T e A i d t from ⟨j,hj,hA,d,hS⟩),if_pos he]
    · simp only [if_neg h]
      split <;> norm_num

end OneExponent
namespace OneExponent
open Finset Real

theorem dyadicLabel_card (depth : ℕ) :
    Fintype.card (DyadicCouponLabel depth) = 2*(2^(depth+1)-1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rw [Fin.sum_univ_eq_sum_range (fun j=>2^j*2),← sum_mul, mul_comm]
  congr 1
  induction depth with
  | zero => decide
  | succ d ih =>
    rw [show d+1+1=d+1+1 from rfl,sum_range_succ,ih,pow_succ' (2:ℕ) (d+1)]
    have h : 0 < (2:ℕ)^(d+1) := by positivity
    omega

theorem dyadicLabel_card_le_pow (depth : ℕ) :
    (Fintype.card (DyadicCouponLabel depth):ℝ) ≤ 4*(2:ℝ)^depth := by
  rw [dyadicLabel_card]
  exact_mod_cast (show 2*(2^(depth+1)-1) ≤ 4*2^depth from by rw [pow_succ]; omega)

theorem dyadicLabel_card_pos (depth : ℕ) : 0 < Fintype.card (DyadicCouponLabel depth) :=
  Fintype.card_pos_iff.mpr ⟨rootSignedCoupon depth true⟩

def forecastUnionThreshold (T depth : ℕ) : ℝ :=
  log (2*(Fintype.card (DyadicCouponLabel depth):ℝ)*T*(T+1))

theorem forecastUnionThreshold_scales {T : ℕ} (hT : 1≤T) :
    0<forecastUnionThreshold T (requestDepth T) ∧
    forecastUnionThreshold T (requestDepth T) ≤ 8*L T ∧
    log ((Fintype.card (DyadicCouponLabel (requestDepth T)):ℝ)*(T+1))≤6*L T ∧
    (Fintype.card (DyadicCouponLabel (requestDepth T)):ℝ)≤8*(T:ℝ)^(1/2:ℝ) := by
  let d := requestDepth T
  let M := (Fintype.card (DyadicCouponLabel d):ℝ)
  have hT₀ : 0 < (T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have ht : (1:ℝ)≤T := by exact_mod_cast hT
  have hm : 1≤M := by
    change (1:ℝ)≤(Fintype.card (DyadicCouponLabel d):ℝ)
    exact_mod_cast (Nat.succ_le_iff.mpr (dyadicLabel_card_pos d))
  have hM : M≤8*Real.sqrt T := by
    have h1 := dyadicLabel_card_le_pow d
    have h2 := mul_le_mul_of_nonneg_left (requestDepth_scales hT).2.1 (by norm_num : (0:ℝ)≤4)
    linarith
  have hMT : M≤8*T := hM.trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_left hT₀.le).mpr (by nlinarith)) (by norm_num))
  have hLlog : log T ≤ L T := by
    have hZ : Real.logb 2 T ≤ (⌈Real.logb 2 T⌉₊:ℝ) := Nat.le_ceil _
    have hLp : 0 < log 2 := (log_pos_iff (by norm_num : (0:ℝ)≤2)).2 (by norm_num)
    have hL1 : log 2≤1 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans_eq (by norm_num)
    unfold L
    change log T/log 2 ≤ (⌈logb 2 (T:ℝ)⌉₊:ℝ) at hZ
    rw [div_le_iff₀ hLp] at hZ
    nlinarith [mul_le_mul_of_nonneg_left hL1 (by positivity : 0≤(⌈Real.logb 2 T⌉₊:ℝ))]
  have hP : 0<2*M*T*(T+1) := by positivity
  have ht1 : (T:ℝ)+1≤2*T := by linarith
  have hm0 : 0≤M := zero_le_one.trans hm
  have hug : 2*M*(T:ℝ)*(T+1)≤32*(T:ℝ)^3 := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMT (by norm_num : (0:ℝ)≤2)) hT₀.le) (by positivity : 0≤(T:ℝ)+1)
    have h₂ := mul_le_mul_of_nonneg_left ht1 (by positivity : 0≤2*(8*(T:ℝ))*(T:ℝ))
    nlinarith only [h₁,h₂]
  have hug' : M*((T:ℝ)+1) ≤ 16*(T:ℝ)^2 := by
    have h := mul_le_mul hMT ht1 (by positivity : 0≤(T:ℝ)+1) (by positivity : 0≤8*(T:ℝ))
    nlinarith only [h]
  change 0<log (2*M*T*(T+1)) ∧ log (2*M*T*(T+1))≤8*L T ∧
    log (M*(T+1))≤6*L T ∧ M≤8*(T:ℝ)^(1/2:ℝ)
  have hBig : 1<2*M*(T:ℝ)*(T+1) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2)) ht zero_le_one (by positivity : 0≤2*M)
    have h2 := mul_le_mul h (show (1:ℝ)≤(T:ℝ)+1 by linarith) zero_le_one
      (by positivity : 0≤2*M*(T:ℝ))
    linarith
  refine ⟨log_pos hBig,?_,?_,?_⟩
  · apply (log_le_log hP hug).trans
    rw [log_mul (by norm_num : (32:ℝ)≠0) (by positivity),log_pow]
    have h32 : log 32 ≤ 5 := by
      rw [show (32:ℝ)=(2:ℝ)^5 by norm_num,log_pow]
      norm_num
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
    linarith [L_one T]
  · apply (log_le_log (by positivity : 0<M*(T+1)) hug').trans
    rw [log_mul (by norm_num : (16:ℝ)≠0) (by positivity),log_pow]
    have h16 : log 16 ≤ 4 := by
      rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,log_pow]
      norm_num
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
    linarith [L_one T]
  · simpa [sqrt_eq_rpow] using hM

end OneExponent
namespace OneExponent
open Finset Real

theorem trace_loss_at_most_horizon {T : ℕ} (y : BinarySequence T) (p : PriceSequence T) :
    calibrationError y p ≤ T := by
  classical
  have h := label_dictionary_loss_le p (id : Fin T→Fin T) y
  apply h.trans
  calc
    _ ≤ ∑ _ : Fin T, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      unfold labelBucket
      rw [sum_filter,sum_eq_single i]
      · simpa [forecastSigned,if_true] using forecastSigned_abs_le_one true (p i) (y i)
      · intro j _ hj; simp [id,hj]
      · simp
    _ = _ := by simp

theorem pureRequest_tape_case_charge {T depth : ℕ}
    (M : Fin T→CouponPrefix T depth→Proposal (DyadicCouponLabel depth) (selectedLabelCount depth))
    (hM : ∀ t h i, 0<(M t h).prob i → decoratedPrefixLegal t h i)
    (e : ℕ→Price) (bits : ℕ→Bool) (Γ : ℝ) (hΓ : 0≤Γ) (B : ℝ)
    (hFrac : ∀ x : DyadicRequests T depth,
      fractionalCouponCharge (2*selectedLabelCount depth*Γ) x
        (fun t i=>(M t (rawRequestPrefix t x)).prob i) ≤ B) :
    let place := pureRequestFromMarginals M
    let P := (dyadicForecastTrace place e bits T).requests
    let z := proposalFromMarginals M (paddedForecastTape P)
    let labels := fun t : Fin T => issued (show 0<selectedLabelCount depth by simp [selectedLabelCount]) z t.val
    let x := fun t : Fin T=>paddedForecastTape P t.val
    pureRequestCharge Γ x labels ≤ 4*B +
      log ((Fintype.card (DyadicCouponLabel depth):ℝ)*(T+1)) *
      ∑ i : DyadicCouponLabel depth, transferWidth i.1.val := by
  classical
  intro place P z labels x
  let D := selectedLabelCount depth
  have hD : 0<D := by simp [D,selectedLabelCount]
  have hLegal (t : Fin T) : requestCellAt x t (issued hD z t.val) := by
    let i := issued hD z t.val
    have h := issued_supported hD z t.val
    have hProp : z t.val=M t (rawRequestPrefix t x) := by
      unfold z proposalFromMarginals
      rw [dif_pos t.isLt]
      rfl
    rw [hProp] at h
    have hPos : 0<cutoff D := by unfold cutoff; positivity
    have hL := hM t (rawRequestPrefix t x) i (hPos.trans_le h)
    simpa [decoratedPrefixLegal,requestCellAt,rawRequestPrefix] using hL
  have h := pure_coupon_rounding_actual hD z x hΓ hLegal
  refine h.trans ?_
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hProp (t : Fin T) : z t.val=M t (rawRequestPrefix t x) := by
    unfold z proposalFromMarginals
    rw [dif_pos t.isLt]
    rfl
  simp_rw [hProp]
  exact hFrac x

theorem actual_reply_expected_from_fractional {T depth : ℕ} (hT : 1≤T)
    (M : Fin T→CouponPrefix T depth→Proposal (DyadicCouponLabel depth) (selectedLabelCount depth))
    (hM : ∀ t h i, 0<(M t h).prob i → decoratedPrefixLegal t h i)
    {B : ℝ} (hB : 0≤B) (q : ℝ) (hq : 0≤q)
    (hExp : (2*(Fintype.card (DyadicCouponLabel depth):ℝ)*(T+1))*exp (-q) ≤ 1/(T:ℝ))
    (hFrac : ∀ x : DyadicRequests T depth,
      fractionalCouponCharge (2*selectedLabelCount depth*q) x
        (fun t i=>(M t (rawRequestPrefix t x)).prob i) ≤ B)
    (μ : Law (Reply (toPrices T (@gridForecastPrice depth)))) :
    ∃ f : Node T→DyadicCouponLabel depth,
      μ.ev (against (toPrices T gridForecastPrice) f) ≤
       2*(Fintype.card (DyadicCouponLabel depth):ℝ) +
       3*(4*B+log ((Fintype.card (DyadicCouponLabel depth):ℝ)*(T+1)) *
        ∑ i : DyadicCouponLabel depth,transferWidth i.1.val) + 1 := by
  classical
  let I := DyadicCouponLabel depth
  let place := pureRequestFromMarginals M
  have hPlace (P : List (Fin (2^depth))) (x : Fin (2^depth)) (hP : P.length<T) :
      (place P x).2.1=dyadicCell (place P x).1 x := pureRequestFromMarginals_legal M hM P x hP
  obtain ⟨f,hf⟩ := dyadicReplyTrace_implements μ place
  refine ⟨f, ?_⟩
  let X := dyadicReplyDeficit μ f place
  let Y := Reply (toPrices T (@gridForecastPrice depth))
  let BadCell := fun (e : Fin (T+1)×I×Bool) (y : Y) =>
    q≤∑ j∈Ico e.1.val T,X e.2.1 e.2.2 j y
  let Bad := fun y : Y => ∃ e, BadCell e y
  have hTail := finite_bad_union_probability μ BadCell (exp (-q))
    (fun e => dyadicReplyDeficit_tail μ f place hPlace e.2.1 e.2.2 e.1.val T q)
  have hProb : μ.ev (fun y=>if Bad y then (1:ℝ) else 0)≤1/(T:ℝ) := by
    apply hTail.trans
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat]
    have H : (((T:ℝ)+1)*(Fintype.card I*2))*exp (-q) =
        (2*(Fintype.card I:ℝ)*(T+1))*exp (-q) := by ring
    rw [H]
    exact hExp
  let W := ∑ i : I, transferWidth i.1.val
  let qLog := log ((Fintype.card I:ℝ)*(T+1))
  let overhead := 4*B+qLog*W
  let result := 2*(Fintype.card I:ℝ)+3*overhead
  have hLog : 0≤qLog := by
    unfold qLog
    have hI : (1:ℝ)≤Fintype.card I := by exact_mod_cast (Nat.succ_le_iff.mpr (dyadicLabel_card_pos depth))
    apply log_nonneg
    have hT' : (1:ℝ)≤(T:ℝ)+1 := by linarith [show (0:ℝ)≤T by positivity]
    exact one_le_mul_of_one_le_of_one_le hI hT'
  have hW : 0≤W := sum_nonneg (fun i _=>(transferWidth_pos i.1.val).le)
  have hRes : 0≤result := by unfold result overhead; positivity
  have hGood (y : Y) (hGood : ¬Bad y) : against (toPrices T gridForecastPrice) f y≤result := by
    let bits := naturalBits (y.val f)
    let e := dyadicReplyMean μ f (y.val f)
    let A := dyadicForecastAct place e bits
    let P := (dyadicForecastTrace place e bits T).requests
    let z := proposalFromMarginals M (paddedForecastTape P)
    let labels := fun t : Fin T=>issued (show 0<selectedLabelCount depth by simp [selectedLabelCount]) z t.val
    let x := fun t : Fin T=>paddedForecastTape P t.val
    have hLoss : against (toPrices T gridForecastPrice) f y ≤
        ∑ i : I, |(dyadicForecastTrace place e bits T).balance i| := by
      have h' := label_dictionary_loss_le gridForecastPrice (fun t : Fin T=>(A t.val).label) (y.val f)
      have hP : path (toPrices T gridForecastPrice f) (y.val f) =
        gridForecastPrice ∘ (fun t : Fin T=>(A t.val).label) := by
        funext t
        change gridForecastPrice (f (entry (y.val f) t))=gridForecastPrice (A t.val).label
        exact congrArg gridForecastPrice (hf (y.val f) t)
      unfold against loss
      rw [hP]
      refine h'.trans_eq ?_
      apply sum_congr rfl
      intro i _
      have hB := dyadicForecastTrace_bucket_balance (T:=T) place e bits i
      have hBits : (fun t : Fin T=>bits t.val)=y.val f := by
        funext t
        exact dif_pos t.isLt
      rw [hBits] at hB
      rw [← hB]
    have hAll (i : I) : |(dyadicForecastTrace place e bits T).balance i| ≤
        2+3*(transferWidth i.1.val*pureDirectionalCount x labels i+
          q/(transferWidth i.1.val)*pureOpeningFlag x labels i) := by
      have hDef (d : Bool) (a : ℕ) (ha : a≤T) :
          ∑ j∈Ico a T, transferWidth i.1.val *
            (actualForecastMask (A j) i d (bits j)-actualForecastCharge (A j) i d)≤q := by
        let cell : Fin (T+1)×I×Bool := (⟨a,Nat.lt_succ_of_le ha⟩,i,d)
        have hL : ¬BadCell cell y := fun h=>hGood ⟨cell,h⟩
        have hG : (∑ j∈Ico a T, X i d j y) ≤ q := (lt_of_not_ge hL).le
        convert hG using 1
        apply sum_congr rfl
        intro j hj
        unfold X dyadicReplyDeficit
        rw [if_pos (mem_Ico.mp hj).2]
      have hT := forecast_terminal_charge_real place e bits i q hq hDef
      have hC := forecastTrace_charges_in_pure_tape M hM e bits i
      change forecastTraceDriftCount T e A i ≤ pureDirectionalCount x labels i ∧
        forecastTraceOpening T e A i ≤ pureOpeningFlag x labels i at hC
      have h1 := mul_le_mul_of_nonneg_left hC.1 (mul_nonneg (by norm_num : 0≤(3:ℝ)) (transferWidth_pos i.1.val).le)
      have h2 := mul_le_mul_of_nonneg_left hC.2 (div_nonneg hq (transferWidth_pos i.1.val).le)
      have h3 : 0≤q/(transferWidth i.1.val)*pureOpeningFlag x labels i := by
        apply mul_nonneg (div_nonneg hq (transferWidth_pos _).le)
        unfold pureOpeningFlag
        split <;> norm_num
      linarith [hT]
    have hSum := sum_le_sum (s:=(univ : Finset I)) (fun i _=>hAll i)
    have hU : pureRequestCharge q x labels≤overhead := pureRequest_tape_case_charge M hM e bits q hq B hFrac
    apply hLoss.trans (hSum.trans _)
    have hEq : (∑ i : I, (2+3*(transferWidth i.1.val*pureDirectionalCount x labels i+
          q/(transferWidth i.1.val)*pureOpeningFlag x labels i))) =
        2*(Fintype.card I:ℝ)+3*pureRequestCharge q x labels := by
      unfold pureRequestCharge
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
      ring
    rw [hEq]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ)≤3)) _
  have hBound (y : Y) : against (toPrices T gridForecastPrice) f y≤T :=
    trace_loss_at_most_horizon (y.val f) (path (toPrices T gridForecastPrice f) (y.val f))
  have ht' : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  have hExpect := bounded_cost_from_high_probability μ (against (toPrices T gridForecastPrice) f) Bad
    result T (1/(T:ℝ)) hRes ht'.le hBound hGood hProb
  have hOne : (T:ℝ)*(1/(T:ℝ))=1 := by field_simp [ht'.ne']
  rw [hOne] at hExpect
  exact hExpect

end OneExponent
namespace OneExponent
open Finset Filter Real

/-- Appendix B: the exact pressure predicate implies the stated upper bound
on the actual adaptive exact-price game. -/
theorem upper_transfer_from_pass {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : Pass s) :
    UpperBound s := by
  classical
  have hs0 : 0<s := lt_of_le_of_ne hs.1 (fun he=>no_pass_endpoint_zero (he ▸ hp))
  obtain ⟨C,hC,hBayes⟩ := coupon_bayes_sum_uniform hs0 hp
  have hK : 0<32*C := by positivity
  apply upper_bound_from_realized_coupon_charge (s:=s) (a:=64) (b:=500) (c:=12) (k:=32*C)
    hs.1 (by norm_num) (by norm_num) (by norm_num) hK
  filter_upwards [eventually_ge_atTop 1] with T hT
  let d := requestDepth T
  let N := (Fintype.card (DyadicCouponLabel d):ℝ)
  let q := forecastUnionThreshold T d
  let D := selectedLabelCount d
  let γ := 2*(D:ℝ)*q
  let B := γ+4*(T:ℝ)^(1/2:ℝ)+(T:ℝ)^g_of_s_real s*(C*γ*(L T)^(1+s))^(1/(2+s))+1
  have hT₀ : 0<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card (DyadicCouponLabel d):ℝ)
    exact_mod_cast dyadicLabel_card_pos d
  have hq := (forecastUnionThreshold_scales hT).1
  have hD : 0<D := by simp [D,selectedLabelCount]
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hB : 0≤B := by
    dsimp [B]
    exact add_nonneg
      (add_nonneg (add_nonneg hγ.le (mul_nonneg (by norm_num) (rpow_nonneg hT₀.le _)))
        (mul_nonneg (rpow_nonneg hT₀.le _) (rpow_nonneg
          (mul_nonneg (mul_nonneg hC.le hγ.le) (rpow_nonneg (L_pos T).le _)) _))) zero_le_one
  obtain ⟨M,hLegal,hFrac⟩ := bounded_fractional_request_from_bayes hs0 hC hBayes T hT hγ
  have hExp : (2*N*((T:ℝ)+1))*exp (-q)≤1/(T:ℝ) := by
    have hP : 0<2*N*(T:ℝ)*((T:ℝ)+1) := by positivity
    change _*exp (-log (2*N*(T:ℝ)*((T:ℝ)+1)))≤_
    rw [exp_neg,exp_log hP]
    apply le_of_eq
    field_simp [hN.ne',hT₀.ne']
    ring
  have hRaw := adaptive_minimax (toPrices T (@gridForecastPrice d))
    (fun μ=>actual_reply_expected_from_fractional hT M hLegal hB q hq.le hExp hFrac μ)
  change V T ≤ 2*N + 3*(4*B+log (N*((T:ℝ)+1))*
      ∑ i : DyadicCouponLabel d,transferWidth i.1.val)+1 at hRaw
  have hWeight : (∑ i : DyadicCouponLabel d,transferWidth i.1.val) ≤ 2*L T := by
    rw [sum_dyadic_label_widths]
    have h := (requestDepth_scales hT).2.2
    dsimp [d] at *
    push_cast at h
    linarith
  have hL := L_one T
  have hLog : 0≤log (N*((T:ℝ)+1)) := by
    apply log_nonneg
    have h₁ : (1:ℝ)≤N := by
      change (1:ℝ)≤(Fintype.card (DyadicCouponLabel d):ℝ)
      exact_mod_cast (Nat.succ_le_iff.mpr (dyadicLabel_card_pos d))
    have h₂ : (1:ℝ)≤(T:ℝ)+1 := by linarith
    exact one_le_mul_of_one_le_of_one_le h₁ h₂
  have hN' : N≤8*(T:ℝ)^(1/2:ℝ) := (forecastUnionThreshold_scales hT).2.2.2
  have hS : log (N*((T:ℝ)+1))*(∑ i : DyadicCouponLabel d,transferWidth i.1.val)≤12*(L T)^2 := by
    have h₂ := (forecastUnionThreshold_scales hT).2.2.1
    have h₁ := mul_le_mul h₂ hWeight (sum_nonneg (fun i _=>(transferWidth_pos i.1.val).le))
      (by linarith [L_pos T] : 0≤6*L T)
    nlinarith only [h₁]
  have hD' : (D:ℝ)≤2*L T := by
    unfold D selectedLabelCount
    have h := (requestDepth_scales hT).2.2
    dsimp [d] at *
    push_cast at h ⊢
    linarith
  have hγ32 : γ≤32*(L T)^2 := by
    have h := mul_le_mul hD' (forecastUnionThreshold_scales hT).2.1 hq.le (by linarith [L_pos T] : 0≤2*L T)
    dsimp [γ]
    nlinarith only [h]
  have hReplace :
      (T:ℝ)^g_of_s_real s*(C*γ*(L T)^(1+s))^(1/(2+s)) ≤
      (T:ℝ)^g_of_s_real s*(((32*C*(L T)^2)*(L T)^(1+s))^(1/(2+s))) := by
    apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hT₀.le _)
    apply rpow_le_rpow (mul_nonneg (mul_nonneg hC.le hγ.le) (rpow_nonneg (L_pos T).le _)) _ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_left hγ32 hC.le])
      (rpow_nonneg (L_pos T).le _)
  have hSquare : (1:ℝ)≤(L T)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (L_pos T).le]
  unfold B at hRaw
  linarith [hRaw,hN',hS,hγ32,hReplace,hSquare]

/-- A positive uniform pressure constant cannot weaken the hypothesis;
supermultiplicativity enters through the checked rate lemma. -/
theorem upper_transfer_from_constant_pressure {s C : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hC : 0<C) (h : ∀ n≥1, D s n ≤ C*(n:ℝ)^s) : UpperBound s :=
  upper_transfer_from_pass hs ((pass_iff_uniform_constant_pressure_pos hs.1).mpr ⟨C,hC,h⟩)

theorem upper_transfer_from_eventual_constant_pressure {s C : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hC : 0<C)
    (h : ∀ᶠ n : ℕ in atTop, D s n ≤ C*(n:ℝ)^s) : UpperBound s :=
  upper_transfer_from_pass hs (pass_of_eventual_constant_pressure hs.1 hC h)

end OneExponent
