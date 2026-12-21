import OneExponent.Interpolation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Nat.Log

/-! The logarithmic rate is a supremum and an actual limit. -/
noncomputable section
namespace OneExponent
open Filter Topology Real
variable {s t : ℝ} {m n : ℕ}

def rate (s : ℝ) (n : ℕ) := log (D s n) / log n
def d (s : ℝ) := ⨆ n : {k : ℕ // 2 ≤ k}, rate s n.val
instance alphabetNonempty : Nonempty {k : ℕ // 2 ≤ k} := ⟨⟨2, le_rfl⟩⟩

theorem alphabet_log_pos (hn : 2 ≤ n) : 0 < log n :=
  log_pos (by exact_mod_cast (show 1 < n from hn))

theorem D_pos (hs : 0 ≤ s) (hn : 1 ≤ n) : 0 < D s n :=
  zero_lt_one.trans_le (one_le_D (by linarith) hn)

theorem rate_bounds (hs : 0 ≤ s) (hn : 2 ≤ n) : 0 ≤ rate s n ∧ rate s n ≤ 1 := by
  have hl := alphabet_log_pos hn
  have h : 1 ≤ D s n := one_le_D (by linarith) (by omega)
  exact ⟨div_nonneg (log_nonneg h) hl.le, (div_le_one hl).mpr
    (log_le_log (zero_lt_one.trans_le h) (D_bound (by linarith) n))⟩

theorem rate_bdd (hs : 0 ≤ s) :
    BddAbove (Set.range (fun n : {k : ℕ // 2 ≤ k} => rate s n.val)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (rate_bounds hs n.property).2

theorem rate_le_d (hs : 0 ≤ s) (hn : 2 ≤ n) : rate s n ≤ d s :=
  le_ciSup (rate_bdd hs) ⟨n, hn⟩

theorem d_bounds (hs : 0 ≤ s) : 0 ≤ d s ∧ d s ≤ 1 :=
  ⟨(rate_bounds hs (le_refl 2)).1.trans (rate_le_d hs le_rfl),
    ciSup_le (fun n => (rate_bounds hs n.property).2)⟩

theorem D_power (hs : 0 ≤ s) (m k : ℕ) : (D s m)^k ≤ D s (m^k) := by
  have h : -1 ≤ s := by linarith
  induction k with
  | zero => simpa using (one_le_D h (le_refl 1))
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (D_nonneg h m)).trans (D_supermultiplicative h _ _)

theorem rate_power_lower (hs : 0 ≤ s) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    rate s m - log (D s m) / log n ≤ rate s n := by
  let k := Nat.log m n
  have hlog := alphabet_log_pos hn
  have hmp := alphabet_log_pos hm
  have hp := D_pos hs (show 1 ≤ m by omega)
  have hp' : -1 ≤ s := by linarith
  have hbase : (n : ℝ) ≤ (m:ℝ)^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (show 1 < m from hm) n).le
  have h₁ := log_le_log (by positivity) hbase
  rw [log_pow, Nat.cast_add, Nat.cast_one] at h₁
  have hd : (D s m)^k ≤ D s n := (D_power hs m k).trans
    (D_alphabet hp' (Nat.pow_log_le_self m (by omega)))
  have h₂ := log_le_log (pow_pos hp k) hd
  rw [log_pow] at h₂
  have hr : rate s m * log m = log (D s m) := div_mul_cancel₀ _ hmp.ne'
  have h₃ := mul_le_mul_of_nonneg_left h₁ (rate_bounds hs hm).1
  rw [← mul_assoc, mul_comm (rate s m) ((k:ℝ)+1), mul_assoc, hr] at h₃
  rw [sub_le_iff_le_add, show rate s n = log (D s n) / log n from rfl, ← add_div, le_div_iff₀ hlog]
  linarith

theorem log_nat_atTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem rate_limit (hs : 0 ≤ s) : Tendsto (rate s) atTop (𝓝 (d s)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨m, hm⟩ := (lt_ciSup_iff (rate_bdd hs)).mp hb
    have h : Tendsto (fun n : ℕ => log (D s m.val) / log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop log_nat_atTop
    filter_upwards [h.eventually (gt_mem_nhds (sub_pos.mpr hm)), eventually_ge_atTop 2] with n he hn
    exact (show b < rate s m.val - log (D s m.val) / log n by linarith).trans_le
      (rate_power_lower hs m.property hn)
  · intro b hb
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (rate_le_d hs hn).trans_lt hb

theorem d_antitone (hs : 0 ≤ s) (hst : s ≤ t) : d t ≤ d s := by
  apply ciSup_le
  intro n
  apply le_trans _ (rate_le_d hs n.property)
  exact div_le_div_of_nonneg_right (log_le_log (D_pos (hs.trans hst) (le_trans (by decide : 1 ≤ 2) n.property))
    (D_antitone (by linarith) hst _)) (alphabet_log_pos n.property).le

theorem rate_holder (hs : 0 ≤ s) (hst : s ≤ t) (hn : 2 ≤ n) :
    rate s n ≤ (t-s)/(1+t) + ((1+s)/(1+t))*rate t n := by
  have hn' : 1 ≤ n := by omega
  have hnp : (0:ℝ) < n := by exact_mod_cast hn'
  have ht := D_pos (hs.trans hst) hn'
  have h := log_le_log (D_pos hs hn') (D_holder hs hst hn')
  rw [log_mul (Real.rpow_pos_of_pos hnp _).ne' (Real.rpow_pos_of_pos ht _).ne',
    log_rpow hnp, log_rpow ht] at h
  unfold rate
  rw [div_le_iff₀ (alphabet_log_pos hn)]
  rw [add_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ (alphabet_log_pos hn).ne']
  exact h

theorem d_diff (hs : 0 ≤ s) (hst : s ≤ t) : d s ≤ t-s + d t := by
  have ht := hs.trans hst
  have hp : 0 < 1+t := by linarith
  apply ciSup_le
  intro n
  apply (rate_holder hs hst n.property).trans
  apply add_le_add
  · rw [div_le_iff₀ hp]
    nlinarith
  · have h : (1+s)/(1+t) ≤ 1 := (div_le_one hp).mpr (by linarith)
    exact (mul_le_of_le_one_left (rate_bounds ht n.property).1 h).trans (rate_le_d ht n.property)

theorem d_lipschitz : LipschitzOnWith 1 d (Set.Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (d_antitone hs h)), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [d_diff hs h]
  · rw [abs_of_nonpos (sub_nonpos.mpr (d_antitone ht h)), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [d_diff ht h]

theorem d_continuous : ContinuousOn d (Set.Ici 0) := d_lipschitz.continuousOn
end OneExponent
