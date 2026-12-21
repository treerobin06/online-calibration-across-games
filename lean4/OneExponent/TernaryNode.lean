import OneExponent.TernaryCurvature

/-! A ternary node uses pairs (total mass, plus mass). Its value does not
depend on a choice of pivot, even if two of the children are empty. -/
noncomputable section
namespace OneExponent
open Real

abbrev Mass := ℝ × ℝ
def Good (x : Mass) := 0 ≤ x.2 ∧ x.2 ≤ x.1
def PureMass (x : Mass) := x.2 = 0 ∨ x.2 = x.1
def Aligned (x y : Mass) := (x.2 = 0 ∧ y.2 = 0) ∨ (x.2 = x.1 ∧ y.2 = y.1)

def splitCharge (x y z : Mass) :=
  let T := x.1+y.1+z.1
  let A := x.2+y.2+z.2
  (x.1^2+y.1^2+z.1^2-T^2/3+(47/8)*A*(T-A) -
    6*(x.2*(x.1-x.2)+y.2*(y.1-y.2)+z.2*(z.1-z.2)))/T

def splitEnergy (x y z : Mass) := splitCharge x y z - 8192 * triEntropy x.1 y.1 z.1

variable {x y z a b c : Mass}

theorem good_total (hx : Good x) : 0 ≤ x.1 := hx.1.trans hx.2

theorem good_add (hx : Good x) (hy : Good y) : Good (x+y) :=
  ⟨add_nonneg hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem good_scale {w : ℝ} (hw : 0 ≤ w) (hx : Good x) : Good (w • x) :=
  ⟨mul_nonneg hw hx.1, mul_le_mul_of_nonneg_left hx.2 hw⟩

theorem splits_coherent (hx : Good x) (hy : Good y) (hz : Good z) :
    Coherent x.1 y.1 z.1 x.2 (y.2+z.2) :=
  ⟨good_total hx, good_total hy, good_total hz, hx.1, hx.2, add_nonneg hy.1 hz.1,
    add_le_add hy.2 hz.2⟩

theorem charge_pivot (x : Mass) (hy : PureMass y) (hz : PureMass z) :
    splitCharge x y z = charge x.1 y.1 z.1 x.2 (y.2+z.2) := by
  unfold splitCharge charge numerator
  dsimp only
  have h (t : Mass) (ht : PureMass t) : t.2*(t.1-t.2) = 0 := by
    rcases ht with h | h <;> simp [h]
  rw [h y hy, h z hz, add_zero, add_zero, add_assoc x.2, mul_assoc (6:ℝ) x.2]

theorem charge_swap (x y z : Mass) : splitCharge x y z = splitCharge y x z := by
  dsimp [splitCharge]
  congr 1 <;> ring

theorem charge_cycle (x y z : Mass) : splitCharge x y z = splitCharge z x y := by
  dsimp [splitCharge]
  congr 1 <;> ring

theorem energy_swap (x y z : Mass) : splitEnergy x y z = splitEnergy y x z := by
  unfold splitEnergy triEntropy
  rw [charge_swap, add_comm x.1 y.1]
  ring

theorem energy_cycle (x y z : Mass) : splitEnergy x y z = splitEnergy z x y := by
  unfold splitEnergy triEntropy
  rw [charge_cycle, show x.1+y.1+z.1 = z.1+x.1+y.1 by ring]
  ring

theorem aligned_pure (h : Aligned x y) : PureMass x ∧ PureMass y ∧ PureMass (x+y) := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> simp [PureMass,hx,hy]

theorem energy_aligned (hx : Good x) (hy : Good y) (hz : Good z)
    (ha : Good a) (hb : Good b) (hc : Good c) (h₁ : Aligned y b) (h₂ : Aligned z c) :
    splitEnergy (x+a) (y+b) (z+c) ≤ splitEnergy x y z + splitEnergy a b c := by
  obtain ⟨py,pb,pyb⟩ := aligned_pure h₁
  obtain ⟨pz,pc,pzc⟩ := aligned_pure h₂
  have hs : SameSides y.1 z.1 (y.2+z.2) b.1 c.1 (b.2+c.2) := by
    rcases h₁ with ⟨hy',hb'⟩ | ⟨hy',hb'⟩ <;>
      rcases h₂ with ⟨hz',hc'⟩ | ⟨hz',hc'⟩ <;> simp [SameSides,hy',hb',hz',hc']
  unfold splitEnergy
  rw [charge_pivot _ pyb pzc, charge_pivot _ py pz, charge_pivot _ pb pc]
  simp only [Prod.fst_add, Prod.snd_add, show y.2+b.2+(z.2+c.2) = y.2+z.2+(b.2+c.2) by ring]
  exact energy_add (splits_coherent hx hy hz) (splits_coherent ha hb hc) hs

theorem split_scale (x y z : Mass) (hx : Good x) (hy : Good y) (hz : Good z)
    {w : ℝ} (hw : 0 ≤ w) :
    splitEnergy (w • x) (w • y) (w • z) = w * splitEnergy x y z := by
  have he : splitCharge (w • x) (w • y) (w • z) = w * splitCharge x y z := by
    by_cases h : w = 0
    · simp [h, splitCharge]
    simp only [splitCharge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← mul_add w x.1 y.1, ← mul_add w _ z.1, ← mul_add w x.2 y.2, ← mul_add w _ z.2]
    rw [← mul_div_assoc w _ (x.1+y.1+z.1), ← mul_div_mul_left _ (x.1+y.1+z.1) h]
    congr 1
    ring
  unfold splitEnergy triEntropy
  have ht := good_total hx
  have hu := good_total hy
  have hv := good_total hz
  rw [he]
  simp only [Prod.smul_fst, smul_eq_mul, ← mul_add, massLog_scale ht hw, massLog_scale hu hw,
    massLog_scale hv hw, massLog_scale (add_nonneg (add_nonneg ht hu) hv) hw]
  ring

theorem split_insert (hx : Good x) (hy : Good y) (hz : Good z)
    (py : PureMass y) (pz : PureMass z) {m : ℝ} (hm : 0 ≤ m) :
    splitCharge x y z + m/24 ≤ splitCharge (x+(m,m/2)) y z := by
  rw [charge_pivot _ py pz, charge_pivot _ py pz]
  exact charge_insert (splits_coherent hx hy hz) hm

theorem split_terminal (hx : Good x) (hy : Good y) (hz : Good z)
    (py : PureMass y) (pz : PureMass z) :
    splitCharge x y z ≤ 4 * ((x.1+y.1+z.1)*log 3 - triEntropy x.1 y.1 z.1) + 6*(y.1+z.1) := by
  rw [charge_pivot _ py pz]
  exact charge_terminal (splits_coherent hx hy hz)

theorem split_pure (hx : Good x) (hy : Good y) (hz : Good z)
    (hs : (x.2 = 0 ∧ y.2 = 0 ∧ z.2 = 0) ∨ (x.2 = x.1 ∧ y.2 = y.1 ∧ z.2 = z.1)) :
    splitCharge x y z ≤ 4 * ((x.1+y.1+z.1)*log 3 - triEntropy x.1 y.1 z.1) := by
  have ht := good_total hx
  have hu := good_total hy
  have hv := good_total hz
  have he : splitCharge x y z =
      (x.1^2 + y.1^2 + z.1^2 - (x.1+y.1+z.1)^2/3)/(x.1+y.1+z.1) := by
    rcases hs with ⟨h,k,l⟩ | ⟨h,k,l⟩ <;> simp [splitCharge,h,k,l]
  rw [he]
  rcases (add_nonneg (add_nonneg ht hu) hv).eq_or_lt with h | h
  · have hx' : x.1 = 0 := by linarith
    have hy' : y.1 = 0 := by linarith
    have hz' : z.1 = 0 := by linarith
    simp [hx',hy',hz',triEntropy,massLog]
  rw [sub_div, div_right_comm _ (3:ℝ), sq (x.1+y.1+z.1), mul_div_cancel_right₀ _ h.ne',
    triEntropy_parts, add_div, add_div]
  linarith [entropy_uniform_gap ht h (by linarith), entropy_uniform_gap hu h (by linarith),
    entropy_uniform_gap hv h (by linarith)]
end OneExponent
