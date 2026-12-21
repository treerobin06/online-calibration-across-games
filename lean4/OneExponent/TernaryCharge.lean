import OneExponent.EntropyGap

/-! Local quadratic potential. A pivot child has mass t and plus mass p.
The other children have totals u,v with combined plus mass r. Their signs
are pure. The coefficient 47/8 is 6 minus a curvature allowance of 1/8. -/
noncomputable section
namespace OneExponent
open Real

def numerator (t u v p r : ℝ) :=
  t^2 + u^2 + v^2 - (t+u+v)^2/3 + (47/8)*(p+r)*(t+u+v-(p+r)) - 6*p*(t-p)
def charge (t u v p r : ℝ) := numerator t u v p r / (t+u+v)
def triEntropy (t u v : ℝ) :=
  massLog (t+u+v) - massLog t - massLog u - massLog v

def Coherent (t u v p r : ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ p ∧ p ≤ t ∧ 0 ≤ r ∧ r ≤ u+v

theorem triEntropy_parts (t u v : ℝ) :
    triEntropy t u v = childEntropy t (t+u+v) + childEntropy u (t+u+v) + childEntropy v (t+u+v) := by
  unfold triEntropy childEntropy massLog
  ring

variable {t u v p r m : ℝ}
theorem cross_bound (h : Coherent t u v p r) (ht : u+v ≤ t) :
    (p+r)*(t+u+v-(p+r)) - p*(t-p) ≤ t*(u+v) := by
  obtain ⟨_, hu, hv, hp, hp', hr, hr'⟩ := h
  rcases le_total (2*r) (u+v) with hs | hs
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hs), mul_nonneg hr (sub_nonneg.mpr ht)]
  · nlinarith [mul_nonneg hp (sub_nonneg.mpr hs), mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr ht),
      sq_nonneg (u+v-r)]

theorem charge_derivative_floor (h : Coherent t u v p r) :
    numerator t u v p r + (t+u+v)^2/24 ≤ (109/48*(t+u+v)-t)*(t+u+v) := by
  obtain ⟨ht, hu, hv, hp, hp', hr, hr'⟩ := h
  have he : 0 ≤ (p+r)*(t+u+v-(p+r)) := mul_nonneg (by linarith) (by linarith)
  unfold numerator
  rcases le_total t (u+v) with hs | hs
  · nlinarith [sq_nonneg (t+u+v-2*(p+r)), mul_nonneg hp (sub_nonneg.mpr hp'),
      mul_nonneg ht (sub_nonneg.mpr hs)]
  · have hc := cross_bound ⟨ht,hu,hv,hp,hp',hr,hr'⟩ hs
    nlinarith [sq_nonneg (8*(u+v)-3*(t+u+v))]

theorem charge_insert (h : Coherent t u v p r) (hm : 0 ≤ m) :
    charge t u v p r + m/24 ≤ charge (t+m) u v (p+m/2) r := by
  have h' := charge_derivative_floor h
  have he : numerator (t+m) u v (p+m/2) r = numerator t u v p r +
      (109/48*(t+u+v)-t)*m + (61/96)*m^2 := by unfold numerator; ring
  obtain ⟨ht,hu,hv,hp,hp',hr,hr'⟩ := h
  unfold charge
  rw [he, show t+m+u+v = t+u+v+m by ring]
  rcases (add_nonneg (add_nonneg ht hu) hv).eq_or_lt with hz | hz
  · have ht' : t = 0 := by linarith
    have hu' : u = 0 := by linarith
    have hv' : v = 0 := by linarith
    have hp₀ : p = 0 := by linarith
    have hr₀ : r = 0 := by linarith
    subst t u v p r
    rcases hm.eq_or_lt with hh | hh
    · simp [← hh]
    · simp only [numerator]
      field_simp
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  · rw [le_div_iff₀ (by linarith)]
    have hcancel := div_mul_cancel₀ (numerator t u v p r) hz.ne'
    have hbd : charge t u v p r + (t+u+v)/24 ≤ 109/48*(t+u+v)-t := by
      apply le_of_mul_le_mul_right _ hz
      unfold charge
      linarith
    unfold charge at hbd
    nlinarith [mul_le_mul_of_nonneg_right hbd hm]

theorem charge_terminal (h : Coherent t u v p r) :
    charge t u v p r ≤ 4 * ((t+u+v)*log 3 - triEntropy t u v) + 6*(u+v) := by
  obtain ⟨ht,hu,hv,hp,hp',hr,hr'⟩ := h
  rcases (add_nonneg (add_nonneg ht hu) hv).eq_or_lt with hz | hz
  · have ht' : t = 0 := by linarith
    have hu' : u = 0 := by linarith
    have hv' : v = 0 := by linarith
    simp [ht', hu', hv', charge, triEntropy, massLog]
  have he : (p+r)*(t+u+v-(p+r)) - p*(t-p) ≤ (t+u+v)*(u+v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hr'),
      mul_nonneg hp hr, mul_nonneg hr (sub_nonneg.mpr hr'), sq_nonneg (u+v-r)]
  have hnn : 0 ≤ (p+r)*(t+u+v-(p+r)) := mul_nonneg (by linarith) (by linarith)
  have h₁ : charge t u v p r ≤ (t^2+u^2+v^2)/(t+u+v) - (t+u+v)/3 + 6*(u+v) := by
    unfold charge numerator
    rw [div_le_iff₀ hz, add_mul, sub_mul, div_mul_cancel₀ _ hz.ne']
    linarith
  apply h₁.trans
  rw [triEntropy_parts, add_div, add_div]
  linarith [entropy_uniform_gap ht hz (by linarith), entropy_uniform_gap hu hz (by linarith),
    entropy_uniform_gap hv hz (by linarith)]

theorem charge_scale (c t u v p r : ℝ) :
    charge (c*t) (c*u) (c*v) (c*p) (c*r) = c * charge t u v p r := by
  by_cases hc : c = 0
  · simp [hc, charge]
  have he : numerator (c*t) (c*u) (c*v) (c*p) (c*r) = c^2 * numerator t u v p r := by
    unfold numerator
    ring
  unfold charge
  rw [he, ← mul_add, ← mul_add, sq, mul_assoc, mul_div_mul_left _ _ hc, mul_div_assoc]
end OneExponent
