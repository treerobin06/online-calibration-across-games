import OneExponent.TernaryCharge

/-! Concavity cost for joining two posterior arrays that share a pivot.
The factor 8192 is a deliberately loose, uniform analytical bound. -/
noncomputable section
namespace OneExponent
open Real

def perspective (x y T : ℝ) := x*y/T

theorem perspective_jump {U V : ℝ} (hu : 0 < U) (hv : 0 < V) (x y a b : ℝ) :
    perspective x y U + perspective a b V - perspective (x+a) (y+b) (U+V) =
    (U*V/(U+V)) * ((x/U - a/V) * (y/U - b/V)) := by
  have ht := add_pos hu hv
  unfold perspective
  field_simp
  ring

theorem charge_expansion {t u v : ℝ} (h : 0 < t+u+v) (p r : ℝ) :
    let T := t+u+v
    charge t u v p r = perspective t t T + perspective u u T + perspective v v T -
      T/3 + (47/8)*(p+r - perspective (p+r) (p+r) T) -
      6*(perspective p t T - perspective p p T) := by
  dsimp only [charge, numerator, perspective]
  field_simp
  ring

def curvature (t u v p r : ℝ) :=
  t*t + u*u + v*v - (47/8)*((p+r)*(p+r)) - 6*(p*t-p*p)

theorem curvature_lower {t u v p r : ℝ} (hr : r^2 ≤ 2*(u^2+v^2)) :
    -2048*(t^2+u^2+v^2) ≤ curvature t u v p r := by
  unfold curvature
  nlinarith [sq_nonneg (p - 47*r - 24*t), sq_nonneg (47*r - 24*t), sq_nonneg r]

variable {t u v p r x y z a b : ℝ}

set_option maxHeartbeats 800000 in
theorem charge_jump (h : 0 < t+u+v) (h' : 0 < x+y+z) (p r a b : ℝ) :
    let U := t+u+v
    let V := x+y+z
    charge t u v p r + charge x y z a b - charge (t+x) (u+y) (v+z) (p+a) (r+b) =
      U*V/(U+V) * curvature (t/U-x/V) (u/U-y/V) (v/U-z/V) (p/U-a/V) (r/U-b/V) := by
  let U := t+u+v
  let V := x+y+z
  have he : (t+x)+(u+y)+(v+z) = U+V := by unfold U V; ring
  have hh : 0 < (t+x)+(u+y)+(v+z) := by linarith
  have h₁ := perspective_jump h h' t t x x
  have h₂ := perspective_jump h h' u u y y
  have h₃ := perspective_jump h h' v v z z
  have h₄ := perspective_jump h h' (p+r) (p+r) (a+b) (a+b)
  have h₅ := perspective_jump h h' p t a x
  have h₆ := perspective_jump h h' p p a a
  rw [show p+r+(a+b) = p+a+(r+b) by ring, add_div p r, add_div a b] at h₄
  rw [charge_expansion h, charge_expansion h', charge_expansion hh]
  dsimp only
  rw [he]
  unfold U V curvature
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

theorem entropy_jump (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : 0 < t+u+v) (h' : 0 < x+y+z) :
    let U := t+u+v
    let V := x+y+z
    U*V/(U+V) * ((t/U-x/V)^2 + (u/U-y/V)^2 + (v/U-z/V)^2) / 4 ≤
      triEntropy (t+x) (u+y) (v+z) - triEntropy t u v - triEntropy x y z := by
  have h₁ := weighted_gap h h' ht hx (by linarith) (by linarith)
  have h₂ := weighted_gap h h' hu hy (by linarith) (by linarith)
  have h₃ := weighted_gap h h' hv hz (by linarith) (by linarith)
  simp only [triEntropy_parts, show (t+x)+(u+y)+(v+z) = t+u+v+(x+y+z) by ring]
  linarith only [h₁, h₂, h₃]

/-- A common choice of the signs of the two nonpivot children. -/
def SameSides (u v r y z b : ℝ) : Prop :=
  (r = 0 ∧ b = 0) ∨ (r = u ∧ b = y) ∨ (r = v ∧ b = z) ∨ (r = u+v ∧ b = y+z)

theorem side_delta (hs : SameSides u v r y z b) (U V : ℝ) :
    (r/U-b/V)^2 ≤ 2*((u/U-y/V)^2+(v/U-z/V)^2) := by
  rcases hs with ⟨hr,hb⟩ | ⟨hr,hb⟩ | ⟨hr,hb⟩ | ⟨hr,hb⟩ <;> rw [hr,hb]
  · simp only [zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · nlinarith [sq_nonneg (u/U-y/V), sq_nonneg (v/U-z/V)]
  · nlinarith [sq_nonneg (u/U-y/V), sq_nonneg (v/U-z/V)]
  · rw [add_div, add_div]
    nlinarith [sq_nonneg (u/U-y/V - (v/U-z/V))]

def localEnergy (t u v p r : ℝ) := charge t u v p r - 8192 * triEntropy t u v

theorem energy_add (h : Coherent t u v p r) (h' : Coherent x y z a b)
    (hs : SameSides u v r y z b) :
    localEnergy (t+x) (u+y) (v+z) (p+a) (r+b) ≤ localEnergy t u v p r + localEnergy x y z a b := by
  obtain ⟨ht,hu,hv,hp,hp',hr,hr'⟩ := h
  obtain ⟨hx,hy,hz,ha,ha',hb,hb'⟩ := h'
  rcases (add_nonneg (add_nonneg ht hu) hv).eq_or_lt with he | he
  · have t0 : t = 0 := by linarith
    have u0 : u = 0 := by linarith
    have v0 : v = 0 := by linarith
    have p0 : p = 0 := by linarith
    have r0 : r = 0 := by linarith
    simp [t0,u0,v0,p0,r0,localEnergy,charge,triEntropy,massLog]
  rcases (add_nonneg (add_nonneg hx hy) hz).eq_or_lt with he' | he'
  · have x0 : x = 0 := by linarith
    have y0 : y = 0 := by linarith
    have z0 : z = 0 := by linarith
    have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    simp [x0,y0,z0,a0,b0,localEnergy,charge,triEntropy,massLog]
  let U := t+u+v
  let V := x+y+z
  have hq := curvature_lower (t := t/U - x/V) (p := p/U - a/V) (side_delta hs U V)
  have hm := mul_le_mul_of_nonneg_left hq (div_nonneg (mul_nonneg he.le he'.le) (add_pos he he').le)
  have h₁ := charge_jump he he' p r a b
  have h₂ := entropy_jump ht hu hv hx hy hz he he'
  dsimp only [U, V] at hm h₁ h₂
  unfold localEnergy
  linarith only [hm, h₁, h₂]
end OneExponent
