import OneExponent.Prelude
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Appendix E. Euler's derivative identity and the perspective cost
of inserting equal mass in the two pivot coordinates. -/
noncomputable section
namespace OneExponent
open Real Filter Topology
abbrev ConePoint := Fin 4 → ℝ

def dirA : ConePoint := Pi.single 0 1
def dirB : ConePoint := Pi.single 1 1
def equalSigns : ConePoint := (1/2:ℝ) • (dirA + dirB)

def HomogeneousAt (P : ConePoint → ℝ) (k : ℝ) (z : ConePoint) :=
  ∀ t : ℝ, 0 < t → P (t • z) = t ^ k * P z

theorem euler_homogeneous {P : ConePoint → ℝ} {k : ℝ} {z : ConePoint}
    {dP : ConePoint →L[ℝ] ℝ} (hh : HomogeneousAt P k z) (hd : HasFDerivAt P dP z) :
    dP z = k * P z := by
  have hx := hd.comp_hasDerivAt_of_eq (1:ℝ) ((hasDerivAt_id' (1:ℝ)).smul_const z) (by simp)
  have hy := ((hasDerivAt_id' (1:ℝ)).rpow_const (p := k) (Or.inl (by norm_num))).mul_const (P z)
  have he : (fun t : ℝ => t ^ k * P z) =ᶠ[𝓝 1] P ∘ (fun t : ℝ => t • z) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    exact (hh t ht).symm
  simpa using (hx.congr_of_eventuallyEq he).unique hy

/-- The input z is already normalized. T is the current positive block mass. -/
def insertion (P : ConePoint → ℝ) (T : ℝ) (z : ConePoint) (r : ℝ) :=
  (T+r) * P ((T+r)⁻¹ • (T • z + r • equalSigns))

theorem euler_homogeneous_insertion {P : ConePoint → ℝ} {n : ℕ} {z : ConePoint}
    {T : ℝ} (hT : 0 < T) {dP : ConePoint →L[ℝ] ℝ}
    (hh : HomogeneousAt P ((n:ℝ)-3) z) (hd : HasFDerivAt P dP z) :
    HasDerivAt (insertion P T z) ((4-(n:ℝ)) * P z + (dP dirA + dP dirB)/2) 0 := by
  have ht := (hasDerivAt_id' (0:ℝ)).const_add T
  have hi := ht.inv (by simpa using hT.ne')
  have hh' := ((hasDerivAt_id' (0:ℝ)).smul_const equalSigns).const_add (T • z)
  have h₀ : z = (T+(0:ℝ))⁻¹ • (T • z + (0:ℝ) • equalSigns) := by
    simp [inv_smul_smul₀ hT.ne']
  have hp := hd.comp_hasDerivAt_of_eq (0:ℝ) (hi.smul hh') h₀
  have hf := ht.mul hp
  unfold insertion
  convert hf using 1
  simp only [Function.comp_apply, inv_smul_smul₀ hT.ne', zero_smul, equalSigns, map_add, map_smul, smul_eq_mul,
    euler_homogeneous hh hd, add_zero, one_smul, one_mul]
  field_simp
  ring
end OneExponent
