import Mathlib

namespace GF1Unified
namespace U9SeparationCore

/-! U9 separates finite-game values through a certificate interface.  No
finite-game enumeration is silently replaced by an asymptotic assertion. -/

structure ValueTriple where
  horizon : ℕ
  oblivious : ℚ
  bayes : ℚ
  adaptive : ℚ
  nonneg_oblivious : 0 ≤ oblivious
  nonneg_bayes : 0 ≤ bayes
  nonneg_adaptive : 0 ≤ adaptive

 def separated (v : ValueTriple) : Prop := max v.oblivious v.bayes < v.adaptive

 theorem separated_of_upper_lower {o b v u : ℚ}
    (ho : o ≤ u) (hb : b ≤ u) (hv : u < v) : max o b < v := by
  apply lt_of_le_of_lt (max_le ho hb)
  exact hv

/-- A tiny exact fixture used to test the separation API.  It is not a claim
about the source game's O/B/V values. -/
def fixture : ValueTriple :=
  { horizon := 2
    oblivious := 1 / 2
    bayes := 2 / 3
    adaptive := 3 / 4
    nonneg_oblivious := by norm_num
    nonneg_bayes := by norm_num
    nonneg_adaptive := by norm_num }

theorem fixture_separated : separated fixture := by
  norm_num [separated, fixture]

theorem fixture_oblivious_lt_adaptive : fixture.oblivious < fixture.adaptive := by
  norm_num [fixture]

theorem fixture_bayes_lt_adaptive : fixture.bayes < fixture.adaptive := by
  norm_num [fixture]

/-- If a finite verifier exports exact rational values, this theorem turns its
three independent checks into the strict separation property. -/
theorem verifier_separation
    (v : ValueTriple) {u : ℚ}
    (ho : v.oblivious ≤ u) (hb : v.bayes ≤ u) (hv : u < v.adaptive) :
    separated v := by
  exact separated_of_upper_lower ho hb hv

end U9SeparationCore
end GF1Unified
