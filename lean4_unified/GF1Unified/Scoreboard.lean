import Mathlib

namespace GF1Unified

/-! A small machine-readable scoreboard.  It records the status and scope of
certificates without turning a status string into a mathematical assumption. -/

inductive Verdict where
  | pass
  | passWithScopeBound
  | measuredNoPromotion
  | noGo
  | stopGateUnmet
  | blocked
  deriving DecidableEq, Repr

structure ScoreEntry where
  module : String
  verdict : Verdict
  scopeNote : String
  deriving Repr

def Verdict.isPass : Verdict → Bool
  | .pass => true
  | .passWithScopeBound => true
  | _ => false

def ScoreEntry.accepted (e : ScoreEntry) : Prop := e.verdict.isPass = true

def scoreboard : List ScoreEntry :=
  [ { module := "U25", verdict := .pass, scopeNote := "finite exact arithmetic only" }
  , { module := "U34Core", verdict := .passWithScopeBound,
      scopeNote := "mixed one-field certificate; no universal architecture claim" }
  , { module := "U23WallCore", verdict := .passWithScopeBound,
      scopeNote := "finite wall certificate; no all-horizon theorem" }
  , { module := "U9SeparationCore", verdict := .passWithScopeBound,
      scopeNote := "finite separation interface; no asymptotic extrapolation" }
  , { module := "U14AndP2Core", verdict := .passWithScopeBound,
      scopeNote := "exact U14/P2 constants and conditional transfers" }
  , { module := "U4TransferCore", verdict := .passWithScopeBound,
      scopeNote := "integer-power transfer only" } ]

theorem scoreboard_nonempty : scoreboard ≠ [] := by
  simp [scoreboard]

theorem pass_is_accepted : ScoreEntry.accepted
    { module := "x", verdict := .pass, scopeNote := "y" } := by
  simp [ScoreEntry.accepted, Verdict.isPass]

theorem scoped_pass_is_accepted : ScoreEntry.accepted
    { module := "x", verdict := .passWithScopeBound, scopeNote := "y" } := by
  simp [ScoreEntry.accepted, Verdict.isPass]

theorem no_go_is_not_accepted : ¬ ScoreEntry.accepted
    { module := "x", verdict := .noGo, scopeNote := "y" } := by
  simp [ScoreEntry.accepted, Verdict.isPass]

end GF1Unified
