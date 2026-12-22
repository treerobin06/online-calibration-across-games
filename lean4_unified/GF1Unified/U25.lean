import GF1Unified.U25Transverse
import GF1Unified.U25Poisson

/-! U25 is the finite exact-arithmetic base imported by all extension modules.
No analytic or asymptotic statement is hidden behind this import. -/
namespace GF1Unified
namespace U25

abbrev CyclicBlock := TransverseGuardK3R32.CyclicBlock
abbrev cyclicDigit := TransverseGuardK3R32.cyclicDigit
abbrev boardWidth := TransverseGuardK3R32.boardWidth
abbrev u7Family := TransverseGuardK3R32.u7Family
abbrev u14Family := TransverseGuardK3R32.u14Family
abbrev attainedK3R32 := TransverseGuardK3R32.attainedK3R32
abbrev H := PoissonValleyCore.H
abbrev q := PoissonValleyCore.q
abbrev alpha := PoissonValleyCore.alpha
abbrev g := PoissonValleyCore.g

end U25
end GF1Unified
