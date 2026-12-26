module
public import WindowTexActualRunWorkProperReturnAvoidanceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Combine the same acquired local pre-work, actual strict child
and its two paid caller rows, and actual post-work. No proper prefix
of this ordered slot edge is the addressed parent return. The
clock is exactly the causal strict datum's parent/child sum. -/
theorem texActualStrictSlotPaidProperAvoidanceMaterial {p:Nat} {Q Cmd Sym Reply:Type}
    (M:TrailingMachine p Q Cmd Sym Reply) (source:CommandSchedule Cmd) (coins:CoinTable)
    (prePaid childPaid postPaid:Nat)
    (start child resumed finish:TrailingState p Q Sym Cmd)
    (preRows strictRows postRows:List (TrailingReport p Cmd Reply))
    (returned:TrailingState p Q Sym Cmd→Prop)
    (pre:texUnitOriginalRunWork M source coins prePaid start=some (child,preRows))
    (strict:texUnitOriginalRunWork M source coins (childPaid+2) child=some (resumed,strictRows))
    (post:texUnitOriginalRunWork M source coins postPaid resumed=some (finish,postRows))
    (preAvoid:∀ t<prePaid,∀ z rs,texUnitOriginalRunWork M source coins t start=some (z,rs)→¬returned z)
    (strictAvoid:∀ t<childPaid+2,∀ z rs,texUnitOriginalRunWork M source coins t child=some (z,rs)→¬returned z)
    (postAvoid:∀ t<postPaid,∀ z rs,texUnitOriginalRunWork M source coins t resumed=some (z,rs)→¬returned z) :
    ∀ t<prePaid+2+postPaid+childPaid,∀ z rs,
      texUnitOriginalRunWork M source coins t start=some (z,rs)→¬returned z := by
  have through:=texUnitOriginalRunWorkJoin M source coins prePaid (childPaid+2) start child resumed preRows strictRows pre strict
  have early:=texActualRunWorkJoinProperAvoidanceMaterial M source coins prePaid (childPaid+2) start child resumed
    preRows strictRows returned pre strict preAvoid strictAvoid
  have whole:=texActualRunWorkJoinProperAvoidanceMaterial M source coins (prePaid+(childPaid+2)) postPaid
    start resumed finish (preRows++strictRows) postRows returned through post early postAvoid
  have bill : prePaid+(childPaid+2)+postPaid=prePaid+2+postPaid+childPaid := by omega
  rw [bill] at whole
  exact whole

end TwoTapes.Physical.Preparation
