module
public import WindowTexUnitSplitOriginalControl
public import WindowTexTwoTapeOriginalTrailingWorkRow
public import WindowTexUnitOriginalPortTwoPaidTicks

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

private theorem texActualReachedZeroEchoOverwrite {n : Nat} (w : Int→Fin n) (z : Int) :
    overwrite w z (w z)=w := by
  funext addr
  by_cases same : addr=z
  · subst addr; simp [overwrite]
  · simp [overwrite,same]

/-- The actual fixed split program, already physically at its selected
old zero/high gate. Pay the genuine stationary bank interception once.
It is a row of THIS fixed P; the reference echo row below is only an
exact encoding of the sampled output, not a second simulation or
unpaid clock. No particular fresh first-header table is required. -/
theorem texUnitActualReachedZeroLaunchPaid {q u a b v k g : Nat}
    (T : Table q a b) (zero returned : Fin q) (launch : Fin u) (highA : Fin a→Bool)
    (bank : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (c : Configuration q a b) (gate : c.state=zero)
    (high : highA (c.tapeA c.headA)=true) (ctrl : Fin v)
    (source : TwoTapes.StagedDecoder.CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins : TwoTapes.StagedDecoder.CoinTable) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let P := texUnitSplitOriginalProgram T zero returned launch highA bank
    let start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)) :=
      ⟨texTwoTapeOriginalConfig c (.working (.inl (c.state,ctrl))) ordinal coin,cursor,latch⟩
    let stop : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)) :=
      ⟨texTwoTapeOriginalConfig c (.working (.inr (.inl (launch,ctrl)))) ordinal coin,cursor,latch⟩
    let row : TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g) :=
      ⟨cursor,texTwoTapeOriginalHeads c,ordinal,none,none,none⟩
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins 1 start=some (stop,[row]) := by
  intro P start stop row
  let echoTable : Table q a b := fun state x y=>⟨state,x,y,.stay,.stay⟩
  let next : TexUnitSplitControl q u v k g := .inr (.inl (launch,ctrl))
  have echo : step echoTable c=c := by
    change (⟨c.state,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+0⟩ : Configuration q a b)=c
    rw [texActualReachedZeroEchoOverwrite,texActualReachedZeroEchoOverwrite,Int.add_zero,Int.add_zero]
  have noCoin : P.asks (.inl (c.state,ctrl)) (texTwoTapeOriginalScan c)=false := rfl
  have actual : P.workTick (.inl (c.state,ctrl)) (texTwoTapeOriginalScan c) none=
      ⟨next,texTwoTapeOriginalScan c,fun _ => .stay,none⟩ := by
    rw [gate]
    exact texUnitSplitOriginalZeroRow T zero returned launch highA bank ctrl c high
  have motion : (fun i : Fin 2 => texTwoTapeOriginalMotion
      (if i=0 then Motion.stay else Motion.stay))=
      (fun _ => TwoTapes.StagedDecoder.Motion.stay) := by
    funext i
    by_cases left : i=0
    · exact congrArg texTwoTapeOriginalMotion (ite_eq_left left)
    · exact congrArg texTwoTapeOriginalMotion (ite_eq_right left)
  have selected : P.workTick (.inl (c.state,ctrl)) (texTwoTapeOriginalScan c) none=
      texTwoTapeOriginalRow (echoTable c.state (c.tapeA c.headA) (c.tapeB c.headB))
        (fun _ => next) (none : Option (Fin k→Fin g)) := by
    rw [actual]
    unfold echoTable texTwoTapeOriginalRow texTwoTapeOriginalScan
    dsimp only
    rw [motion]
  have paid := texTwoTapeOriginalTrailingWorkRow P echoTable c (.inl (c.state,ctrl))
    (fun _=>next) none source coins ordinal coin cursor latch noCoin selected
  change trailingStep (originalPaperPreDriver P) source coins start=
    some (⟨texTwoTapeOriginalConfig (step echoTable c) (.working next) ordinal coin,cursor,latch⟩,row) at paid
  rw [texUnitOriginalRunWork,paid,echo]
  rfl

end TwoTapes.Physical.Preparation
