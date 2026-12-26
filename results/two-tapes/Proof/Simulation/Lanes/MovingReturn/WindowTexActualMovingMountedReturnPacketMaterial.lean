module
public import WindowTexActualMovingEarnedCallerPacketMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The attained quiet return suffix only. Its start is literally
the same earned caller, and the paid clock determines the endpoint. -/
structure TexActualMovingMountedReturnPacketMaterial {q u v A B k g:Nat}{V:Type}
    (S:Table q A B)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord A B) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (W:Int)(observer:Fin A→V)(ownsA ownsB:Int→Prop)
    (resumed:Configuration q A B)(virt:Fin v)(ord co cur:Nat)
    (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) where
  paid:Nat
  out:Configuration q A B
  outEq:out=run S resumed paid
  work:let wrap (z:Configuration q A B):=texActualNonrootPhysicalWrap (u:=u) z virt ord co cur lat
    ∀ t≤paid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap resumed)=
      some (wrap (run S resumed t),texTwoTapeOriginalQuietReports (run S resumed) cur ord 0 t)
  visits:∀t≤paid,ownsA (run S resumed t).headA∧ownsB (run S resumed t).headB
  lower:∀t≤paid,W≤(run S resumed t).headB
  protectedRows:∀t≤paid,∀z,observer ((run S resumed t).tapeA z)=observer (resumed.tapeA z)
  exterior:∀t≤paid,∀z,z<W→(run S resumed t).tapeB z=resumed.tapeB z

/-- Pure joining of the same already attained physical child and quiet
return; no new evaluator call or chosen future state. -/
def texActualMovingCausalPrefixPacketOfEarnedAndReturnMaterial {q u v A B k g:Nat}{OA C V:Type}
    (S:Table q A B)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord A B) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price parentRow slots j e K SB:Nat) (Aj W Bc:Int)
    (read:Fin B→Fin k→Fin g) (marked:Fin B→Fin k→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord A B)→OA)
    (preObserver:Fin A→C) (returnObserver:Fin A→V)
    (ownsA ownsB:Int→Prop)
    (x:Configuration q A B) (ctrl:Fin v) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical:TexActualVirtualRecordMaterial k g)
    (earned:TexActualMovingEarnedCallerPacketMaterial S P source coins epochStart price parentRow slots j e K SB
      Aj W Bc read marked permanentA preObserver returnObserver ownsA ownsB x ctrl ordinal coin cursor latch logical)
    (ret:TexActualMovingMountedReturnPacketMaterial S P source coins W returnObserver ownsA ownsB earned.resumed earned.virt earned.ord earned.co earned.cur earned.lat):
    TexActualMovingCausalPrefixPacketMaterial S P source coins epochStart price parentRow slots j e K SB
      Aj W Bc read marked permanentA preObserver returnObserver ownsA ownsB x ctrl ordinal coin cursor latch logical :=
  {
    prePaid:=earned.prePaid
    childPaid:=earned.childPaid
    child:=earned.child
    finish:=earned.finish
    resumed:=earned.resumed
    logicalOut:=earned.logicalOut
    tree:=earned.tree
    virt:=earned.virt
    ord:=earned.ord
    co:=earned.co
    cur:=earned.cur
    lat:=earned.lat
    rows:=earned.rows
    semanticRows:=earned.semanticRows
    positive:=earned.positive
    childEq:=earned.childEq
    childA:=earned.childA
    childB:=earned.childB
    resumedEq:=earned.resumedEq
    preWork:=earned.preWork
    strictWork:=earned.strictWork
    callerWork:=earned.callerWork
    callerCombined:=earned.callerCombined
    childExit:=earned.childExit
    strictExit:=earned.strictExit
    actual:=earned.actual
    curEq:=earned.curEq
    ordEq:=earned.ordEq
    treeEvidence:=earned.treeEvidence
    treeBegin:=earned.treeBegin
    treeStop:=earned.treeStop
    treeCert:=earned.treeCert
    preVisits:=earned.preVisits
    preLower:=earned.preLower
    preProtected:=earned.preProtected
    preExterior:=earned.preExterior
    strictVisits:=earned.strictVisits
    strictRect:=earned.strictRect
    strictExterior:=earned.strictExterior
    callerEchoA:=earned.callerEchoA
    callerEchoB:=earned.callerEchoB
    callerHomes:=earned.callerHomes
    returnPaid:=ret.paid
    out:=ret.out
    outEq:=ret.outEq
    returnWork:=ret.work
    returnVisits:=ret.visits
    returnLower:=ret.lower
    returnProtected:=ret.protectedRows
    returnExterior:=ret.exterior
  }

end TwoTapes.Physical.Preparation
