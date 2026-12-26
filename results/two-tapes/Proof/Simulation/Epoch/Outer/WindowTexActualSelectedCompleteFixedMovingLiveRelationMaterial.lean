module
public import WindowTexActualMovingLiveHistoryFullReferenceMaterial
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The concrete live component of the selected frame's finite
causal advance invariant. Its physical configuration is the
actual wrapped current state, at the original exact slot date.
The reference tapes are chosen once at the actual first stop
and actual first physical decision. -/
def TexActualSelectedCompleteFixedMovingLiveRelationMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (_hk:0<k) (K s:Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (A1 Bp:Int) (parent:TexActualVirtualRecordMaterial k g) (parentOrdinal parentCursor:Nat)
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat) (trail:Fin k→Int):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let B:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*B^5+1) 1 k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g))
    (Int→Fin A)→(Int→Fin B)→(State→Prop)→Nat→State×TexActualVirtualRecordMaterial k g→Prop :=
  fun referenceA referenceB fence j x =>
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let B:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
      X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let D0:=Bp+Int.ofNat s
    let W0:=D0+Int.ofNat (4*L+1)
    let Bc:=W0+Int.ofNat ((k+10+2)*m)
    let B0:=W0+Int.ofNat ((k+10+1)*m-1)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let target:=lift (if j+1=2^u then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W)
    0<j ∧ j<2^u ∧ fence x.1 ∧
    (∃ rows,texActualVirtualRun source (j*m) parentCursor parent=some (x.2,rows)) ∧
    ∃ (c:Configuration Q A B)(co:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      x.1=texActualNonrootPhysicalWrap (u:=10*B^5+1) c (0:Fin 1) (parentOrdinal+j*m) co (parentCursor+j*m) lat ∧
      TexActualMovingLiveHistoryFullReferenceMaterial X.A.ha0 X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA
        X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.D X.C.E X.blank
        target A1 Bp D0 W0 Bc B0 ALo K L m u e (j-1) parent x.2 origin reverse used trail referenceA referenceB c

end TwoTapes.Physical.Preparation
