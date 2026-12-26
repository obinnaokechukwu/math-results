module
public import WindowTexActualSelectedCompleteFixedMovingLiveRelationMaterial
public import WindowTexActualR6MovingPrefixStaticMaterial
public import WindowTexActualR6EpochSentinelCallerMaterial
public import WindowTexActualSelectedStrictChildInputFromReachedColumnsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualSelectedCompleteFixedMovingLiveDisjointStopModesMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K s:Nat)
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
    ∀ (referenceA:Int→Fin A)(referenceB:Int→Fin B)(fence:State→Prop)(j:Nat)(x:State×TexActualVirtualRecordMaterial k g),
    TexActualSelectedCompleteFixedMovingLiveRelationMaterial X hk K s source A1 Bp parent parentOrdinal parentCursor origin reverse used trail
      referenceA referenceB fence j x →
    j<arity s ∧
    ∀ (c:Configuration Q A B)(virt:Fin 1)(ord co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      x.1=texActualNonrootPhysicalWrap (u:=10*B^5+1) c virt ord co cur lat →
      let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
      (c.state=lift (texActualR6CoreModeMaterial 0 W 4 ⟨0,by change 0<10; decide⟩) ∨
        c.state=lift (texActualR6ReturnedModeMaterial 0 W)) → False :=by
  intro a b A B W pos close Q State referenceA referenceB fence j x live
  unfold TexActualSelectedCompleteFixedMovingLiveRelationMaterial at live
  obtain ⟨_pos,jLt,_fence,_prior,c0,co0,lat0,wrap0,history⟩:=live
  have scaleEq:2^texShortScale s=arity s:=(texActualPhysicalShortScaleMatchesScheduleMaterial s).2.2
  refine ⟨by rw [←scaleEq]; exact jLt,?_⟩
  intro c virt ord co cur lat wrap1 lift stopped
  obtain ⟨_head,physical⟩:=history.inlet
  have wrapEq:texActualNonrootPhysicalWrap (u:=10*B^5+1) c0 (0:Fin 1) (parentOrdinal+j*2^texShortExponent s) co0
      (parentCursor+j*2^texShortExponent s) lat0=texActualNonrootPhysicalWrap (u:=10*B^5+1) c virt ord co cur lat:=
    wrap0.symm.trans wrap1
  have ctrlEq:=congrArg (fun z:State=>z.work.header.control) wrapEq
  change OriginalPaperPreDriverPhase.working (Sum.inl (c0.state,(0:Fin 1)))=
    OriginalPaperPreDriverPhase.working (Sum.inl (c.state,virt)) at ctrlEq
  have modeEq:c0.state=c.state:=congrArg Prod.fst (Sum.inl.inj (OriginalPaperPreDriverPhase.working.inj ctrlEq))
  have liveEq:c0.state=lift (if j+1=2^texShortScale s then texActualR6MovingIncomingModeMaterial 0 W else texActualR6MovingSaverModeMaterial 0 W):=
    physical.modeRead
  rcases stopped with late|returned
  · have bad:=texActualEpochSentinelOldModeInjectiveMaterial pos.count close.count (liveEq.symm.trans (modeEq.trans late))
    by_cases last:j+1=2^texShortScale s
    · rw [ite_eq_left last] at bad
      unfold texActualR6MovingIncomingModeMaterial at bad
      exact texActualR6CoreModesDisjointMaterial 0 W 16 4 (by decide) _ _ bad
    · rw [ite_eq_right last] at bad
      unfold texActualR6MovingSaverModeMaterial at bad
      exact texActualR6CoreModesDisjointMaterial 0 W 9 4 (by decide) _ _ bad
  · have bad:=texActualEpochSentinelOldModeInjectiveMaterial pos.count close.count (liveEq.symm.trans (modeEq.trans returned))
    unfold texActualR6ReturnedModeMaterial at bad
    by_cases last:j+1=2^texShortScale s
    · rw [ite_eq_left last] at bad
      unfold texActualR6MovingIncomingModeMaterial at bad
      exact texActualR6CoreModesDisjointMaterial 0 W 16 19 (by decide) _ _ bad
    · rw [ite_eq_right last] at bad
      unfold texActualR6MovingSaverModeMaterial at bad
      exact texActualR6CoreModesDisjointMaterial 0 W 9 19 (by decide) _ _ bad

end TwoTapes.Physical.Preparation
