module
public import WindowTexActualSelectedCompleteFixedLateRangesCoveredMaterial
public import WindowTexActualR6FailedLateContinuationOtherRowsMaterial
public import WindowTexActualR6LateCodeThreeOtherDirectRowsMaterial
public import WindowTexActualR6LateRangeThreeDirectMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected fixed controller exact late suffix ABI: range1 and
range3 keep their actual full lower continuation, range2 and range4
retain precisely the chosen owned rows independently of the unused lower
fallback; all physical modes are disjoint from zero/returned. -/
theorem texActualSelectedCompleteFixedLateSuffixRowsMaterial {k g:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k) (K:Nat):
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let g0:=texEpochRecordGuidePos X.C.hPositive
    let F:=texActualOuterGuideSlotCounterLens g0 (texFixedAllocatorLensWithAncestors X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr)
    let guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead X.C.hPositive X.B.h0 X.B.hc X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr w=(1:Fin 2))
    let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld g0 w)))
    let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead X.B.hb X.C.pPositive X.B.hB X.B.hd X.B.hr (stationarySlotOld g0 w)))
    let nav:=texActualMovingStageNavReadMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
    let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let homeA:=fun w=>texSelectedAllocatorRawOrigin X.A.ha0 (nav w)
    let view:=fun w:Fin (TexEpochRecordGuideSize X.C.h*(8*(2*(X.C.p*(4*(4*(4*(4*(2*b)))))))))=>
      stationarySlotPayload (by decide:0<8) (stationarySlotOld g0 w)
    let homeB:=fun w=>decide (stationarySlotPayload (h:=4) (by decide:0<2) (view w)=1)
    let shortLoB:=fun w=>rulerLowBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
    let shortHiB:=fun w=>rulerHighBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
    let oldHome:=texActualSelectedLateCodeThreeOldHomeReadMaterial X.B.h0 X.B.hc X.B.hb X.B.hB
    let blank:=X.C.E.symm (fun _=>(X.blank,false))
    let C:=texActualLateCodeThreeSelectedBanksMaterial X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive X.B.hd X.B.hh X.B.hr g0 X.C.E blank F shortLoB shortHiB oldHome
    let base:=texActualSelectedCompleteFixedCoreFallbackMaterial (texActualR6CoreExtraMaterial W) A BSize
    let R2:=texActualR6LateRangeTwoDirectMaterial W
      (texActualR6SelectedLateRangeTwoConcreteBanksMaterial W X.C.pPositive X.A.hN X.A.hw X.A.ha X.A.hA X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive hk X.C.E) base
    let R3:=texActualR6LateRangeThreeDirectMaterial W X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive loB hiB R2
    let failed:=texActualR6FailedLateContinuationDirectMaterial W X.A.hw X.A.ha X.A.hA X.C.pPositive F loB hiB guide low homeA texEpochSlotOneWindowCap homeB R3
    let late:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C failed
    let failedAlt:=texActualR6FailedLateContinuationDirectMaterial W X.A.hw X.A.ha X.A.hA X.C.pPositive F loB hiB guide low homeA texEpochSlotOneWindowCap homeB base
    let lateAlt:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C failedAlt
    (∀ (i:Fin 23),i.val<18→∀ loc:Fin (texActualR6CoreRangeWidthMaterial W i.val),
      lift (texActualR6CoreModeMaterial 0 W i loc)≠zero ∧ lift (texActualR6CoreModeMaterial 0 W i loc)≠returned) ∧
    (∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial 0 W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=late z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 3)) x y,
      let cm:=texActualR6CoreModeMaterial 0 W 3 loc
      let z:=texActualR6RangeExtraIndexMaterial W 3 loc
      let row:=late z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 2)) x y,
      let cm:=texActualR6CoreModeMaterial 0 W 2 loc
      let z:=texActualR6RangeExtraIndexMaterial W 2 loc
      let row:=R2 z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 4)) x y,
      let cm:=texActualR6CoreModeMaterial 0 W 4 loc
      let z:=texActualR6RangeExtraIndexMaterial W 4 loc
      let row:=lateAlt z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) :=by
  intro a b A BSize W pos close S lift returned zero g0 F guide loB hiB nav low homeA view homeB shortLoB shortHiB oldHome blank C base R2 R3 failed late failedAlt lateAlt
  have inj:=texActualEpochSentinelOldModeInjectiveMaterial (q:=0+texActualR6CoreExtraMaterial W) pos.count close.count
  have one:=texActualSelectedCompleteFixedLateRangesCoveredMaterial X hk K (1:Fin 23) (Or.inl (by decide))
  have two:=texActualSelectedCompleteFixedLateRangesCoveredMaterial X hk K (2:Fin 23) (Or.inl (by decide))
  have three:=texActualSelectedCompleteFixedLateRangesCoveredMaterial X hk K (3:Fin 23) (Or.inl (by decide))
  have four:=texActualSelectedCompleteFixedLateRangesCoveredMaterial X hk K (4:Fin 23) (Or.inl (by decide))
  refine ⟨?_,one.2,three.2,?_,?_⟩
  · intro i physical loc
    have outside:=texActualR6CorePhysicalBankOutsideDispatchMaterial 0 W i physical loc
    exact ⟨fun same=>outside.2.2.2.2 (inj same),fun same=>outside.2.1 (inj same)⟩
  · intro loc x y cm z row
    have held:=two.2 loc x y
    have out:=texActualR6FailedLateContinuationOtherRowsMaterial W hk C X.A.hw X.A.ha X.A.hA X.C.pPositive F loB hiB guide low homeA
      texEpochSlotOneWindowCap homeB R3 (2:Fin 23) (by decide) (by decide) (by decide) loc x y
    have out2:=texActualR6LateRangeThreeOtherRowsMaterial W X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive loB hiB R2
      (2:Fin 23) (by decide) loc x y
    have rowEq:late z x y=row:=out.trans out2
    change S (lift cm) x y=⟨lift (late z x y).state,(late z x y).writeA,(late z x y).writeB,(late z x y).moveA,(late z x y).moveB⟩ at held
    rw [rowEq] at held
    exact held
  · intro loc x y cm z row
    have held:=four.2 loc x y
    let i:Fin 10:=⟨loc.val,loc.isLt⟩
    have hloc:texActualR6MovingRangeSubLocalMaterial W 4 0 (texActualR6LateNextShortRoomMaterial W) i=loc:=by
      apply Fin.ext
      change 0+i.val=i.val
      exact Nat.zero_add i.val
    have left:=texActualR6FailedLateContinuationShortRowMaterial W X.A.hw X.A.ha X.A.hA X.C.pPositive F loB hiB guide low homeA
      texEpochSlotOneWindowCap homeB R3 i x y
    have right:=texActualR6FailedLateContinuationShortRowMaterial W X.A.hw X.A.ha X.A.hA X.C.pPositive F loB hiB guide low homeA
      texEpochSlotOneWindowCap homeB base i x y
    have shortEq:failed z x y=failedAlt z x y:=by
      have same:=left.trans right.symm
      change failed (texActualR6RangeExtraIndexMaterial W 4 (texActualR6MovingRangeSubLocalMaterial W 4 0 (texActualR6LateNextShortRoomMaterial W) i)) x y=
        failedAlt (texActualR6RangeExtraIndexMaterial W 4 (texActualR6MovingRangeSubLocalMaterial W 4 0 (texActualR6LateNextShortRoomMaterial W) i)) x y at same
      rw [hloc] at same
      exact same
    have outLeft:=texActualR6LateCodeThreeOtherDirectRowsMaterial W hk C failed (4:Fin 23) (by decide) loc x y
    have outRight:=texActualR6LateCodeThreeOtherDirectRowsMaterial W hk C failedAlt (4:Fin 23) (by decide) loc x y
    have rowEq:late z x y=row:=outLeft.trans (shortEq.trans outRight.symm)
    change S (lift cm) x y=⟨lift (late z x y).state,(late z x y).writeA,(late z x y).writeB,(late z x y).moveA,(late z x y).moveB⟩ at held
    rw [rowEq] at held
    exact held

end TwoTapes.Physical.Preparation
