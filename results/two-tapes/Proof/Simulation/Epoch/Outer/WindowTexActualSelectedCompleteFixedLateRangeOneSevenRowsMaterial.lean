module
public import WindowTexActualSelectedCompleteFixedLateRangeOneSevenCoveredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal selected late caller ABI for the actual range1 code3
banks and actual range7 failed scan. Every reader and lower
continuation is the exact fixed choice, not an assumed row. -/
theorem texActualSelectedCompleteFixedLateRangeOneSevenRowsMaterial {k g:Nat}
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
    (∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial 0 W 1 loc)≠zero) ∧
    (∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial 0 W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=late z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) ∧
    (∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 7),lift (texActualR6CoreModeMaterial 0 W 7 loc)≠zero) ∧
    (∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 7)) x y,
      let cm:=texActualR6CoreModeMaterial 0 W 7 loc
      let z:=texActualR6RangeExtraIndexMaterial W 7 loc
      let row:=late z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩) := by
  intro a b A BSize W pos close S lift zero g0 F guide loB hiB nav low homeA view homeB shortLoB shortHiB oldHome blank C base R2 R3 failed late
  have one:=texActualSelectedCompleteFixedLateRangeOneSevenCoveredMaterial X hk K (1:Fin 23) (Or.inl rfl)
  have seven:=texActualSelectedCompleteFixedLateRangeOneSevenCoveredMaterial X hk K (7:Fin 23) (Or.inr rfl)
  exact ⟨one.1,one.2,seven.1,seven.2⟩

end TwoTapes.Physical.Preparation
