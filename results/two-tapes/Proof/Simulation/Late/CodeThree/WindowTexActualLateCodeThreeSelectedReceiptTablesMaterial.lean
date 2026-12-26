module
public import WindowTexActualLateCodeThreeSelectedBanksMaterial
public import WindowTexActualLateCodeThreePositiveReadbackMeasuredMaterial
public import WindowTexActualLateCodeThreeZeroReadbackMeasuredMaterial
public import WindowTexOriginalActualCarrierFailedDirectStationaryOutput

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The fixed selected code3 table is exactly the concrete input
of each actual measured theorem, not an alternate controller.
These explicit row identities expose the actual chosen decoder
and writer without an expensive full proof unfolding. -/
theorem texActualLateCodeThreeSelectedReceiptTablesMaterial {p a b r k g raw:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool) :
    let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    let h:=TexActualDetectorDeepRawA a
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
    let H:=texChildHeaderPackedWriter hd
    let headerFirst:=fun w:Fin (TexOriginalSharedFrameB p b)=>H.first (unitRulerOld hr w)
    let headerLast:=fun w:Fin (TexOriginalSharedFrameB p b)=>H.last (unitRulerOld hr w)
    let childFirst:=fun w=>headerFirst (stationarySlotOld gr w)
    let childLast:=fun w=>headerLast (stationarySlotOld gr w)
    let parentHome:=fun w=>oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr w))))
    let slotShortLo:=fun w=>rulerLowBit (texActualLateCodeThreeOldShortMaterial ha hA w)
    let slotShortHi:=fun w=>rulerHighBit (texActualLateCodeThreeOldShortMaterial ha hA w)
    let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualLateCodeThreeOldNavMaterial hN hw ha hA w))
    let rewindA:=texOriginalWritebackParkedALeftTable (b:=r*TexOriginalSharedFrameB p b) low
    let inward:=phaseSpliceTable rewindA texParentTwoStepBIngress (1:Fin 2) (0:Fin 3)
    let toRecord:=phaseSpliceTable inward (unaryBHeaderExitTable childLast) (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin 2)
    let copy:=texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable
      (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp)
      (texOriginalLateDirectReadbackTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr))
    let edge:=phaseSpliceTable (texOriginalLateDirectCoupledRewind low) (texOriginalLateDirectChildHeaderBack childFirst)
      (1:Fin 2) (0:Fin 3)
    let parent:=texDirectSuffixStationaryInletTable parentHome childLast
    let suffix:=texOriginalCallerSkipSplice edge parent (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin 3)
    let zeroSuffix:=texOriginalCallerSkipSplice edge parent (phaseSpliceNewMode 2 (1:Fin 3)) (0:Fin 3)
    let positiveCopy:=phaseSpliceTable toRecord copy (phaseSpliceNewMode 5 (1:Fin 2)) (0:Fin 2)
    let zeroCopy:=phaseSpliceTable inward copy (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin 2)
    let positive:=phaseSpliceTable positiveCopy suffix (phaseSpliceNewMode 7 (1:Fin 2))
      (phaseSpliceOldMode 3 (phaseSpliceOldMode 3 (0:Fin 2)))
    let zero:=phaseSpliceTable zeroCopy zeroSuffix (phaseSpliceNewMode 5 (1:Fin 2))
      (phaseSpliceOldMode 3 (phaseSpliceOldMode 3 (0:Fin 2)))
    let home:=fun w:Fin (TexOriginalSharedFrameB p b)=>oldHome (stationaryTaggedSlotOld hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))))
    let lane:=fun j:Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
      (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
      (fun x=>slotShortLo (stationaryTaggedSlotOld hp x)) (fun x=>slotShortHi (stationaryTaggedSlotOld hp x))
      (fun x=>slotLow (stationaryTaggedSlotOld hp x))
      (texOriginalSharedRetainedWriteTable (h:=2*(2*TexChildHeaderAlphabet h)) hp hd hh hr E j .right) home headerLast
    let writer:=texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp) (texOriginalFailedDirectSerialTable lane))
    C.choose=texOriginalLateDirectZeroChoice (fun w=>shortLoB (F.oldWord w)) ∧
    C.positive=positive ∧ C.zero=zero ∧ C.writer=writer := by
  intros
  exact ⟨rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
