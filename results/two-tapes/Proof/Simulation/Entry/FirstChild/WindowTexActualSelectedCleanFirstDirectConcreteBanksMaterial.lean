module
public import WindowTexActualCleanFirstDirectInitialStageBankMaterial
public import WindowTexActualFirstDirectPositiveThirtyFiveBankMaterial
public import WindowTexActualFirstDirectZeroThirteenBankMaterial
public import WindowTexActualR6FirstDirectIngressBankMaterial
public import WindowTexActualFirstIngressChoiceBankMaterial
public import WindowTexActualSelectedFirstStageAReadsMaterial
public import WindowTexActualSelectedFirstStageBReadMaterial
public import WindowTexActualEpochMirrorHighDeposit
public import WindowTexRefinedActualFullBpPut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual fixed selected first-direct physical bank family. The
common chosen record factor p is the same on A and B. All selectors
are literal chosen physical fields (short/slot, Bp/right guide, shelf,
old header and mirror), not external runtime bits or a historical P
identity assertion. -/
def texActualSelectedCleanFirstDirectConcreteBanksMaterial {p a b k g gamma : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<g) (kp : 0<k)
    (D : (Fin (k+1)→Bool)≃Fin g) (E : Fin p≃TexOriginalLogicalRecord k gamma) :
    TexActualR6FirstDirectFixedBanksMaterial k (2*TexSelectedAllocatorFullA p a)
      (TexEpochRecordGuideSize g*TexFixedArithFullB p b) :=
  let gr:=texEpochRecordGuidePos hg
  let F:=texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr
  let G:=texActualOuterGuideSlotCounterLens gr F
  let shortB:=fun (w : Fin (TexEpochRecordGuideSize g*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))) =>
    stationarySlotOld (h:=4) (by decide : 0<2)
      (stationarySlotPayload (h:=2*(p*(4*(4*(4*(4*(2*b))))))) (by decide : 0<8)
        (stationarySlotOld (h:=8*(2*(p*(4*(4*(4*(4*(2*b)))))))) gr w))
  let shortA:=texActualSelectedFirstStageShortRead ha hA
  let slotA:=fun w=>rulerLowBit (unitRulerBits (texActualSelectedFirstStageNavRead hN hw ha hA w))
  let home:=fun w : Fin (TexFixedArithFullB p b)=>
    decide (stationarySlotPayload (by decide : 0<2)
      (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hd hr w))=(1:Fin 2))
  let headerLast:=fun w : Fin (TexFixedArithFullB p b)=>
    (texChildHeaderPackedWriter hd).last (unitRulerOld hr w)
  let outerHome:=fun w=>home (stationarySlotOld gr w)
  let outerLast:=fun w=>headerLast (stationarySlotOld gr w)
  let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
  let shelf:=fun w=>texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr w)
  let live:=fun w=>unaryShortShelfActive hb (shelf w)
  let lowExp:=fun w=>unaryShortShelfFirst (shelf w)
  let highExp:=fun w=>unaryShortShelfLast (shelf w)
  let lowDecode:=fun (t : Fin 2 × Fin 2 × Fin 2 × Fin p ×
    Fin (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))))=>
    rulerLowBit (unitRulerBits
      (unitRulerOld hN (unitRulerOld hw (unitRulerOld ha t.2.2.2.2))))
  let slotLow:=fun w=>lowDecode (texActualDonorProtectedMaterial hp hA w)
  let choose:=texActualFirstIngressChoiceTableMaterial
    (fun w : Fin (2*TexSelectedAllocatorFullA p a)=>
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
        (stationarySlotOld (by decide : 0<2) w))))
  ⟨texActualCleanFirstDirectInitialStageBankMaterial hp hd hh hr E kp hg gr G D
      (fun w=>rulerLowBit (shortB w)) (fun w=>rulerHighBit (shortB w))
      (fun w=>rulerLowBit (unitRulerBits (shortA w)))
      (fun w=>rulerHighBit (unitRulerBits (shortA w))) slotA home headerLast,
    choose,
    texActualFirstDirectPositiveThirtyFiveBankMaterial hp hA hd hh hr hg
      outerHome live lowExp highExp outerLast guide lowDecode,
    texActualFirstDirectZeroThirteenBankMaterial (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      hp hd hh hr hg guide slotLow⟩

end TwoTapes.Physical.Preparation
