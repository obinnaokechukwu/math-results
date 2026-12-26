module
public import WindowTexActualLateCodeThreeAObserversMaterial
public import WindowTexActualLateCodeThreeBanksMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Once-fixed current selected code3 continuation. A selectors
are literally the real existing decoder; B header predicates are
the actual packed first/last on the selected physical shelf.
The original full guide and old home reader are chosen before
execution. No argument is a current location or exponent. -/
def texActualLateCodeThreeSelectedBanksMaterial {p a b r k g raw:Nat}
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool) :
    TexActualLateCodeThreeBanksMaterial k (TexActualSuccessShiftA p a) (r*TexOriginalSharedFrameB p b) :=
  let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
  let low:=fun w=>rulerLowBit (unitRulerBits (nav w))
  let high:=fun w=>rulerHighBit (unitRulerBits (nav w))
  let put:=texOriginalLateDirectActualResetPut (h:=TexActualDetectorDeepRawA a) hp filler
  let clear:=texOriginalLateDirectActualRecordEdgePut (p:=p) (h:=TexActualDetectorDeepRawA a) 0
  let mark:=texOriginalLateDirectActualRecordEdgePut (p:=p) (h:=TexActualDetectorDeepRawA a) 1
  let shortLow:=fun w=>shortLoB (F.oldWord w)
  let shortHigh:=fun w=>shortHiB (F.oldWord w)
  let H:=texChildHeaderPackedWriter hd
  let headerFirst:=fun w:Fin (TexOriginalSharedFrameB p b)=>H.first (unitRulerOld hr w)
  let headerLast:=fun w:Fin (TexOriginalSharedFrameB p b)=>H.last (unitRulerOld hr w)
  let childFirst:=fun w=>headerFirst (stationarySlotOld gr w)
  let childLast:=fun w=>headerLast (stationarySlotOld gr w)
  let parentHome:=fun w=>oldHome (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr w))))
  let slotShortLo:=fun w=>rulerLowBit (texActualLateCodeThreeOldShortMaterial ha hA w)
  let slotShortHi:=fun w=>rulerHighBit (texActualLateCodeThreeOldShortMaterial ha hA w)
  let slotLow:=fun w=>rulerLowBit (unitRulerBits (texActualLateCodeThreeOldNavMaterial hN hw ha hA w))
  texActualLateCodeThreeBanksMaterial hp hd hh hr gr E low high put clear mark shortLow shortHigh childFirst childLast
    parentHome childLast slotShortLo slotShortHi slotLow oldHome headerLast

end TwoTapes.Physical.Preparation
