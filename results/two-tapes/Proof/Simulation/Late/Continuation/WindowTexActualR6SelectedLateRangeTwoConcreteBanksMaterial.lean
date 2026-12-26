module
public import WindowTexActualSelectedCleanFirstDirectConcreteBanksMaterial
public import WindowTexActualR6LateDirectStageTableMaterial
public import WindowTexActualLateDirectStagedChoiceMaterial
public import WindowTexActualLateDirectSelectedBranchBanksMaterial
public import WindowTexActualR6LateRangeTwoLayoutMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- True selected current late bank family. The selectors are the
verbatim already-native physical first-direct carrier selectors
(without the first-only mirror stage), not callbacks on a future
child or a historical full-P alias. W.lanes is the physical chosen
cardinality. -/
def texActualR6SelectedLateRangeTwoConcreteBanksMaterial {p a b g gamma : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<g) (kp : 0<W.lanes)
    (E : Fin p≃TexOriginalLogicalRecord W.lanes gamma) :
    TexActualR6LateRangeTwoBanksMaterial W (2*TexSelectedAllocatorFullA p a)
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
  let choose:=texActualLateDirectStagedChoiceTableMaterial
    (fun w : Fin (2*TexSelectedAllocatorFullA p a)=>
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
        (stationarySlotOld (by decide : 0<2) w))))
  ⟨texActualR6LateDirectStageTableMaterial hp hd hh hr E kp gr G
      (fun w=>rulerLowBit (shortB w)) (fun w=>rulerHighBit (shortB w))
      (fun w=>rulerLowBit (unitRulerBits (shortA w)))
      (fun w=>rulerHighBit (unitRulerBits (shortA w))) slotA home headerLast,
    choose,
    texActualLateDirectPositiveThirtyTwoBankMaterial hp hA hd hh hr hg
      outerHome live lowExp highExp outerLast guide lowDecode,
    texActualLateDirectZeroTenBankMaterial (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      hp hd hh hr hg guide slotLow⟩

end TwoTapes.Physical.Preparation
