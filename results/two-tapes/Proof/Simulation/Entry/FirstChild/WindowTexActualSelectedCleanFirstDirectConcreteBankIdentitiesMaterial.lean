module
public import WindowTexActualSelectedCleanFirstDirectConcreteBanksMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact compile-time equalities of the once-selected physical
branch fields. No runtime mode creation: these are the literal
tables allocated by the fixed selected source factory. -/
theorem texActualSelectedCleanFirstDirectConcreteBankIdentitiesMaterial {p a b k g gamma : Nat}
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
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kp D E
    let gr:=texEpochRecordGuidePos hg
    let pickHigh:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp
        (stationarySlotOld (by decide : 0<2) w)))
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
    C.choose=texActualFirstIngressChoiceTableMaterial pickHigh ∧
    C.positive=texActualFirstDirectPositiveThirtyFiveBankMaterial hp hA hd hh hr hg
      outerHome live lowExp highExp outerLast guide lowDecode ∧
    C.zero=texActualFirstDirectZeroThirteenBankMaterial
      (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) hp hd hh hr hg guide slotLow := by
  exact ⟨rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
