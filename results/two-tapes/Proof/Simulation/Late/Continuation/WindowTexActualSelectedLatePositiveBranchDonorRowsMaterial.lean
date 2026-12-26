module
public import WindowTexActualLateDirectBranchFullARowsMaterial
public import WindowTexActualR6SelectedLateRangeTwoConcreteBanksMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected positive32 and zero10 branch rows preserve
the real deepest permanent A. Positive donor-protected tuple
contains the literal deep header body, and the zero table echoes A. -/
theorem texActualSelectedLatePositiveBranchDonorRowsMaterial {p a b h g:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h) (kp:0<W.lanes)
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g)
    (T:Table 32 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (literal:T=(texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA b0 hc hb hB hd hh hr hg kp E).positive) :
    ∀ (q:Fin 32) (x:Fin (2*TexSelectedAllocatorFullA p a)) (y:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)),
      texActualDonorProtectedMaterial hp hA (T q x y).writeA=texActualDonorProtectedMaterial hp hA x := by
  let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
  let gr:=texEpochRecordGuidePos hg
  let home:=fun w:Fin (TexFixedArithFullB p b)=>
    decide (stationarySlotPayload (by decide : 0<2)
      (consumedPackedKeepB b0 (texFixedArithBRead hc hb hp hB hd hr w))=(1:Fin 2))
  let outerHome:=fun w:Fin B=>home (stationarySlotOld gr w)
  let headerLast:=fun w:Fin B=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr w))
  let guide:=fun w:Fin B=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=(1:Fin 2))
  let shelf:=fun w:Fin B=>texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr w)
  let live:=fun w=>unaryShortShelfActive hb (shelf w)
  let lowExp:=fun w=>unaryShortShelfFirst (shelf w)
  let highExp:=fun w=>unaryShortShelfLast (shelf w)
  let lowDecode:=fun (t:Fin 2×Fin 2×Fin 2×Fin p×Fin (TexActualDetectorDeepRawA a))=>
    rulerLowBit (unitRulerBits (unitRulerOld hN (unitRulerOld hw (unitRulerOld ha t.2.2.2.2))))
  let positive:=texActualLateDirectPositiveThirtyTwoBankMaterial hp hA hd hh hr hg outerHome live lowExp highExp headerLast guide lowDecode
  have literalEq:(texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA b0 hc hb hB hd hh hr hg kp E).positive=positive:=rfl
  have posEq:T=positive:=literal.trans literalEq
  have posRows:=texActualLateDirectPositiveBranchFullARowsMaterial hp hA hd hh hr hg outerHome live lowExp highExp headerLast guide lowDecode
  intro q x y
  have rowEq:(T q x y).writeA=(positive q x y).writeA:=congrArg (fun U:Table 32 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)=>(U q x y).writeA) posEq
  rw [rowEq]
  exact posRows q x y

end TwoTapes.Physical.Preparation
