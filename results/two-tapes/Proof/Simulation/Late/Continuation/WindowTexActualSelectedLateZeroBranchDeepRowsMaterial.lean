module
public import WindowTexActualLateDirectBranchFullARowsMaterial
public import WindowTexActualR6SelectedLateRangeTwoConcreteBanksMaterial
public import WindowTexActualMovingStageObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected positive32 and zero10 branch rows preserve
the real deepest permanent A. Positive donor-protected tuple
contains the literal deep header body, and the zero table echoes A. -/
theorem texActualSelectedLateZeroBranchDeepRowsMaterial {p a b h g:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (h0:0<a) (hp:0<p) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h) (kp:0<W.lanes)
    (E:Fin p≃TexOriginalLogicalRecord W.lanes g) :
    let C:=texActualR6SelectedLateRangeTwoConcreteBanksMaterial W hp hN hw ha hA b0 hc hb hB hd hh hr hg kp E
    let obs:=fun w:Fin (2*TexSelectedAllocatorFullA p a)=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    ∀ q x y,obs (C.zero q x y).writeA=obs x := by
  intro C obs
  let A:=2*TexSelectedAllocatorFullA p a
  let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
  let gr:=texEpochRecordGuidePos hg
  let guide:=fun w:Fin B=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=(1:Fin 2))
  let lowDecode:=fun (t:Fin 2×Fin 2×Fin 2×Fin p×Fin (TexActualDetectorDeepRawA a))=>
    rulerLowBit (unitRulerBits (unitRulerOld hN (unitRulerOld hw (unitRulerOld ha t.2.2.2.2))))
  let slotLow:=fun w:Fin A=>lowDecode (texActualDonorProtectedMaterial hp hA w)
  let zero:=texActualLateDirectZeroTenBankMaterial (h:=TexActualDetectorDeepRawA a) hp hd hh hr hg guide slotLow
  have zeroEq:C.zero=zero:=rfl
  have zeroRows:=texActualLateDirectZeroBranchFullARowsMaterial hp hd hh hr hg guide slotLow
  intro q x y
  rw [zeroEq]
  exact congrArg obs (zeroRows q x y)

end TwoTapes.Physical.Preparation
