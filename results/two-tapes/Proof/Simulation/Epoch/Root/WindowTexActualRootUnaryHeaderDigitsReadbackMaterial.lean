module
public import WindowTexActualRootUnaryHeaderCodecMaterial
public import WindowTexActualEpochRootRecordEndSetterMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Only the actual exponent header digits, not the record data
inside the full header carrier. The header survives the real
root data load and the independent RecordEnd author. -/
def texActualRootUnaryHeaderDigitsMaterial {p b h : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (w : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) : Bool×Fin 4 :=
  (texActualSharedUnitTokenMaterial hr (texEpochRecordGuidePos hg) w,
    texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg w))

theorem texActualRootUnaryHeaderDigitsOfReadbackMaterial {p b h : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (x y : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (held : (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) x).2=
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr (texEpochRecordGuidePos hg) y).2) :
    texActualRootUnaryHeaderDigitsMaterial hd hr hg x=texActualRootUnaryHeaderDigitsMaterial hd hr hg y :=by
  have tok : unitRulerBits (texActualRootUnaryHeaderReadMaterial hr hg x)=
      unitRulerBits (texActualRootUnaryHeaderReadMaterial hr hg y):=congrArg (fun q=>q.2.2.2.1) held
  have flags : texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg x)=
      texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg y):=congrArg (fun q=>q.2.2.2.2) held
  exact Prod.ext (congrArg (fun z=>decide (z=(1:Fin 4))) tok) flags

theorem texActualRootUnaryHeaderDigitsOfEndHeldMaterial {p b h : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (x y : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (held : texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg x=
      texActualEpochRootRecordEndHeldMaterial hp hd hh hr hg y) :
    texActualRootUnaryHeaderDigitsMaterial hd hr hg x=texActualRootUnaryHeaderDigitsMaterial hd hr hg y :=by
  have tok : unitRulerBits (texActualRootUnaryHeaderReadMaterial hr hg x)=
      unitRulerBits (texActualRootUnaryHeaderReadMaterial hr hg y):=congrArg (fun q=>q.2.2.2.2.1) held
  have flags : texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg x)=
      texHeaderFlags hd (texActualRootUnaryHeaderReadMaterial hr hg y):=congrArg (fun q=>q.2.2.2.2.2) held
  exact Prod.ext (congrArg (fun z=>decide (z=(1:Fin 4))) tok) flags

end TwoTapes.Physical.Preparation
