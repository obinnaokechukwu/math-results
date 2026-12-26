module
public import WindowPhysicalUnitRulerCodec
public import WindowTexFixedArithBReserve
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal B short ruler digits on the current selected full B
carrier. Separate projection eliminates packed alphabet inference
from the measured physical reset statement. -/
def texActualFirstReturnSelectedBShortWordMaterial {p b g : Nat}
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) : Fin (ConsumedPackedB (TexFixedArithBase b)) :=
  texFixedSecondBRead (p:=p) (b:=TexFixedArithBase b) hb hp hB hd hr
    (stationarySlotOld (p:=TexEpochRecordGuideSize g) (h:=TexFixedArithFullB p b) (texEpochRecordGuidePos hg) w)

def texActualFirstReturnSelectedBShortBitsMaterial {p b g : Nat}
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) : Fin 4 :=
  unitRulerBits (b:=UnitRulerB (TexFixedArithBase b))
    (texActualFirstReturnSelectedBShortWordMaterial (p:=p) (b:=b) (g:=g) hb hp hB hd hr hg w)

end TwoTapes.Physical.Preparation
