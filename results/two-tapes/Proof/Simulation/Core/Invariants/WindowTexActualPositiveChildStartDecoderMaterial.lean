module
public import WindowTexChildHeaderPackedClassifier

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual positive first-token test on the fixed encoding. The caller
return digit is ignored, and its value cannot pose as a child token. -/
def texPositiveChildStartInReservedB {b : Nat} (hb : 0<b)
    (hr : 0<TexChildHeaderAlphabet b) (y : Fin (UnitRulerB (TexChildHeaderAlphabet b))) : Bool :=
  let H := texChildHeaderPackedWriter hb
  let w := unitRulerOld hr y
  H.token w && H.first w

theorem texPositiveChildStartInReservedBOfAuthored {b : Nat} (hb : 0<b)
    (hr : 0<TexChildHeaderAlphabet b) (y : Fin (UnitRulerB (TexChildHeaderAlphabet b)))
    (token : (texChildHeaderPackedWriter hb).token (unitRulerOld hr y)=true)
    (first : (texChildHeaderPackedWriter hb).first (unitRulerOld hr y)=true) :
    texPositiveChildStartInReservedB hb hr y=true := by
  simp [texPositiveChildStartInReservedB,token,first]

end TwoTapes.Physical.Preparation
