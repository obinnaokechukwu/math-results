module
public import WindowTexFixedActualSecondCountCodec
public import WindowTexPreparedLiftSixBank

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original child's header observations, including the token
pair, separate first/last flag pair, and caller return opcode. These
are literal fields in the chosen fixed B carrier, not inferred from
its eventual returned state. -/
def texRefinedActualLocalHeaderObservation {a p : Nat}
    (hbody : 0<2*(p*(UnitRulerB a)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB a))))
    (w : Fin (UnitRulerB (TexChildHeaderAlphabet (2*(p*(UnitRulerB a)))))) :
    Fin 4 × Fin 4 × Fin 4 :=
  (unitRulerBits (unitRulerOld hret w),texHeaderFlags hbody (unitRulerOld hret w),unitRulerBits w)

/-- Physical second-ruler replacement retains the exact independent
actual header/return fields, including the selected scanned cell. -/
theorem texRefinedActualSecondReplaceHoldsHeader {b p : Nat}
    (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) (v : Fin (ConsumedPackedB b)) :
    texRefinedActualLocalHeaderObservation hbody hret (texFixedSecondBReplace hb hp hB hbody hret w v)=
      texRefinedActualLocalHeaderObservation hbody hret w := by
  unfold texFixedSecondBReplace
  dsimp only
  obtain ⟨_,_,_,_,flags,token,opcode⟩ := texPreparedChildReplaceRawBBankFields hB hp hbody hret w _
  unfold texRefinedActualLocalHeaderObservation
  rw [token,flags,opcode]

/-- Actual corrected first exponent shelf lives in a separate field
from second-count and arithmetic writers. Its observation is exactly
the physical live, first and last bits, not the entire raw word. -/
def texRefinedActualShortShelfObservation {p b : Nat}
    (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) : Bool × Bool × Bool :=
  let Q := texFixedSecondFirstShortShelf hb hp hB hbody hret w
  (unaryShortShelfActive hb Q,unaryShortShelfFirst Q,unaryShortShelfLast Q)

/-- Physical second-ruler replacement retains the exact independent
actual corrected short-shelf live/first/last, including the scanned cell. -/
theorem texRefinedActualSecondReplaceHoldsShortShelf {b p : Nat}
    (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w : Fin (TexFixedSecondFullB p b)) (v : Fin (ConsumedPackedB b)) :
    texRefinedActualShortShelfObservation hb hp hB hbody hret (texFixedSecondBReplace hb hp hB hbody hret w v)=
      texRefinedActualShortShelfObservation hb hp hB hbody hret w := by
  obtain ⟨live,first,last⟩ := texFixedSecondBReplaceKeepsActualShortBits hb hp hB hbody hret w v
  unfold texRefinedActualShortShelfObservation
  dsimp only
  rw [live,first,last]

end TwoTapes.Physical.Preparation
