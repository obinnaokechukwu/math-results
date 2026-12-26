module
public import WindowTexActualSelectedFullStartupOuterArithmeticHighMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Two witnesses for the first physical occurrence of the same
mode in the same deterministic actual run have the same clock. -/
theorem texActualSelectedSameFirstStopClockMaterial {q : Nat}
    (mode : Nat→Fin q) (stop : Fin q) (a b : Nat)
    (firstA : ∀ t<a,mode t≠stop) (atA : mode a=stop)
    (firstB : ∀ t<b,mode t≠stop) (atB : mode b=stop) : a=b := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact firstB a h atA
  · exact firstA b h atB

/-- Actual new stamped outer raw projection transports the
previously produced arithmetic high from the same first-stop
clock of the old raw-banked execution. Outer guide payloads are
intentionally not asserted equal. -/
theorem texActualSelectedStampedStartupArithmeticHighAlignmentMaterial {q a b p g : Nat}
    (hg : 0<g) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (old : Nat→Configuration q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (stamp : Configuration q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (stop : Fin q) (oldTime actualTime : Nat) (Bc : Int)
    (oldFirst : ∀ t<oldTime,(old t).state≠stop) (oldStop : (old oldTime).state=stop)
    (actualFirst : ∀ t<actualTime,(old t).state≠stop) (actualStop : (old actualTime).state=stop)
    (rawEqual : stationarySlotOld (texEpochRecordGuidePos hg) (stamp.tapeB (Bc-2))=
      stationarySlotOld (texEpochRecordGuidePos hg) ((old actualTime).tapeB (Bc-2)))
    (oldHigh : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) ((old oldTime).tapeB (Bc-2)))))=true) :
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (stamp.tapeB (Bc-2)))))=true := by
  have clock:=texActualSelectedSameFirstStopClockMaterial (fun t=>(old t).state) stop
    oldTime actualTime oldFirst oldStop actualFirst actualStop
  rw [rawEqual,←clock]
  exact oldHigh

end TwoTapes.Physical.Preparation
