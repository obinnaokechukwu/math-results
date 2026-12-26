module
public import WindowTexActualSelectedStampedStartupArithmeticHighAlignmentMaterial
public import WindowTexActualR6CleanStampedFullStartupProjectionMaterial
public import WindowTexActualBpIngressProtectedFieldsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuinely produced rightmost arithmetic high on the
actual old full startup is transported through the same old
first-stop clock, the new clean stamped raw projection, actual
A-home/corner B echo and the measured Bp protected tuple. The
new outer marker payload is not identified with the old payload. -/
theorem texActualSelectedCleanStampedBpArithmeticHighMaterial {q a p b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (raw : Table q a (TexFixedArithFullB p b))
    (seed : Configuration q (2*a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (stop : Fin q) (oldTime actualTime : Nat) (Bc : Int)
    (before after : Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let old:=run (texActualSelectedOuterStartupTable hg raw) seed
    let stamp:=run (texActualR6CleanStampedFullStartupMaterial D hg raw) seed
    let gr:=texEpochRecordGuidePos hg
    (∀ t<oldTime,(old t).state≠stop) → (old oldTime).state=stop →
    (∀ t<actualTime,(old t).state≠stop) → (old actualTime).state=stop →
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld gr ((old oldTime).tapeB (Bc-2)))))=true →
    before=(stamp actualTime).tapeB →
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (after z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (before z)) →
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
      (stationarySlotOld gr (after (Bc-2)))))=true := by
  intro old stamp gr oldFirst oldStop actualFirst actualStop oldHigh beforeEq held
  have rawEq : stationarySlotOld gr ((stamp actualTime).tapeB (Bc-2))=
      stationarySlotOld gr ((old actualTime).tapeB (Bc-2)) :=
    (texActualR6CleanStampedFullStartupProjectionMaterial D hg raw seed actualTime).2.2.2.2.2 (Bc-2)
  have high:=texActualSelectedStampedStartupArithmeticHighAlignmentMaterial hg hc hb hp hB hd hr
    old (stamp actualTime) stop oldTime actualTime Bc oldFirst oldStop actualFirst actualStop rawEq oldHigh
  have prior : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr
    (stationarySlotOld gr (before (Bc-2)))))=true := by
    rw [beforeEq]
    exact high
  have bitField:=congrArg (fun v=>v.2.2.2.2.2.1) (held (Bc-2))
  change unitRulerBits (texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr (after (Bc-2))))=
    unitRulerBits (texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr (before (Bc-2)))) at bitField
  exact (congrArg rulerHighBit bitField).trans prior

end TwoTapes.Physical.Preparation
