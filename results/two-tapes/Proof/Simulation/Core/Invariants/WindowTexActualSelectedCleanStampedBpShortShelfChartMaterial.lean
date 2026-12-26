module
public import WindowTexActualSelectedFullStartupOuterShortShelfMaterial
public import WindowTexActualSelectedStampedStartupArithmeticHighAlignmentMaterial
public import WindowTexActualR6CleanStampedFullStartupProjectionMaterial
public import WindowTexActualSelectedBpIngressShortShelfChartMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual positive shelf at the old first allocator stop, same
clock clean stamped raw projection and actual protected Bp author. -/
theorem texActualSelectedCleanStampedBpShortShelfChartMaterial {q a p b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (raw : Table q a (TexFixedArithFullB p b))
    (seed : Configuration q (2*a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (stop : Fin q) (oldTime actualTime : Nat) (Bp : Int) (e : Nat)
    (before after : Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let old:=run (texActualSelectedOuterStartupTable hg raw) seed
    let stamp:=run (texActualR6CleanStampedFullStartupMaterial D hg raw) seed
    let gr:=texEpochRecordGuidePos hg
    let shelf:=texFixedSecondFirstShortShelf hb hp hB hd hr
    (∀ t<oldTime,(old t).state≠stop) → (old oldTime).state=stop →
    (∀ t<actualTime,(old t).state≠stop) → (old actualTime).state=stop →
    (∀ i<e,let w:=shelf (stationarySlotOld gr ((old oldTime).tapeB (Bp+Int.ofNat i)))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) →
    before=(stamp actualTime).tapeB →
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (after z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (before z)) →
    ∀ i<e,let w:=shelf (stationarySlotOld gr (after (Bp+Int.ofNat i)))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e) := by
  intro old stamp gr shelf oldFirst oldStop actualFirst actualStop oldChart beforeEq held
  have clock:=texActualSelectedSameFirstStopClockMaterial (fun t=>(old t).state) stop
    oldTime actualTime oldFirst oldStop actualFirst actualStop
  have rawBefore (z : Int) : stationarySlotOld gr (before z)=
    stationarySlotOld gr ((old actualTime).tapeB z) := by
    rw [beforeEq]
    exact (texActualR6CleanStampedFullStartupProjectionMaterial D hg raw seed actualTime).2.2.2.2.2 z
  have prior : ∀ i<e,let w:=shelf (stationarySlotOld gr (before (Bp+Int.ofNat i)))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e) := by
    intro i hi
    rw [rawBefore,←clock]
    exact oldChart i hi
  exact texActualSelectedBpIngressShortShelfChartMaterial hg h0 hc hb hp hB hd hr before after held Bp e prior

end TwoTapes.Physical.Preparation
