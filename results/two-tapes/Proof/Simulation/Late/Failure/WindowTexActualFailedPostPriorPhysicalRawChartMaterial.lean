module
public import WindowTexActualMirrorRawShortShelfHeaderFactorMaterial
public import WindowTexActualConcreteCountdownNormalizedObserversMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexActualMovingStageObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual measured countdown reset, wall, writeback, decision
and failed-home read-only phases preserve the original independent
physical chart. The countdown normalized oldWord is the real lens,
the wall preserves raw inner B, and writeback preserves mirror raw
control and protected A; decision/home echo all tapes. This derives
navigation/short/shelf/header/chart rather than asserting whole raw
B or record data preservation through the writeback. -/
theorem texActualFailedPostPriorPhysicalRawChartMaterial
    {p a b h k gamma:Nat}
    (kp:0<k) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hg:0<h) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E:Fin p≃TexOriginalLogicalRecord k gamma)
    (baseA wallA writtenA flagA:Int→Fin (TexActualSuccessShiftA p a))
    (baseB resetB wallB writtenB flagB:Int→Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (wallAecho:wallA=baseA) (flagAecho:flagA=writtenA)
    (writeA:∀ z,texEpochIncomingSlotProtected hp (writtenA z)=texEpochIncomingSlotProtected hp (wallA z))
    (flagBecho:flagB=writtenB) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let G:=texCanonicalActualCountdownLens kp hg h0 hc hb hp hB hd hh hr E
    (∀ z,G.oldWord (resetB z)=G.oldWord (baseB z)) →
    (∀ z,stationarySlotOld gr (wallB z)=stationarySlotOld gr (resetB z)) →
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (writtenB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (wallB z))) →
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (flagA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (baseA z)) ∧
    ∀ z,F.digit (flagB z)=F.digit (baseB z) ∧ F.lo (flagB z)=F.lo (baseB z) ∧ F.hi (flagB z)=F.hi (baseB z) ∧
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (flagB z)=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (baseB z) ∧
      texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr (flagB z))=
        texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr (baseB z)) ∧
      texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (flagB z))=
        texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (baseB z)) ∧
      (texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (flagB z)))=
        (texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (baseB z))) := by
  intro gr F G resetHeld wallHeld writeB
  refine ⟨?_,?_⟩
  · intro z
    rw [flagAecho]
    have nav:texActualMovingStageNavReadMaterial hN hw ha hA hp (writtenA z)=
        texActualMovingStageNavReadMaterial hN hw ha hA hp (wallA z):=
      (texActualMovingStageObserversHeldMaterial hN hw ha hA hp (writtenA z) (wallA z) (writeA z)).2.1
    rw [wallAecho] at nav
    exact nav
  · intro z
    have normal:=texActualConcreteCountdownNormalizedObserversMaterial kp hg h0 hc hb hp hB hd hh hr E
      (resetB z) (baseB z) (resetHeld z)
    have mirrorSame:texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (flagB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (baseB z)):=by
      rw [flagBecho]
      exact (writeB z).trans ((congrArg (texEpochMirrorRawControl hp hd hh hr) (wallHeld z)).trans
        normal.2.2.2.2.2.2.2.2.1)
    obtain ⟨digit,lo,hi,guide⟩:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr
      (flagB z) (baseB z) mirrorSame
    obtain ⟨short,shelf,header⟩:=texActualMirrorRawShortShelfHeaderFactorMaterial hg hb hp hB hd hh hr
      (flagB z) (baseB z) mirrorSame
    exact ⟨digit,lo,hi,guide,short,shelf,header⟩

end TwoTapes.Physical.Preparation
