module
public import WindowTexActualLateStationCausalInvariantMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The canonical actual late chart at the terminal index cannot be
a live chart. Its concrete returned state, heads and zero counter
come from the terminal disjunct of that very attained chart. -/
theorem texActualLatePhysicalChartTerminalMaterial {Q qa p a b h:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hg:0<h) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (liveMode returned:Fin Q) (allocated:Configuration qa (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (A1 maxA Bp Bc B0 ALo:Int) (s e K m u:Nat)
    (station:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (chart:TexActualLatePhysicalChartMaterial ha0 hN hw ha hA hp hg h0 hc hb hB hd hr
      liveMode returned allocated A1 maxA Bp Bc B0 ALo s e K m u (2^u) station) :
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    station.state=returned ∧ station.headA=A1 ∧ station.headB=Bp ∧
    texSlotCounterValue u (fun i=>F.digit (station.tapeB (ALo+Int.ofNat i)))=0 := by
  intro F
  rcases chart with live | done
  · exact False.elim (Nat.lt_irrefl _ live.1)
  · exact done.2

end TwoTapes.Physical.Preparation
