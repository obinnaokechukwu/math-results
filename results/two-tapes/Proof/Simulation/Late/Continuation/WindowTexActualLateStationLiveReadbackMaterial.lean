module
public import WindowTexActualLateStationCausalInvariantMaterial
public import WindowTexActualLateCodeThreeAllocatedSlotLowMaterial
public import WindowTexActualLatePostStationCanonicalGuideChartsMaterial
public import WindowTexActualLateCodeThreeParentCenterFromPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Decode only the genuinely attained next late-slot physical chart.
The next actual center uses the real source prefix, not a chosen
future virtual record. The allocation low and B home/readback charts
are consequences of the retained physical allocation and actual raw
guide chart. -/
theorem texActualLateStationLiveReadbackMaterial {Q qa p a b h k g:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hg:0<h) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (liveMode returned:Fin Q)
    (allocatedSeed:Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (allocated:Configuration qa (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (A1 maxA Bp Bc B0 ALo maxB:Int) (s e K m u j L:Nat)
    (station:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (putFirst putLater:Fin (TexActualSuccessShiftA p a)→Bool→Bool→Fin (TexActualSuccessShiftA p a))
    (guides:TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (base:allocatedSeed.headA=A1) (live:j<2^u) (sp:0<s)
    (separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo) (arithLo:ALo≤Bc-2) (maxBound:maxB≤Bc-2)
    (physical:TexActualLatePhysicalChartMaterial ha0 hN hw ha hA hp hg h0 hc hb hB hd hr
      liveMode returned allocated A1 maxA Bp Bc B0 ALo s e K m u j station)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (start:Nat) (parentEntry current:TexActualVirtualRecordMaterial k g) (rows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source (j*m) start parentEntry=some (current,rows))
    (remaining:j*m+m≤L)
    (read:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (chart:TexActualVirtualStationaryColumns L read marked (fun i=>station.tapeB (Bp+Int.ofNat s+Int.ofNat i.val)) parentEntry current) :
    let gr:=texEpochRecordGuidePos hg
    let low:=fun w:Fin (TexActualSuccessShiftA p a)=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let center:=fun l=>(Int.ofNat (2*L)+current.head l-parentEntry.head l).toNat
    (∀ w lo hi,low (putFirst w lo hi)=lo) →
    (∀ w lo hi,low (putLater w lo hi)=lo) →
    (∀ i<K*m,low (station.tapeA (station.headA+Int.ofNat i))=decide (i=0)) ∧
    (∀ l,2*m≤center l ∧ center l+2*m≤4*L ∧ texActualFixedRecordCoordinate parentEntry L (center l) l=current.head l) ∧
    (∀ i≤4*L,∀ l,marked (station.tapeB (Bp+Int.ofNat s+Int.ofNat i)) l=decide (i=center l)) ∧
    (∀ z,Bp≤z→z≤Bc-2→texActualSelectedLateCodeThreeOldHomeReadMaterial h0 hc hb hB
      (stationaryTaggedSlotOld hp (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (station.tapeB z)))))=decide (z=Bp)) ∧
    (∀ i≤s+4*L,texActualSelectedLateCodeThreeOldHomeReadMaterial h0 hc hb hB
      (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
        (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i)))))))=decide (i=0)) := by
  intro gr low center readFirst readLater
  unfold TexActualLatePhysicalChartMaterial at physical
  rcases physical with physical|finished
  · obtain ⟨_,_mode,headA,_headB,_value,heldLow,_origin,_ruler,_high,_short,rawGuide,_header,_shelf⟩:=physical
    have pose:station.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)):=by rw [base]; exact headA
    have lowChart:=texActualLateCodeThreeAllocatedSlotLowMaterial K m (2^u) j live putFirst putLater allocatedSeed allocated station guides low readFirst readLater pose
    have parentMarks:=texActualLateCodeThreeParentCenterFromPrefixMaterial source L m (j*m) start parentEntry current rows actual remaining read marked
      (fun i=>station.tapeB (Bp+Int.ofNat s+Int.ofNat i.val)) chart
    have homes:=texActualLatePostStationCanonicalGuideChartsMaterial hg h0 hc hb hp hB hd hh hr station.tapeB Bp Bc ALo maxB s L sp separate arithLo maxBound rawGuide
    refine ⟨?_,parentMarks.1,?_,homes.1,homes.2.1⟩
    · intro i hi
      exact (heldLow (station.headA+Int.ofNat i)).trans (lowChart i hi)
    · intro i hi l
      exact parentMarks.2 ⟨i,by omega⟩ l
  · omega
end TwoTapes.Physical.Preparation
