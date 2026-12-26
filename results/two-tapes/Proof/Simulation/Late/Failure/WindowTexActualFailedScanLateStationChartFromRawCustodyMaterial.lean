module
public import WindowTexActualLateStationCausalInvariantMaterial
public import WindowTexActualLateNextStageBChartsFromCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual failed-scan branch touches only the arithmetic counter.
Given the original attained flag state's physical chart and the
measured branch's exact raw preservation, the next live station
receives the full canonical physical chart, without assuming a
future chart. The real terminal branch is covered separately. -/
theorem texActualFailedScanLateStationChartFromRawCustodyMaterial
    {Q qa p a b h:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hg:0<h) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (liveMode returned:Fin Q)
    (allocated:Configuration qa (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (old next:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (A1 maxA Bp Bc B0 ALo:Int) (s e K m u j:Nat) (up:0<u) (strict:e≤s)
    (span:Bp+Int.ofNat s≤ALo) (arithEnd:ALo+Int.ofNat (u-1)=Bc-2) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let low:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let homeA:=fun w=>texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    (∀ z,low (old.tapeA z)=low (allocated.tapeA z)) →
    (∀ z,A1≤z → z≤maxA → homeA (old.tapeA z)=decide (z=A1)) →
    (∀ i<m,let w:=stationarySlotOld gr (old.tapeB (B0+Int.ofNat i));
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m)) →
    (∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (old.tapeB z)=
      if z=Bp ∨ z=Bc-1 then 1 else 0) →
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr
      (old.tapeB (Bp+Int.ofNat i))))=decide (i+1=s)) →
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (old.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) →
    next.tapeA=old.tapeA →
    (∀ z,F.oldWord (next.tapeB z)=F.oldWord (old.tapeB z)) →
    (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→next.tapeB z=old.tapeB z) →
    (∀ i<u,let w:=next.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) →
    j<2^u → next.state=liveMode → next.headA=A1+Int.ofNat (j*(K*m)) → next.headB=ALo →
    texSlotCounterValue u (fun i=>F.digit (next.tapeB (ALo+Int.ofNat i)))=j →
    TexActualLatePhysicalChartMaterial ha0 hN hw ha hA hp hg h0 hc hb hB hd hr liveMode returned allocated
      A1 maxA Bp Bc B0 ALo s e K m u j next := by
  intro gr F low homeA oldLow oldHome oldShort oldGuide oldHeader corrected heldA heldOld heldOutside marks live mode poseA poseB index
  have rawHeader (i:Nat)(hi:i<s):next.tapeB (Bp+Int.ofNat i)=old.tapeB (Bp+Int.ofNat i):=by
    apply heldOutside
    intro w hw0
    have lc:Int.ofNat i<Int.ofNat s:=Int.ofNat_lt.mpr hi
    have nonneg:0≤Int.ofNat w:=Int.natCast_nonneg _
    omega
  obtain ⟨arithHigh,shortNow,guideNow,headerNow,correctedNow⟩:=
    texActualLateNextStageBChartsFromCustodyMaterial hg h0 hc hb hp hB hd hr old.tapeB next.tapeB
      Bp Bc ALo B0 u m s e up strict arithEnd rawHeader heldOld (fun i hi=>(marks i hi).2)
      oldShort oldGuide oldHeader corrected
  unfold TexActualLatePhysicalChartMaterial
  left
  refine ⟨live,mode,poseA,poseB,index,?_,?_,marks,arithHigh,shortNow,guideNow,headerNow,correctedNow⟩
  · intro z
    rw [heldA]
    exact oldLow z
  · intro z lo hi
    rw [heldA]
    exact oldHome z lo hi

end TwoTapes.Physical.Preparation
