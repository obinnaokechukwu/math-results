module
public import WindowTexActualLateCodeThreeWriterBControlsMaterial
public import WindowTexActualLateNextStageBChartsFromCustodyMaterial
public import WindowTexActualSelectedCodeThreeBranchChartsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual nonfirst slot's measured repaint, writer and branch
clocks reach the next physical configuration. The real repaint gives
the canonical A allocation chart; measured writer raw custody and
the actual branch's oldWord/exterior and delimiter fields preserve
all original parent B inputs for the next strict child. The body may
change record data, so no false raw oldWord equality across the
writer is asserted. -/
theorem texActualLateCodeThreeNextPhysicalChartCompanionMaterial {Q qa p a b h k:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hg:0<h) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (before:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (allocated:Configuration qa (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (paintPaid codePaid branchPaid:Nat)
    (A1 maxA Bp Bc ALo B0:Int) (m s L u e:Nat) (sp:0<s) (up:0<u) (strict:e≤s)
    (arithEnd:ALo+Int.ofNat (u-1)=Bc-2)
    (separate:Bp+Int.ofNat s+Int.ofNat (4*L)<ALo)
    (center:Fin k→Nat) (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let painted:=run S before paintPaid
    let writer:=run S painted codePaid
    let next:=run S writer branchPaid
    let low:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let homeA:=fun w=>texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    (∀ z,low (painted.tapeA z)=low (allocated.tapeA z)) →
    (∀ z,A1≤z → z≤maxA → homeA (painted.tapeA z)=decide (z=A1)) →
    (∀ i<m,let w:=stationarySlotOld gr (painted.tapeB (B0+Int.ofNat i));
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m)) →
    (∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (painted.tapeB z)=
      if z=Bp ∨ z=Bc-1 then 1 else 0) →
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr
      (painted.tapeB (Bp+Int.ofNat i))))=decide (i+1=s)) →
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (painted.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) →
    (∀ z,stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (writer.tapeA z))=
      stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (painted.tapeA z))) →
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (writer.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (painted.tapeB z))) →
    (∀ z,(∀ j i,i<4*m+1 → z≠Bp+Int.ofNat s+Int.ofNat (center j-2*m+i)) → writer.tapeB z=painted.tapeB z) →
    next.tapeA=writer.tapeA →
    (∀ z,F.oldWord (next.tapeB z)=F.oldWord (writer.tapeB z)) →
    (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→next.tapeB z=writer.tapeB z) →
    (∀ i<u,let w:=next.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) →
    (∀ z,low (next.tapeA z)=low (allocated.tapeA z)) ∧
    (∀ z,A1≤z → z≤maxA → homeA (next.tapeA z)=decide (z=A1)) ∧
    (∀ i<u,let w:=next.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr (next.tapeB (Bc-2)))))=true ∧
    (∀ i<m,let w:=stationarySlotOld gr (next.tapeB (B0+Int.ofNat i));
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m)) ∧
    (∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (next.tapeB z)=
      if z=Bp ∨ z=Bc-1 then 1 else 0) ∧
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr
      (next.tapeB (Bp+Int.ofNat i))))=decide (i+1=s)) ∧
    ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (next.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e) := by
  intro gr F painted writer next low homeA paintLow paintHome oldShort oldGuide oldHeader corrected oldA controls outside
    branchA branchOld branchOutside branchRuler
  have rightChart (z:Int)(lo:Bp+Int.ofNat s≤z)(hi:z≤Bc-1):
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (painted.tapeB z)=1)=decide (z=Bc-1):=by
    have sp' :0<Int.ofNat s:=Int.ofNat_lt.mpr sp
    have above:Bp≤z:=by omega
    have away:z≠Bp:=by omega
    rw [oldGuide z above hi]
    by_cases hit:z=Bc-1
    · simp [hit]
    · simp [hit,away]
  obtain ⟨nav,_,_,_⟩:=texActualSelectedCodeThreeBranchChartsMaterial hN hw ha hA hp hg h0 hc hb hB hd hh hr painted writer
    (Bp+Int.ofNat s) Bc ALo m L u center left right separate oldA controls outside rightChart
  obtain ⟨writerShort,writerGuide,rawHeader⟩:=texActualLateCodeThreeWriterBControlsMaterial hg h0 hc hb hp hB hd hh hr
    painted.tapeB writer.tapeB Bp Bc B0 m s center controls outside oldShort oldGuide
  have writerHeader (i:Nat)(hi:i<s):(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr
      (writer.tapeB (Bp+Int.ofNat i))))=decide (i+1=s):=by
    rw [rawHeader i hi]
    exact oldHeader i hi
  have writerShelf (i:Nat)(hi:i<e):let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (writer.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e):=by
    dsimp only
    rw [rawHeader i (hi.trans_le strict)]
    exact corrected i hi
  have headerBranch (i:Nat)(hi:i<s):next.tapeB (Bp+Int.ofNat i)=writer.tapeB (Bp+Int.ofNat i):=by
    apply branchOutside
    intro j hj eq
    have ilt:Int.ofNat i<Int.ofNat s:=Int.ofNat_lt.mpr hi
    have nn:0≤Int.ofNat j:=Int.natCast_nonneg _
    have nnL:0≤Int.ofNat (4*L):=Int.natCast_nonneg _
    omega
  have hiNow (i:Nat)(hi:i<u):F.hi (next.tapeB (ALo+Int.ofNat i))=decide (i+1=u):=(branchRuler i hi).2
  obtain ⟨ah,sh,guideNow,hdr,shelf⟩:=texActualLateNextStageBChartsFromCustodyMaterial hg h0 hc hb hp hB hd hr
    writer.tapeB next.tapeB Bp Bc ALo B0 u m s e up strict arithEnd headerBranch
    branchOld hiNow writerShort writerGuide writerHeader writerShelf
  refine ⟨?_,?_,branchRuler,ah,sh,guideNow,hdr,shelf⟩
  · intro z
    rw [branchA]
    exact (congrArg (fun w=>rulerLowBit (unitRulerBits w)) (nav z)).trans (paintLow z)
  · intro z lo hi
    rw [branchA]
    exact (congrArg (texSelectedAllocatorRawOrigin ha0) (nav z)).trans (paintHome z lo hi)

end TwoTapes.Physical.Preparation
