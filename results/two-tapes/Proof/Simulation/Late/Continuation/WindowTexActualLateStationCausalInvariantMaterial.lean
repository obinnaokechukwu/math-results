module
public import WindowTexActualCausalMeasuredFrameSlotFoldMaterial
public import WindowTexActualLateCodeThreeNextPhysicalChartCompanionMaterial
public import WindowTexActualSharedUnitSelectedEndpointObserverMaterial
public import WindowTexActualVirtualRunBlockMaterial
public import WindowTexActualOriginalRunEventClocksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- A reached physical late-state packet, not a sequence of future
states. Its wrapped Work state and current virtual record stay tied
to the very same physical configuration and controller clocks. -/
structure TexActualLateFramePacketMaterial (q v a b k g:Nat) where
  cfg : Configuration q a b
  ctrl : Fin v
  ordinal : Nat
  coin : Nat
  cursor : Nat
  latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))
  logical : TexActualVirtualRecordMaterial k g

def texActualLateFramePacketWrapMaterial {q u v a b k g:Nat}
    (x:TexActualLateFramePacketMaterial q v a b k g) :
    TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g)) (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)):=
  texActualNonrootPhysicalWrap (u:=u) x.cfg x.ctrl x.ordinal x.coin x.cursor x.latch

/-- Live exact chart or actual completed endpoint. All raw chart
fields come from the physical allocating/authoring trajectories; the
logical lane count and original parent record are unchanged. The
terminal case is the real shared returned control at both parent
homes and actual overflow digit zero. -/
def TexActualLatePhysicalChartMaterial {Q qa p a b h:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hg:0<h) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (liveMode returned:Fin Q) (allocated:Configuration qa (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (A1 maxA Bp Bc B0 ALo:Int) (s e K m u j:Nat)
    (station:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)):Prop:=
  let gr:=texEpochRecordGuidePos hg
  let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
  let low:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let homeA:=fun w=>texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
  ((j<2^u) ∧ station.state=liveMode ∧ station.headA=A1+Int.ofNat (j*(K*m)) ∧ station.headB=ALo ∧
    texSlotCounterValue u (fun i=>F.digit (station.tapeB (ALo+Int.ofNat i)))=j ∧
    (∀ z,low (station.tapeA z)=low (allocated.tapeA z)) ∧
    (∀ z,A1≤z→z≤maxA→homeA (station.tapeA z)=decide (z=A1)) ∧
    (∀ i<u,let w:=station.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr (station.tapeB (Bc-2)))))=true ∧
    (∀ i<m,let w:=stationarySlotOld gr (station.tapeB (B0+Int.ofNat i));
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m)) ∧
    (∀ z,Bp≤z→z≤Bc-1→texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (station.tapeB z)=if z=Bp ∨ z=Bc-1 then 1 else 0) ∧
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i))))=decide (i+1=s)) ∧
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (station.tapeB (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e))) ∨
  (j=2^u ∧ station.state=returned ∧ station.headA=A1 ∧ station.headB=Bp ∧
    texSlotCounterValue u (fun i=>F.digit (station.tapeB (ALo+Int.ofNat i)))=0)

/-- The exact late-frame logical/physical invariant. The prior virtual
prefix is actual on the original source interval, so the next true
center follows from it; the current persistent frame and canonical
recordLeft are independent of the virtual symbol/marked chart. -/
def TexActualLateStationCausalInvariantMaterial {Q uUnit v a b k g:Nat}{OB:Type}
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (parentCursor parentOrdinal L m j:Nat) (D0:Int)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB) (recordLeft:Fin b→Bool)
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit v k g)) (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (parentEntry:TexActualVirtualRecordMaterial k g)
    (fence:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit v k g)) (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))→Prop)
    (physicalChart:Nat→Configuration Q a b→Prop)
    (x:TexActualLateFramePacketMaterial Q v a b k g):Prop:=
  let wrapped:=texActualLateFramePacketWrapMaterial (u:=uUnit) x
  x.cursor=parentCursor+j*m ∧ x.ordinal=parentOrdinal+j*m ∧
  (∃ rows,texActualVirtualRun source (j*m) parentCursor parentEntry=some (x.logical,rows)) ∧
  TexActualVirtualStationaryColumns L read marked (fun i=>x.cfg.tapeB (D0+Int.ofNat i.val)) parentEntry x.logical ∧
  fence wrapped ∧
  (∀ i≤4*L,stationaryB (wrapped.work.tape (1,D0+Int.ofNat i))=stationaryB (origin.work.tape (1,D0+Int.ofNat i))) ∧
  (∀ i≤4*L,recordLeft (x.cfg.tapeB (D0+Int.ofNat i))=decide (i=0)) ∧
  physicalChart j x.cfg

/-- Update this actual invariant only after a genuinely measured
causal edge has reached its concrete successor. Exact next physical
charts are the measured companion; the other fields follow from
the same Work/events and independent stationary/RecordLeft receipts.
The next virtual prefix and date are proved, never supplied. -/
theorem texActualLateStationCausalInvariantCarryMaterial {Q uUnit v a b k g:Nat}{OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl Q uUnit v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (parentCursor parentOrdinal L m j:Nat) (D0:Int)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB) (recordLeft:Fin b→Bool)
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit v k g)) (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (parentEntry:TexActualVirtualRecordMaterial k g)
    (fence:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q uUnit v k g)) (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))→Prop)
    (physicalChart:Nat→Configuration Q a b→Prop)
    (x y:TexActualLateFramePacketMaterial Q v a b k g)
    (d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g))
    (inv:TexActualLateStationCausalInvariantMaterial (uUnit:=uUnit) source parentCursor parentOrdinal L m j D0 read marked stationaryB recordLeft
      origin parentEntry fence physicalChart x) :
    let xw:=texActualLateFramePacketWrapMaterial (u:=uUnit) x
    let yw:=texActualLateFramePacketWrapMaterial (u:=uUnit) y
    let paid:=d.prePaid+2+d.postPaid+d.childPaid
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid xw=some (yw,d.rows) →
    texActualVirtualRun source m x.cursor x.logical=some (y.logical,d.reports) →
    texActualExpectedEvents source x.cursor d.reports=some (texActualPhysicalEventTrace d.rows) →
    (∀ t≤paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t xw=some (z,rs)→fence z) →
    TexActualVirtualStationaryColumns L read marked (fun i=>y.cfg.tapeB (D0+Int.ofNat i.val)) parentEntry y.logical →
    (∀ i≤4*L,stationaryB (yw.work.tape (1,D0+Int.ofNat i))=stationaryB (xw.work.tape (1,D0+Int.ofNat i))) →
    (∀ i≤4*L,recordLeft (y.cfg.tapeB (D0+Int.ofNat i))=recordLeft (x.cfg.tapeB (D0+Int.ofNat i))) →
    physicalChart (j+1) y.cfg →
    TexActualLateStationCausalInvariantMaterial (uUnit:=uUnit) source parentCursor parentOrdinal L m (j+1) D0 read marked stationaryB recordLeft
      origin parentEntry fence physicalChart y := by
  intro xw yw paid work virtual events allFence chart stationKeep leftKeep physical
  obtain ⟨cur,ord,⟨priorRows,prior⟩,_chart,_fence,station0,left0,_physical⟩:=inv
  have nextRun:texActualVirtualRun source m (parentCursor+j*m) x.logical=some (y.logical,d.reports):=by rw [←cur]; exact virtual
  have joined:=texActualVirtualRunJoin source (j*m) m parentCursor parentEntry x.logical y.logical priorRows d.reports prior nextRun
  rw [←Nat.succ_mul] at joined
  have len: d.reports.length=m:=(texActualVirtualRunLengthAndHeadEnvelope source m x.cursor x.logical y.logical d.reports virtual).1
  obtain ⟨inc,reply⟩:=texActualExpectedEventCounts source x.cursor d.reports (texActualPhysicalEventTrace d.rows) events
  obtain ⟨nextCur,nextOrd⟩:=texActualOriginalRunEventClocks P source coins paid xw yw d.rows work
  change y.cursor=x.cursor+texActualEventIntakeCount (texActualPhysicalEventTrace d.rows) at nextCur
  change y.ordinal=x.ordinal+texActualEventReplyCount (texActualPhysicalEventTrace d.rows) at nextOrd
  rw [inc,len,cur] at nextCur
  rw [reply,len,ord] at nextOrd
  have curExact:y.cursor=parentCursor+(j+1)*m:=by rw [Nat.succ_mul]; omega
  have ordExact:y.ordinal=parentOrdinal+(j+1)*m:=by rw [Nat.succ_mul]; omega
  refine ⟨curExact,ordExact,⟨priorRows++d.reports,joined⟩,chart,allFence paid le_rfl yw d.rows work,?_,?_,physical⟩
  · intro i hi
    exact (stationKeep i hi).trans (station0 i hi)
  · intro i hi
    exact (leftKeep i hi).trans (left0 i hi)

end TwoTapes.Physical.Preparation
