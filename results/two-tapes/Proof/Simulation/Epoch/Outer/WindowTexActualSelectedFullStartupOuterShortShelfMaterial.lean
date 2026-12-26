module
public import WindowTexActualSelectedOriginalQ0ThroughArithmeticWithHeaderAndBShortChartMaterial
public import WindowTexActualSelectedOriginalQ0ThroughDepositRewindShortShelfMaterial
public import WindowTexActualSelectedExpandedArithmeticAtFirstStopShortShelfMaterial
public import WindowTexActualSelectedShortShelfObservationReadbackMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedAllocatorHomeCharts
public import WindowTexActualSelectedAllocatorMountedAtArithmeticFirstStop
public import WindowTexActualSelectedFullStartupOuterHomeReady
public import WindowTexActualSelectedFullStartupOuterTable

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original physical entered q0 through actual placement, deposit,
rewind and fixed arithmetic author, all on the same concrete
expanded machine. The actual first cut is measured by the original
q0 provider and the entire old physical run retained on the new
machine. The arithmetic's additional two singleton class reads
are included in its literal absolute clock. -/
theorem texActualSelectedOriginalQ0ThroughArithmeticShortShelfMaterial {n a b r p : Nat}
    (ha0 : 0<a)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (parent : Table n (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedArithFullB p b))
    (gate : Fin n)
    (seed : Configuration (n+116) (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedArithFullB p b))
    (start k s : Nat) (positive : 0<s) (positiveE : 0<texShortExponent s)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB : Int→Prop) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let c:=run (phaseSpliceTable parent base gate (0:Fin 116)) seed start
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB a))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(k+2)*m)
    let q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    c.state=phaseSpliceOldMode 116 gate →
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((k+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    let localSeed:=phaseSpliceView (0:Fin 116) c
    ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let N:=146+(18+4*(k+1))+2+2+1+8
    let W:=texFixedActualOriginalExpandedWidthTableMaterial ha0 hc hw ha hb hA hr hp hs hinner hB hbody hret base k
    let initial:=texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed localSeed))
    let R:=run W initial
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let headerCut:=first+localPaid
    let placement:=4*(L+L)+1+(k+1)*(m+m)
    let cut:=headerCut+(placement+m+m)
    let _here:=R cut
    let T:=texActualSelectedExpandedArithmeticTable ha0 hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k
    let Q:=run T (phaseSpliceOldCfg 8 initial)
    let paid:=if e=0 then 2+s else u+u
    let final:=Q (cut+paid)
    (∀ t<cut+paid,(Q t).state≠phaseSpliceNewMode N (7:Fin 8)) ∧
    final.state=phaseSpliceNewMode N (7:Fin 8) ∧
    ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hbody hret (final.tapeB (c.headB+Int.ofNat i))
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧
      unaryShortShelfLast w=decide (i+1=e) := by
  intro base c raw U L e u m Bp B0 Bc q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant
    corridor deposit author localSeed
  obtain ⟨first,late,clock,_,_,earlier,stop,atA,atB,_,_,_,ink,long,short,width,_,_,_,hdr⟩ :=
    texFixedActualOriginalQ0ThroughDepositRewindWithHeaderFirstMaterial ha0 hc hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit
  refine ⟨first,late,clock,?_⟩
  intro N W initial R localPaid headerCut placement cut here T Q paid final
  let stopMode : Fin N:=⟨146+(18+4*(k+1))+2+1,by omega⟩
  have reached : here.state=stopMode := Fin.ext stop
  have before : ∀ t<cut,(R t).state≠stopMode := by
    intro t ht eq
    exact earlier t ht (congrArg Fin.val eq)
  have aPos : here.headA=c.headA := atA
  have bPos : here.headB=Bc-2 := atB
  obtain ⟨arithOwn,_,_⟩ := texActualSelectedArithmeticBLeaseFromPlacement s k positive Bp ownsB scratchB arithB
    corridor deposit author
  have bGrant : ∀ i<u,ownsB (texSelectedArithReverseAddress here.headB i) ∧
      arithB (texSelectedArithReverseAddress here.headB i) := by
    intro i hi
    rw [bPos]
    exact arithOwn i hi
  have aGrant : ∀ i<L,ownsA (here.headA+Int.ofNat i) := by
    intro i hi
    rw [aPos]
    exact (frameA i hi).1
  obtain ⟨_,_,sum,_,_,_⟩ := texActualSelectedArithmeticScale s positive
  change u+e=s at sum
  have widthEq : s-e=u := by omega
  have widthChart : 0<e → ∀ i<u,let w:=texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (here.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=u) := by
    intro pos i hi
    have got := width pos i (by rw [widthEq]; exact hi)
    change scratchA (unaryCountAddress c.headA i) ∧
      rulerLowBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (c.headA+Int.ofNat i))))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (c.headA+Int.ofNat i))))=decide (i+1=s-e) at got
    rw [widthEq] at got
    change rulerLowBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (here.headA+Int.ofNat i))))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (here.headA+Int.ofNat i))))=decide (i+1=u)
    rw [aPos]
    exact got.2
  obtain ⟨_,_,firstArith,finalMode,_,_,_,_,_,_⟩ :=
    texActualSelectedExpandedArithmeticAtFirstStop ha0 hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      base k initial cut s positive ownsA ownsB arithB reached before
      (fun i hi=>(long i hi).2) (fun i hi=>(short i hi).2) widthChart aGrant bGrant
  have shelfHeld:=texActualSelectedExpandedArithmeticAtFirstStopShortShelfMaterial ha0 hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    base k initial cut s positive ownsA ownsB arithB reached before
    (fun i hi=>(long i hi).2) (fun i hi=>(short i hi).2) widthChart aGrant bGrant
  obtain ⟨shelfFirst,_,_,_,_,shelfEarlier,shelfMode,shelfChart⟩ :=
    texActualSelectedOriginalQ0ThroughDepositRewindShortShelfMaterial ha0 hc hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive positiveE ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit
  let shelfTime:=shelfFirst+localPaid+(placement+m+m)
  have preShelf : ∀ t<shelfTime,(R t).state.val≠stopMode.val := shelfEarlier
  have modeShelf : (R shelfTime).state.val=stopMode.val := shelfMode
  have sameClock : shelfTime=cut := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with smaller|larger
    · exact earlier shelfTime smaller modeShelf
    · exact preShelf cut larger stop
  refine ⟨firstArith,finalMode,?_⟩
  intro i hi
  have native:=shelfChart i hi
  change unaryShortShelfActive hb (texFixedSecondFirstShortShelf hb hp hB hbody hret
    ((R shelfTime).tapeB (c.headB+Int.ofNat i)))=true ∧
    unaryShortShelfFirst (texFixedSecondFirstShortShelf hb hp hB hbody hret
      ((R shelfTime).tapeB (c.headB+Int.ofNat i)))=decide (i=0) ∧
    unaryShortShelfLast (texFixedSecondFirstShortShelf hb hp hB hbody hret
      ((R shelfTime).tapeB (c.headB+Int.ofNat i)))=decide (i+1=e) at native
  rw [sameClock] at native
  obtain ⟨live,firstFlag,lastFlag⟩:=native
  obtain ⟨holdLive,holdFirst,holdLast⟩:=texActualSelectedShortShelfObservationReadbackMaterial hb hp hB hbody hret
    (final.tapeB (c.headB+Int.ofNat i)) (here.tapeB (c.headB+Int.ofNat i)) (shelfHeld _)
  exact ⟨holdLive.trans live,holdFirst.trans firstFlag,holdLast.trans lastFlag⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original q0 entry through the retained measured arithmetic
cut and selected cyclic allocator. The expanded fixed machine uses
the very same entered local seed; the allocator's lease is the full
physical frame, not the earlier length L scratch grant. -/
theorem texActualSelectedOriginalQ0ThroughAllocatorShortShelfMaterial {n a b r p : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (parent : Table n (TexFixedSecondFullA r (UnitRulerB (ConsumedPackedB a))) (TexFixedArithFullB p b))
    (gate : Fin n)
    (seed : Configuration (n+116) (TexFixedSecondFullA r (UnitRulerB (ConsumedPackedB a))) (TexFixedArithFullB p b))
    (start k K s : Nat) (positive : 0<s) (positiveE : 0<texShortExponent s) (kPos : 0<K)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA : Int→Prop) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let c:=run (phaseSpliceTable parent base gate (0:Fin 116)) seed start
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(k+2)*m)
    let q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    c.state=phaseSpliceOldMode 116 gate →
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((k+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    (∀ i<K*L, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    let localSeed:=phaseSpliceView (0:Fin 116) c
    ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let N:=146+(18+4*(k+1))+2+2+1+8
    let initial:=texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed localSeed))
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let headerCut:=first+localPaid
    let placement:=4*(L+L)+1+(k+1)*(m+m)
    let cut:=headerCut+(placement+m+m)
    let T:=texActualSelectedExpandedArithmeticTable hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k
    let Q:=run T (phaseSpliceOldCfg 8 initial)
    let paid:=if e=0 then 2+s else u+u
    let final:=Q (cut+paid)
    let allocSeed:=phaseSpliceView (0:Fin 6) final
    let F := texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret
    let putFirst := texSelectedAllocatorNavPut ha0 hN hw ha hA hr true
    let putLater := texSelectedAllocatorNavPut ha0 hN hw ha hA hr false
    let lo := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerLowBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let hi := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerHighBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let ATable := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let nominal := (2^u-1)*texFrameSlotsRuntimeMoreTicks K u m+texFrameSlotsRuntimeLastTicks K u m
    let _endFrame := run ATable (texFrameSlotsCounterCfg K 0 allocSeed) nominal
    let entry:=texFrameSlotsCounterMode K (0:Fin 2) (0:Fin 6)
    let P:=phaseSpliceTable T ATable (phaseSpliceNewMode N (7:Fin 8)) entry
    let Full:=run P (phaseSpliceOldCfg (texFrameSlotsModeCount K) (phaseSpliceOldCfg 8 initial))
    ∃ allocPaid, 0<allocPaid ∧ allocPaid≤nominal ∧ nominal≤(K+11)*L ∧
    (∀ t<cut+paid+allocPaid,(Full t).state≠phaseSpliceNewMode (N+8) (texFrameSlotsPaidStop K)) ∧
    (Full (cut+paid+allocPaid)).state=phaseSpliceNewMode (N+8) (texFrameSlotsPaidStop K) ∧
    ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hbody hret ((Full (cut+paid+allocPaid)).tapeB (c.headB+Int.ofNat i));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧
      unaryShortShelfLast w=decide (i+1=e) := by
  intro base c raw U L e u m Bp B0 Bc q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant localSeed
  obtain ⟨first,late,clock,rest⟩ :=
    texActualSelectedOriginalQ0ThroughArithmeticWithHeaderAndBShortChartMaterial hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author
  refine ⟨first,late,clock,?_⟩
  intro N initial localPaid headerCut placement cut T Q paid final allocSeed F putFirst putLater lo hi ATable nominal endFrame entry P Full
  obtain ⟨_,_,firstArith,atArith,headA,headB,_,chart,_,_,shortChart,longChart,shortAChart,headerChart⟩ := rest
  have headASeed : allocSeed.headA=c.headA := headA
  have headBSeed : allocSeed.headB=texSelectedArithReverseAddress (Bc-2) (u-1) := headB
  obtain ⟨arithOwn,_,high⟩ := texActualSelectedArithmeticBLeaseFromPlacement s k positive Bp ownsB scratchB arithB
    corridor deposit author
  change Bc-2=B0+Int.ofNat (m-1) at high
  have align : allocSeed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1) := by
    rw [headBSeed]
    unfold texSelectedArithReverseAddress
    rw [high]
    omega
  have arithGrant : ∀ i<u,ownsB (allocSeed.headB+Int.ofNat i) ∧ arithB (allocSeed.headB+Int.ofNat i) := by
    intro i hi
    have addr : allocSeed.headB+Int.ofNat i=texSelectedArithReverseAddress (Bc-2) (u-1-i) := by
      rw [headBSeed]
      unfold texSelectedArithReverseAddress
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [addr]
    exact arithOwn (u-1-i) (by omega)
  have aGrant : ∀ i<K*L, ownsA (allocSeed.headA+Int.ofNat i) ∧ navA (allocSeed.headA+Int.ofNat i) := by
    intro i inside
    rw [headASeed]
    exact navGrant i inside
  have digits : ∀ i<u,F.digit (allocSeed.tapeB (allocSeed.headB+Int.ofNat i))=false :=
    fun i inside=>(chart i inside).1
  have marks : ∀ i<u,let w:=allocSeed.tapeB (allocSeed.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u) :=
    fun i inside=>(chart i inside).2
  obtain ⟨allocPaid,pos,allocLe,allocBound,pre,post,firstAlloc,finish,mode,atA,atB,keepA,outA,keepB,outB,paint⟩ :=
    texActualSelectedAllocatorMountedAtArithmeticFirstStop ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K s positive kPos
      T (phaseSpliceNewMode N (7:Fin 8)) (phaseSpliceOldCfg 8 initial) (cut+paid) B0 ownsA ownsB navA arithB
      atArith firstArith digits marks align aGrant (fun i inside=>(deposit i inside).1) arithGrant shortChart
  obtain ⟨shelfFirst,_,_,shelfEarlier,shelfMode,shelfChart⟩ :=
    texActualSelectedOriginalQ0ThroughArithmeticShortShelfMaterial hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      parent gate seed start k s positive positiveE ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author
  let shelfTime:=shelfFirst+localPaid+(placement+m+m)+paid
  have preShelf : ∀ t<shelfTime,(Q t).state≠phaseSpliceNewMode N (7:Fin 8) := shelfEarlier
  have modeShelf : (Q shelfTime).state=phaseSpliceNewMode N (7:Fin 8) := shelfMode
  have sameClock : shelfTime=cut+paid := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with smaller|larger
    · exact firstArith shelfTime smaller modeShelf
    · exact preShelf (cut+paid) larger atArith
  have actualFinish : Full (cut+paid+allocPaid)=phaseSpliceNewCfg (N+8) endFrame := finish
  have uLe : u≤s := (texActualSelectedArithmeticScale s positive).2.1
  have eLe : e≤s:=Nat.sub_le _ _
  have mp : 0<m := Nat.two_pow_pos _
  have Lp : 0<L := Nat.two_pow_pos _
  refine ⟨allocPaid,pos,allocLe,allocBound,firstAlloc,?_,?_⟩
  · exact (congrArg Configuration.state actualFinish).trans (congrArg (phaseSpliceNewMode (N+8)) mode)
  · intro i hi
    have chartAt:=shelfChart i hi
    change unaryShortShelfActive hb (texFixedSecondFirstShortShelf hb hp hB hbody hret
      ((Q shelfTime).tapeB (c.headB+Int.ofNat i)))=true ∧
      unaryShortShelfFirst (texFixedSecondFirstShortShelf hb hp hB hbody hret
        ((Q shelfTime).tapeB (c.headB+Int.ofNat i)))=decide (i=0) ∧
      unaryShortShelfLast (texFixedSecondFirstShortShelf hb hp hB hbody hret
        ((Q shelfTime).tapeB (c.headB+Int.ofNat i)))=decide (i+1=e) at chartAt
    rw [sameClock] at chartAt
    have outside : ∀ j<u,c.headB+Int.ofNat i≠final.headB+Int.ofNat j := by
      intro j hj
      rw [headB]
      unfold texSelectedArithReverseAddress
      change c.headB+Int.ofNat i≠
        c.headB+Int.ofNat s+Int.ofNat (4*L+1+(k+2)*m)-2-Int.ofNat (u-1)+Int.ofNat j
      simp only [Int.ofNat_eq_natCast,Int.natCast_add]
      have sum : u+e=s := (texActualSelectedArithmeticScale s positive).2.2.1
      omega
    have rawHeld : endFrame.tapeB (c.headB+Int.ofNat i)=final.tapeB (c.headB+Int.ofNat i) :=
      outB _ outside
    have actualB:=congrArg (fun x=>x.tapeB (c.headB+Int.ofNat i)) actualFinish
    change (Full (cut+paid+allocPaid)).tapeB (c.headB+Int.ofNat i)=
      endFrame.tapeB (c.headB+Int.ofNat i) at actualB
    rw [actualB,rawHeld]
    exact chartAt

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual entered outer physical configuration, interpreted in the
selected fixed startup bank's q0 mode. The zero-time local interface
below performs no synthetic parent step: the raw current tape is just
the exact projection of these same physical words. The measured
positive startup reaches its true allocator halt on one fixed outer
table and supplies the actual home-ready ruler and header charts. -/
theorem texActualSelectedFullStartupOuterShortShelfMaterial {q a b r p g : Nat} (hg : 0<g)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (entry : Configuration q (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (k K s : Nat) (positive : 0<s) (positiveE : 0<texShortExponent s) (kPos : 0<K)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA : Int→Prop) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let localSeed:=phaseSpliceView (0:Fin 116) entry
    let c:=texActualSelectedOuterStartupProject hg localSeed
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(k+2)*m)
    let q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((k+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    (∀ i<K*L, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let cut:=first+localPaid+(4*(L+L)+1+(k+1)*(m+m)+m+m)
    let paid:=if e=0 then 2+s else u+u
    let T:=texActualSelectedFullStartupOuterTable hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let R:=run T (texActualSelectedFullStartupOuterSeed k K localSeed)
    ∃ allocPaid,0<allocPaid ∧ allocPaid≤(K+11)*L ∧
    let endTime:=cut+paid+allocPaid
    let out:=R endTime
    (∀ t<endTime,(R t).state≠texActualSelectedFullStartupRawStop k K) ∧
    out.state=texActualSelectedFullStartupRawStop k K ∧
    ∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hbody hret (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (entry.headB+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧
      unaryShortShelfLast w=decide (i+1=e) := by
  intro base localSeed c raw U L e u m Bp B0 Bc q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  let zeroParent : Table 1 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    fun q x y=>⟨q,x,y,.stay,.stay⟩
  let zeroStart : Configuration (1+116) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    ⟨phaseSpliceOldMode 116 (0:Fin 1),c.tapeA,c.tapeB,c.headA,c.headB⟩
  obtain ⟨first,late,clock,rest⟩ := texActualSelectedOriginalQ0ThroughAllocatorShortShelfMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    zeroParent (0:Fin 1) zeroStart 0 k K s positive positiveE kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    rfl header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  refine ⟨first,late,clock,?_⟩
  intro localPaid cut paid T R
  obtain ⟨allocPaid,pos,le,bound,earlier,mode,rawShelf⟩ := rest
  let Q:=run (texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K)
    (texActualSelectedFullStartupRawSeed k K c)
  have transport (t : Nat) : texActualSelectedOuterStartupProject hg (R t)=Q t :=
    (texActualSelectedFullStartupOuterRun hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K localSeed t).1
  have rawEarlier : ∀ t<cut+paid+allocPaid,(Q t).state≠texActualSelectedFullStartupRawStop k K := earlier
  have rawMode : (Q (cut+paid+allocPaid)).state=texActualSelectedFullStartupRawStop k K := mode
  refine ⟨allocPaid,pos,le.trans bound,?_⟩
  intro endTime out
  refine ⟨?_,?_,?_⟩
  · intro t ht bad
    have eq:=congrArg Configuration.state (transport t)
    exact rawEarlier t ht (eq.symm.trans bad)
  · exact (congrArg Configuration.state (transport endTime)).trans rawMode
  · intro i hi
    have eq:=congrArg (fun x=>x.tapeB (entry.headB+Int.ofNat i)) (transport endTime)
    change stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (entry.headB+Int.ofNat i))=
      (Q endTime).tapeB (entry.headB+Int.ofNat i) at eq
    rw [eq]
    exact rawShelf i hi

end TwoTapes.Physical.Preparation
