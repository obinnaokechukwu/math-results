module
public import WindowTexActualSelectedOriginalQ0ThroughArithmeticWithHeaderAndBShortChartMaterial
public import WindowTexActualSelectedAllocatorHomeCharts
public import WindowTexActualSelectedAllocatorMountedAtArithmeticFirstStop
public import WindowTexActualSelectedAllocatorArithmeticHighAtRightmostMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original q0 entry through the retained measured arithmetic
cut and selected cyclic allocator. The expanded fixed machine uses
the very same entered local seed; the allocator's lease is the full
physical frame, not the earlier length L scratch grant. -/
theorem texActualSelectedOriginalQ0ThroughAllocatorArithmeticHighMaterial {n a b r p : Nat}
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
    (start k K s : Nat) (positive : 0<s) (kPos : 0<K)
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
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hbody hret
      ((Full (cut+paid+allocPaid)).tapeB (Bc-2))))=true := by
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
  have uPos : 0<u := (texActualSelectedArithmeticScale s positive).1
  have actualEdge : allocSeed.headB+Int.ofNat (u-1)=Bc-2 := align.trans high.symm
  have endHigh : F.hi (endFrame.tapeB (Bc-2))=true :=
    texActualSelectedAllocatorArithmeticHighAtRightmostMaterial K F putFirst putLater
      (fun w=>lo (F.oldWord w)) (fun w=>hi (F.oldWord w))
      (texFrameSlotsCounterCfg K 0 allocSeed) u (Bc-2) uPos actualEdge
      (fun i inside=>(marks i inside).2) nominal
  have actualFinish : Full (cut+paid+allocPaid)=phaseSpliceNewCfg (N+8) endFrame := finish
  refine ⟨allocPaid,pos,allocLe,allocBound,firstAlloc,?_,?_⟩
  · exact (congrArg Configuration.state actualFinish).trans (congrArg (phaseSpliceNewMode (N+8)) mode)
  · have actualB:=congrArg (fun x=>x.tapeB (Bc-2)) actualFinish
    change (Full (cut+paid+allocPaid)).tapeB (Bc-2)=endFrame.tapeB (Bc-2) at actualB
    rw [actualB]
    change F.hi (endFrame.tapeB (Bc-2))=true
    exact endHigh

end TwoTapes.Physical.Preparation
