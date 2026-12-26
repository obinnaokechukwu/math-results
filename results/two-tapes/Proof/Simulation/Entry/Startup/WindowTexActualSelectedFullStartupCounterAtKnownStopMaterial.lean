module
public import WindowTexActualSelectedOriginalQ0ThroughArithmeticWithVisits
public import WindowTexActualSelectedAllocatorMountedAtArithmeticFirstStop
public import WindowTexActualSelectedAllocatorCounterAtArithmeticSeedMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualSelectedFullStartupOuterTable
public import WindowTexActualOuterGuideSlotCounterLens
public import WindowTexActualSelectedStampedStartupArithmeticHighAlignmentMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual literal q0 through arithmetic and selected allocator first stop.
The arithmetic-local zero after genuine overflow is the actual final
initializer chart transported by the already measured first-stop equality,
not inferred from the original seed zero. -/
theorem texActualSelectedOriginalQ0ThroughAllocatorCounterMaterial {n a b r p : Nat}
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
    let _oldA := texSelectedAllocatorProtectedA ha0 hN hw ha hA hr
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
    let ALo:=Bc-2-Int.ofNat (u-1)
    (∀ i<u,let w:=(Full (cut+paid+allocPaid)).tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit ((Full (cut+paid+allocPaid)).tapeB (ALo+Int.ofNat i)))=0 := by
  intro base c raw U L e u m Bp B0 Bc q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant localSeed
  obtain ⟨first,late,clock,rest⟩ :=
    texActualSelectedOriginalQ0ThroughArithmeticWithVisits hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author
  refine ⟨first,late,clock,?_⟩
  intro N initial localPaid headerCut placement cut T Q paid final allocSeed F putFirst putLater oldA lo hi ATable nominal endFrame entry P Full
  obtain ⟨_,_,firstArith,atArith,headA,headB,_,chart,_,_,shortChart,_longChart,_shortAChart,_headerChart,_oldVisits⟩ := rest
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
  obtain ⟨allocPaid,pos,allocLe,allocBound,_pre,_post,firstAlloc,finish,mode,_atA,_atB,_keepA,_outA,_keepB,_outB,_paint⟩ :=
    texActualSelectedAllocatorMountedAtArithmeticFirstStop ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K s positive kPos
      T (phaseSpliceNewMode N (7:Fin 8)) (phaseSpliceOldCfg 8 initial) (cut+paid) B0 ownsA ownsB navA arithB
      atArith firstArith digits marks align aGrant (fun i inside=>(deposit i inside).1) arithGrant shortChart
  obtain ⟨finalMarks,finalValue⟩:=texActualSelectedAllocatorCounterAtArithmeticSeedMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret
    K s positive kPos allocSeed rfl B0 ownsA ownsB navA arithB
    digits marks align aGrant (fun i inside=>(deposit i inside).1) arithGrant shortChart
  refine ⟨allocPaid,pos,allocLe,allocBound,firstAlloc,?_,?_⟩
  · exact (congrArg (fun z=>z.state) finish).trans (congrArg (phaseSpliceNewMode (N+8)) mode)
  · intro ALo
    have home : allocSeed.headB=ALo := headBSeed
    have sameB : (Full (cut+paid+allocPaid)).tapeB=endFrame.tapeB := congrArg (fun z=>z.tapeB) finish
    rw [sameB,←home]
    exact ⟨finalMarks,finalValue⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual outer first allocator stop on the same literal old full
startup. Transports the actual physical overflow ruler/value from the
raw first-stop chart through the exact old outer projection. -/
theorem texActualSelectedFullStartupOuterCounterAtFirstStopMaterial {q a b r p g : Nat} (hg : 0<g)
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
    (k K s : Nat) (positive : 0<s) (kPos : 0<K)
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
    let ALo:=Bc-2-Int.ofNat (u-1)
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret)
    (∀ i<u,let w:=out.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (out.tapeB (ALo+Int.ofNat i)))=0 := by
  intro base localSeed c raw U L e u m Bp B0 Bc q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  let zeroParent : Table 1 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    fun q x y=>⟨q,x,y,.stay,.stay⟩
  let zeroStart : Configuration (1+116) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    ⟨phaseSpliceOldMode 116 (0:Fin 1),c.tapeA,c.tapeB,c.headA,c.headB⟩
  obtain ⟨first,late,clock,rest⟩ := texActualSelectedOriginalQ0ThroughAllocatorCounterMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    zeroParent (0:Fin 1) zeroStart 0 k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    rfl header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  refine ⟨first,late,clock,?_⟩
  intro localPaid cut paid T R
  obtain ⟨allocPaid,pos,le,bound,earlier,mode,marks,value⟩:=rest
  let Q:=run (texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K)
    (texActualSelectedFullStartupRawSeed k K c)
  have transport (t : Nat) : texActualSelectedOuterStartupProject hg (R t)=Q t :=
    (texActualSelectedFullStartupOuterRun hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K localSeed t).1
  have rawEarlier : ∀ t<cut+paid+allocPaid,(Q t).state≠texActualSelectedFullStartupRawStop k K := by
    intro t ht
    exact earlier t ht
  have rawMode : (Q (cut+paid+allocPaid)).state=texActualSelectedFullStartupRawStop k K := mode
  refine ⟨allocPaid,pos,le.trans bound,?_⟩
  intro endTime out
  have finishProj : texActualSelectedOuterStartupProject hg out=Q endTime := transport _
  refine ⟨?_,?_,?_⟩
  · intro t ht bad
    have equal := congrArg (fun z=>z.state) (transport t)
    change (R t).state=(Q t).state at equal
    exact rawEarlier t ht (equal.symm.trans bad)
  · exact (congrArg (fun z=>z.state) finishProj).trans rawMode
  · intro ALo F
    have rawB (z : Int) : stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=(Q endTime).tapeB z :=
      congrFun (congrArg (fun z=>z.tapeB) finishProj) z
    constructor
    · intro i hi
      change (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret).lo
        (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (ALo+Int.ofNat i)))=decide (i=0) ∧
        (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret).hi
          (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (ALo+Int.ofNat i)))=decide (i+1=u)
      rw [rawB]
      exact marks i hi
    · have digitEq : (fun i=>F.digit (out.tapeB (ALo+Int.ofNat i)))=
          (fun i=>(texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret).digit ((Q endTime).tapeB (ALo+Int.ofNat i))) := by
        funext i
        change (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret).digit
          (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (ALo+Int.ofNat i)))=_
        rw [rawB]
      rw [digitEq]
      exact value

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual old full startup counter chart at its observed first
allocator stop, selected by uniqueness of that exact deterministic
first-stop clock. No independently chosen physical endpoint. -/
theorem texActualSelectedFullStartupCounterAtKnownStopMaterial {q a b r p g : Nat} (hg : 0<g)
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
    (k K s : Nat) (positive : 0<s) (kPos : 0<K) (actualTime : Nat)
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
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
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
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let seed:=texActualSelectedFullStartupOuterSeed k K localSeed
    let R:=run oldFull seed
    let stop:=texActualSelectedFullStartupRawStop k K
    (∀ t<actualTime,(R t).state≠stop) → (R actualTime).state=stop →
    let ALo:=Bc-2-Int.ofNat (u-1)
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret)
    (∀ i<u,let w:=(R actualTime).tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit ((R actualTime).tapeB (ALo+Int.ofNat i)))=0 :=by
  intro base localSeed c raw U L e u m Bp B0 Bc q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
    rawFull oldFull seed R stop earlier hit
  let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
  let paid:=if e=0 then 2+s else u+u
  let endClock:=fun (first alloc : Nat)=>first+localPaid+(4*(L+L)+1+(k+1)*(m+m)+m+m)+paid+alloc
  obtain ⟨firstH,_,_,restH⟩:=texActualSelectedFullStartupOuterCounterAtFirstStopMaterial hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    entry k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  obtain ⟨allocH,_,_,fieldsH⟩:=restH
  obtain ⟨firstH0,hitH0,fields⟩:=fieldsH
  have firstH1 : ∀ t<endClock firstH allocH,(R t).state≠stop := firstH0
  have hitH1 : (R (endClock firstH allocH)).state=stop := hitH0
  have timeH:=texActualSelectedSameFirstStopClockMaterial (fun t=>(R t).state) stop
    (endClock firstH allocH) actualTime firstH1 hitH1 earlier hit
  intro ALo F
  have chart : (∀ i<u,let w:=(R (endClock firstH allocH)).tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
      texSlotCounterValue u (fun i=>F.digit ((R (endClock firstH allocH)).tapeB (ALo+Int.ofNat i)))=0 := fields
  rw [timeH] at chart
  exact chart

end TwoTapes.Physical.Preparation
