module
public import WindowTexActualSelectedFullStartupOuterHomeReady
public import WindowTexActualSelectedOriginalQ0ThroughAllocatorWithVisitsAndNavTiles
public import WindowTexActualSelectedFullStartupOuterTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual entered outer physical configuration, interpreted in the
selected fixed startup bank's q0 mode. The zero-time local interface
below performs no synthetic parent step: the raw current tape is just
the exact projection of these same physical words. The measured
positive startup reaches its true allocator halt on one fixed outer
table and supplies the actual home-ready ruler and header charts. -/
theorem texActualSelectedFullStartupOuterHomeReadyWithVisitsAndNavTiles {q a b r p g : Nat} (hg : 0<g)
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
    out.headA=entry.headA+Int.ofNat (K*L-1) ∧ out.headB=texSlotKNavAnchor B0 m K ∧
    (∀ t≤endTime,∀ z,stationarySlotPayload (by decide : 0<2) ((R t).tapeA z)=stationarySlotPayload (by decide : 0<2) (entry.tapeA z) ∧
      stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (entry.tapeB z)) ∧
    (∀ t≤allocPaid,ownsA (R (cut+paid+t)).headA ∧ ownsB (R (cut+paid+t)).headB) ∧
    (∀ i<L,let w:=stationarySlotOld (by decide : 0<2) (out.tapeA (entry.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) ∧
    (∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (out.tapeA (entry.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr w))=decide (i+1=m)) ∧
    (∀ i<m,unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (B0+Int.ofNat i))))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i<s,(texChildHeaderPackedWriter hbody).first (unitRulerOld hret (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (entry.headB+Int.ofNat i))))=decide (i=0)) ∧
    (∀ z,entry.headA≤z → z≤entry.headA+Int.ofNat (K*L-1) →
      texSelectedAllocatorRawOrigin ha0 (texSelectedAllocatorNavRead hN hw ha hA hr (stationarySlotOld (by decide : 0<2) (out.tapeA z)))=decide (z=entry.headA)) ∧
    (∀ t≤endTime,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ j<2^u,∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (out.tapeA (entry.headA+Int.ofNat (j*(K*m)+t)))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hr w
      rulerLowBit (unitRulerBits nav)=decide (t=0) ∧
      rulerHighBit (unitRulerBits nav)=decide (t+1=K*m)) := by
  intro base localSeed c raw U L e u m Bp B0 Bc q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  let zeroParent : Table 1 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    fun q x y=>⟨q,x,y,.stay,.stay⟩
  let zeroStart : Configuration (1+116) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    ⟨phaseSpliceOldMode 116 (0:Fin 1),c.tapeA,c.tapeB,c.headA,c.headB⟩
  obtain ⟨first,late,clock,rest⟩ := texActualSelectedOriginalQ0ThroughAllocatorWithVisitsAndNavTiles ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    zeroParent (0:Fin 1) zeroStart 0 k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    rfl header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  refine ⟨first,late,clock,?_⟩
  intro localPaid cut paid T R
  obtain ⟨allocPaid,pos,le,bound,_,_,earlier,finish,mode,atA,atB,_,_,_,_,_,visits,long,short,bshort,firstHeader,unique,allVisits,navTiles⟩ := rest
  let Q:=run (texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K)
    (texActualSelectedFullStartupRawSeed k K c)
  have transport (t : Nat) : texActualSelectedOuterStartupProject hg (R t)=Q t :=
    (texActualSelectedFullStartupOuterRun hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K localSeed t).1
  have rawEarlier : ∀ t<cut+paid+allocPaid,(Q t).state≠texActualSelectedFullStartupRawStop k K := by
    intro t ht
    exact earlier t ht
  have rawMode : (Q (cut+paid+allocPaid)).state=texActualSelectedFullStartupRawStop k K := by
    have v:=congrArg (fun (z : Configuration (texActualSelectedFullStartupRawModeCount k K) _ _)=>z.state) finish
    exact v.trans (congrArg (phaseSpliceNewMode (146+(18+4*(k+1))+2+2+1+8+8)) mode)
  refine ⟨allocPaid,pos,le.trans bound,?_⟩
  intro endTime out
  have finishProj : texActualSelectedOuterStartupProject hg out=Q endTime := transport _
  have rawA : (Q endTime).headA=entry.headA+Int.ofNat (K*L-1) := by
    change (Q (cut+paid+allocPaid)).headA=_
    have eq:=congrArg (fun z=>z.headA) finish
    exact eq.trans atA
  have rawB : (Q endTime).headB=texSlotKNavAnchor B0 m K := by
    change (Q (cut+paid+allocPaid)).headB=_
    have eq:=congrArg (fun z=>z.headB) finish
    exact eq.trans atB
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    have equal := congrArg (fun z=>z.state) (transport t)
    change (R t).state=(Q t).state at equal
    exact rawEarlier t ht (equal.symm.trans bad)
  · have equal:=congrArg (fun z=>z.state) finishProj
    exact equal.trans rawMode
  · exact (congrArg (fun z=>z.headA) finishProj).trans rawA
  · exact (congrArg (fun z=>z.headB) finishProj).trans rawB
  · intro t _ z
    have h:=texActualSelectedFullStartupOuterRun hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K localSeed t
    exact ⟨h.2.1 z,h.2.2 z⟩
  · intro t ht
    have eq:=transport (cut+paid+t)
    have hApos:=congrArg (fun z=>z.headA) eq
    have hBpos:=congrArg (fun z=>z.headB) eq
    change (R (cut+paid+t)).headA=(Q (cut+paid+t)).headA at hApos
    change (R (cut+paid+t)).headB=(Q (cut+paid+t)).headB at hBpos
    rw [hApos,hBpos]
    exact ⟨(visits t ht).1,(visits t ht).2.1⟩
  · intro i hi
    have eq:=congrArg (fun z=>z.tapeA (entry.headA+Int.ofNat i)) finishProj
    change stationarySlotOld (by decide : 0<2) (out.tapeA (entry.headA+Int.ofNat i))=(Q endTime).tapeA (entry.headA+Int.ofNat i) at eq
    rw [eq]
    have e:=congrArg (fun z=>z.tapeA (entry.headA+Int.ofNat i)) finish
    change (Q endTime).tapeA (entry.headA+Int.ofNat i)=_ at e
    rw [e]
    exact long i hi
  · intro i hi
    have eq:=congrArg (fun z=>z.tapeA (entry.headA+Int.ofNat i)) finishProj
    change stationarySlotOld (by decide : 0<2) (out.tapeA (entry.headA+Int.ofNat i))=(Q endTime).tapeA (entry.headA+Int.ofNat i) at eq
    rw [eq]
    have e:=congrArg (fun z=>z.tapeA (entry.headA+Int.ofNat i)) finish
    change (Q endTime).tapeA (entry.headA+Int.ofNat i)=_ at e
    rw [e]
    exact short i hi
  · intro i hi
    have eq:=congrArg (fun z=>z.tapeB (B0+Int.ofNat i)) finishProj
    change stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (B0+Int.ofNat i))=(Q endTime).tapeB (B0+Int.ofNat i) at eq
    rw [eq]
    have e:=congrArg (fun z=>z.tapeB (B0+Int.ofNat i)) finish
    change (Q endTime).tapeB (B0+Int.ofNat i)=_ at e
    rw [e]
    exact bshort i hi
  · intro i hi
    have eq:=congrArg (fun z=>z.tapeB (entry.headB+Int.ofNat i)) finishProj
    change stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (entry.headB+Int.ofNat i))=(Q endTime).tapeB (entry.headB+Int.ofNat i) at eq
    rw [eq]
    have e:=congrArg (fun z=>z.tapeB (entry.headB+Int.ofNat i)) finish
    change (Q endTime).tapeB (entry.headB+Int.ofNat i)=_ at e
    rw [e]
    exact firstHeader i hi
  · intro z low high
    have eq:=congrArg (fun x=>x.tapeA z) finishProj
    change stationarySlotOld (by decide : 0<2) (out.tapeA z)=(Q endTime).tapeA z at eq
    rw [eq]
    have e:=congrArg (fun x=>x.tapeA z) finish
    change (Q endTime).tapeA z=_ at e
    rw [e]
    exact unique z low high
  · intro t ht
    have eq:=transport t
    have haPos:=congrArg (fun z=>z.headA) eq
    have hbPos:=congrArg (fun z=>z.headB) eq
    change (R t).headA=(Q t).headA at haPos
    change (R t).headB=(Q t).headB at hbPos
    rw [haPos,hbPos]
    exact allVisits t ht

  · intro j hj t ht
    let addr:=entry.headA+Int.ofNat (j*(K*m)+t)
    have eq:=congrArg (fun z=>z.tapeA addr) finishProj
    change stationarySlotOld (by decide : 0<2) (out.tapeA addr)=(Q endTime).tapeA addr at eq
    change rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hr
      (stationarySlotOld (by decide : 0<2) (out.tapeA addr))))=decide (t=0) ∧
      rulerHighBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hr
      (stationarySlotOld (by decide : 0<2) (out.tapeA addr))))=decide (t+1=K*m)
    rw [eq]
    have e:=congrArg (fun z=>z.tapeA addr) finish
    change (Q endTime).tapeA addr=_ at e
    rw [e]
    exact navTiles j hj t ht


end TwoTapes.Physical.Preparation
