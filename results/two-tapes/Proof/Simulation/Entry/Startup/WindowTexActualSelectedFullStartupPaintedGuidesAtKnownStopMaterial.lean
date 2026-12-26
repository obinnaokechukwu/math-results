module
public import WindowTexActualSelectedOriginalQ0ThroughAllocatorPaintedSeedMaterial
public import WindowTexActualOuterAllocatorPaintedGuidesFromRawMaterial
public import WindowTexActualSelectedFullStartupOuterTable
public import WindowTexActualSelectedStampedStartupArithmeticHighAlignmentMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact old full startup allocator paint at the observed deterministic first-stop clock, with the actual earlier allocation seed on the literal outer carrier. -/
theorem texActualSelectedFullStartupPaintedGuidesAtKnownStopMaterial {q a b r p g : Nat} (hg : 0<g)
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
    ∃ allocationStart:Nat,allocationStart<actualTime ∧
    let allocatedSeed:=phaseSpliceView (0:Fin 6) (R allocationStart)
    allocatedSeed.headA=entry.headA ∧
    TexFrameSlotsActualPaintedGuides K m
      (texActualOuterAllocatorNavPutMaterial ha0 hN hw ha hA hr true)
      (texActualOuterAllocatorNavPutMaterial ha0 hN hw ha hA hr false) allocatedSeed (2^u) (R actualTime) :=by
  intro base localSeed c raw U L e u m Bp B0 Bc q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
    rawFull oldFull seed R stop earlier hit
  let zeroParent:Table 1 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b):=fun q x y=>⟨q,x,y,.stay,.stay⟩
  let zeroStart:Configuration (1+116) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b):=
    ⟨phaseSpliceOldMode 116 (0:Fin 1),c.tapeA,c.tapeB,c.headA,c.headB⟩
  obtain ⟨firstH,_,_,restH⟩:=texActualSelectedOriginalQ0ThroughAllocatorPaintedSeedMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    zeroParent (0:Fin 1) zeroStart 0 k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    rfl header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  obtain ⟨allocH,allocPos,beforeRaw,firstRaw,finishRaw,modeRaw,baseRaw,paintRaw⟩:=restH
  let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
  let cut:=firstH+localPaid+(4*(L+L)+1+(k+1)*(m+m)+m+m)
  let paid:=if e=0 then 2+s else u+u
  let allocationStart:=cut+paid
  let endTime:=allocationStart+allocH
  let Raw:=run rawFull (texActualSelectedFullStartupRawSeed k K c)
  change Raw allocationStart = _ at beforeRaw
  change Raw endTime = _ at finishRaw
  have transport(t:Nat):texActualSelectedOuterStartupProject hg (R t)=Raw t ∧
      (∀ z,stationarySlotPayload (by decide:0<2) ((R t).tapeA z)=stationarySlotPayload (by decide:0<2) (localSeed.tapeA z)) ∧
      (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (localSeed.tapeB z)):=
    texActualSelectedFullStartupOuterRun hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K localSeed t
  have firstRawAt:∀ t<endTime,(Raw t).state≠stop:=firstRaw
  have hitRawAt:(Raw endTime).state=stop:=by
    have h:=congrArg (fun z=>z.state) finishRaw
    exact h.trans (congrArg (phaseSpliceNewMode (146+(18+4*(k+1))+2+2+1+8+8)) modeRaw)
  have firstAt:∀ t<endTime,(R t).state≠stop:=by
    intro t ht bad
    have eq:=congrArg (fun z=>z.state) (transport t).1
    exact firstRawAt t ht (eq.symm.trans bad)
  have hitAt:(R endTime).state=stop:=
    (congrArg (fun z=>z.state) (transport endTime).1).trans hitRawAt
  have clockEq:=texActualSelectedSameFirstStopClockMaterial (fun t=>(R t).state) stop endTime actualTime firstAt hitAt earlier hit
  let rawSeed:=phaseSpliceView (0:Fin 6) (Raw allocationStart)
  let outerSeed:=phaseSpliceView (0:Fin 6) (R allocationStart)
  have rawBase:rawSeed.headA=entry.headA:=by
    change (Raw allocationStart).headA=entry.headA
    have eq:=congrArg (fun z=>z.headA) beforeRaw
    exact eq.trans baseRaw
  have baseOuter:outerSeed.headA=rawSeed.headA:=congrArg (fun z=>z.headA) (transport allocationStart).1
  have seedA(z:Int):stationarySlotOld (by decide:0<2) (outerSeed.tapeA z)=rawSeed.tapeA z:=
    congrFun (congrArg (fun d=>d.tapeA) (transport allocationStart).1) z
  have outA(z:Int):stationarySlotOld (by decide:0<2) ((R endTime).tapeA z)=(Raw endTime).tapeA z:=
    congrFun (congrArg (fun d=>d.tapeA) (transport endTime).1) z
  have payload(z:Int):stationarySlotPayload (by decide:0<2) ((R endTime).tapeA z)=stationarySlotPayload (by decide:0<2) (outerSeed.tapeA z):=
    ((transport endTime).2.1 z).trans (((transport allocationStart).2.1 z).symm)
  have paintAt:TexFrameSlotsActualPaintedGuides K m
      (texSelectedAllocatorNavPut ha0 hN hw ha hA hr true) (texSelectedAllocatorNavPut ha0 hN hw ha hA hr false) rawSeed (2^u) (Raw endTime):=by
    intro i hi t ht z
    change (Raw endTime).tapeA ((Raw allocationStart).headA+Int.ofNat (i*(K*m)+t))=
      (if i=0 then texSelectedAllocatorNavPut ha0 hN hw ha hA hr true else texSelectedAllocatorNavPut ha0 hN hw ha hA hr false)
      ((Raw allocationStart).tapeA ((Raw allocationStart).headA+Int.ofNat (i*(K*m)+t)))
      (decide (t=0)) (decide (t+1=K*m))
    rw [finishRaw,beforeRaw]
    exact paintRaw i hi t ht
  have painted:=texActualOuterAllocatorPaintedGuidesFromRawMaterial ha0 hN hw ha hA hr K m (2^u)
    rawSeed (Raw endTime) outerSeed (R endTime) baseOuter seedA outA payload paintAt
  refine ⟨allocationStart,?_,baseOuter.trans rawBase,?_⟩
  · rw [←clockEq]
    exact Nat.lt_add_of_pos_right allocPos
  · rw [←clockEq]
    exact painted

end TwoTapes.Physical.Preparation
