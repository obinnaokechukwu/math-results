module
public import WindowTexActualFirstStartupSentinelModesNeverReturnedMaterial
public import WindowTexActualR6PreparedEnlargedCleanGuidedFullStartupPaidPrefixMaterial
public import WindowTexActualR6EnlargedSelectedStartupWidthsMaterial
public import WindowTexActualSelectedFullStartupOuterHomeReadyWithVisitsAndNavTiles
public import WindowTexSelectedStartupOuterI1OriginalFields
public import WindowTexActualSelectedFrameI1RawColumnsMaterial
public import WindowTexActualSelectedFixedR6StrictChildCallerMaterial
public import WindowTexRefinedActualPostAllocatorRightCorner
public import WindowTexActualSelectedEnlargedGuidedStartupBpHeaderDigitsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual enlarged selected positive startup producer, with
independent physical reserving blocks and logical k. The raw
measured startup at physical blocks supplies actual first-hit
times, all original paid charts and complete allocated navigation.
The distinct enlarged full table genuinely authors the local
W guide scratch; its complete actual B tape, raw original
projection, true paid prefix and unchanged original logical
stationary data are retained. The final physical W guide chart
requires its own producing-mode chronology proof and is not
assumed here. -/
theorem texActualSelectedFixedR6EnlargedGuidedPositiveStartupProducerFullNavMaterialAndHeaderPrefixesAndNonreturn
    {q a b rA p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes ingress opening closing : Nat}
    (hg : 0<h) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<rA)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (mirrorCodec : (Fin (k+1) → Bool)≃Fin h)
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (KPos : 0<K)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row SB : Nat) (positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA : Int → Prop) :
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA rA a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hrA h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hrA hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hrA
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hrA
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hrA hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    ∀ (old : Table q A D) (B : Table (2+(4*(W.blocks+2)+16)+3) A D)
      (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
      (direct suffix : Fin (texActualR6CoreExtraMaterial W) → Fin A → Fin D → Instruction (q+texActualR6CoreExtraMaterial W) A D)
      (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
      (T : TexActualEpochGlobalPhaseTablesMaterial A D opening closing)
      (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
      (blank : Fin g) (blankWord : Fin D)
      (c : Configuration Q A D),
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let entry:=lift (texActualR6PreparedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let R:=run S c
    let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x (0:Fin 1) ordinal coin cursor latch
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(blocks+2)*m)
    let q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bparent c logical ordinal cursor ownsA ownsB writesA writesB →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((blocks+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    (∀ i<K*L,ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    ∃ firstPaid,q50<firstPaid ∧ firstPaid≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let cut:=firstPaid+localPaid+(4*(L+L)+1+(blocks+1)*(m+m)+m+m)
    let paid:=if e=0 then 2+s else u+u
    ∃ allocPaid,0<allocPaid ∧ allocPaid≤(K+11)*L ∧
    let endTime:=cut+paid+allocPaid
    let oldSeed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
    let out:=R (endTime+1)
    let permanentA:=fun w : Fin A=>texSelectedStartupDeepA ha0 hN hw ha hA hrA (stationarySlotOld (by decide : 0<2) w)
    let stationaryB:=fun w : Fin D=>texSelectedStartupDeepB h0 hc hb hp hB hd hr (stationarySlotOld gr w)
    let stationEnd:=fun w : Fin D=>stationaryTaggedSlotLast (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr w)))
    let stationData:=fun w : Fin D=>texSelectedStartupStationaryData (b:=b) hp hd hr (stationarySlotOld gr w)
    out.state=Fin.castSucc prod ∧
    out.headA=c.headA+Int.ofNat (K*L-1) ∧ out.headB=texSlotKNavAnchor B0 m K ∧
    (∀ t≤endTime+1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤endTime+1,∀ z,stationarySlotPayload (by decide : 0<2) ((R t).tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ t≤endTime,∀ z,stationarySlotOld gr ((R (t+1)).tapeB z)=stationarySlotOld gr ((run oldFull oldSeed t).tapeB z)) ∧
    (∀ t≤endTime,(R (t+1)).tapeB=(run full oldSeed t).tapeB) ∧
    (∀ i<L,let w:=stationarySlotOld (by decide : 0<2) (out.tapeA (c.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hrA w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hrA w))=decide (i+1=L)) ∧
    (∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (out.tapeA (c.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hrA w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA w))=decide (i+1=m)) ∧
    (∀ i<m,unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr (out.tapeB (B0+Int.ofNat i))))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i<s,(texChildHeaderPackedWriter hd).first (unitRulerOld hr (stationarySlotOld gr (out.tapeB (c.headB+Int.ofNat i))))=decide (i=0)) ∧
    (∀ z,c.headA≤z → z≤c.headA+Int.ofNat (K*L-1) → home (stationarySlotOld (by decide : 0<2) (out.tapeA z))=decide (z=c.headA)) ∧
    (∀ j<2^u,∀ t<K*m,low (stationarySlotOld (by decide : 0<2) (out.tapeA (c.headA+Int.ofNat (j*(K*m)+t))))=decide (t=0)) ∧
    (∀ t≤endTime+1,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) ∧
    (∀ t≤endTime+1,∀ z,permanentA ((R t).tapeA z)=permanentA (c.tapeA z) ∧
      stationaryB ((R t).tapeB z)=stationaryB (c.tapeB z) ∧
      stationEnd ((R t).tapeB z)=stationEnd (c.tapeB z) ∧
      stationData ((R t).tapeB z)=stationData (c.tapeB z)) ∧
    (∀ t≤endTime+1,∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg enc ((R t).tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L))) ∧
    (∀ t<endTime,(run oldFull oldSeed t).state≠allocatorStop) ∧
    (run oldFull oldSeed endTime).state=allocatorStop ∧
    (∀ j<2^u,∀ t<K*m,rulerHighBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hrA
      (stationarySlotOld (by decide : 0<2) (out.tapeA (c.headA+Int.ofNat (j*(K*m)+t))))))=decide (t+1=K*m)) ∧
    out.tapeA=(run oldFull oldSeed endTime).tapeA ∧
    (∀ t≤endTime+1,∀ z,
      texActualSharedUnitTokenMaterial hr gr ((R t).tapeB z)=texActualSharedUnitTokenMaterial hr gr (c.tapeB z) ∧
      rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr ((R t).tapeB z))))=
        rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z)))) ∧
      rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr ((R t).tapeB z))))=
        rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z))))) ∧
    (∀t≤endTime+1,(R t).state≠returned) := by
  intro W E A D Q rawFull oldFull full allocatorStop home low high oldA gr highB H raw base U V read token first last put
    old B ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord c unit launch core lift zero returned entry
    code prod live done S P R wrap L e u m Bp B0 Bc q50 input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  let shortSeed:=phaseSpliceView (0:Fin 116) c
  let cRaw:=texActualSelectedOuterStartupProject hg shortSeed
  have hdr : unaryCountHeader base cRaw.tapeB cRaw.headB s := by
    intro i hi
    have h:=input.2.1.header i hi
    rw [←input.2.1.poseB] at h
    exact h
  have atPrep : c.state=entry := by
    have gate:=input.1
    rw [ite_eq_right (Nat.ne_of_gt positive)] at gate
    exact gate
  let j0 : Fin k:=⟨0,kPos⟩
  have actualHead:=input.2.2.1 0 positive
  have bits:=texActualSelectedFullReaderColumnMaterial hA hrA hB hp hd hr hg raw enc (c.tapeB c.headB) j0
  have chosenHead : token (c.tapeB c.headB)=true ∧ first (c.tapeB c.headB)=true := by
    have e0 : Bparent+Int.ofNat 0=c.headB := by
      change Bparent+0=c.headB
      rw [Int.add_zero,input.2.1.poseB]
    have h:=actualHead
    change token (c.tapeB (Bparent+Int.ofNat 0))=true ∧ first (c.tapeB (Bparent+Int.ofNat 0))=decide ((0:Nat)=0) ∧ _ at h
    rw [e0] at h
    exact ⟨h.1,h.2.1⟩
  have rawTok:=bits.2.2.1.symm.trans chosenHead.1
  have rawFirst:=bits.2.2.2.1.symm.trans chosenHead.2
  have tok : texPositiveChildStartInReservedB hd hr (stationarySlotOld gr (c.tapeB c.headB))=true := by
    exact texPositiveChildStartInReservedBOfAuthored hd hr
      (stationarySlotOld gr (c.tapeB c.headB)) rawTok rawFirst
  have native:=texActualSelectedFullStartupOuterHomeReadyWithVisitsAndNavTiles hg ha0 hN hw ha hA hrA h0 hc hb hp hB hd hr hs hinner
    c blocks K s positive KPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    hdr frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  obtain ⟨firstPaid,late,bound,rest⟩:=native
  refine ⟨firstPaid,late,bound,?_⟩
  intro localPaid cut paid
  obtain ⟨allocPaid,ap,ab,early,hit,atA,atB,outerFields,_allocVisits,long,short,bshort,headerFirst,unique,visits,navTiles⟩:=rest
  refine ⟨allocPaid,ap,ab,?_⟩
  intro endTime oldSeed out permanentA stationaryB stationEnd stationData
  have wPos : 0<W.startupModes := Nat.zero_lt_of_lt allocatorStop.isLt
  let seed : Configuration W.startupModes A D:=⟨⟨0,wPos⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩
  have seedEq : oldSeed=seed := by rfl
  have earlier : ∀ t<endTime,(run oldFull seed t).state≠allocatorStop := by
    intro t ht
    have h:=early t ht
    change (run oldFull oldSeed t).state≠allocatorStop at h
    rwa [seedEq] at h
  have atStop : (run oldFull seed endTime).state=allocatorStop := by
    have h:=hit
    change (run oldFull oldSeed endTime).state=allocatorStop at h
    rwa [seedEq] at h
  have firstOld : ∀ t<endTime,(run oldFull oldSeed t).state≠allocatorStop := by
    intro t ht
    rw [seedEq]
    exact earlier t ht
  have hitOld : (run oldFull oldSeed endTime).state=allocatorStop := by
    rw [seedEq]
    exact atStop
  have mounted:=texActualR6PreparedEnlargedCleanGuidedFullStartupPaidPrefixMaterial W mirrorCodec hg hd hr old rawFull
    (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))) allocatorStop oldA H B
    ingressEntry direct suffix repaintStart movingEntry token T rootEntry home low wPos launch high unit c
    source coins (0:Fin 1) ordinal coin cursor endTime latch tok atPrep earlier atStop
  obtain ⟨_entry,actualRun,physical,finalState,_safe,work⟩:=mounted
  have aFields (t : Nat) (ht:t≤endTime) :
      (R (t+1)).tapeA=(run oldFull oldSeed t).tapeA ∧
      (R (t+1)).headA=(run oldFull oldSeed t).headA ∧
      (R (t+1)).headB=(run oldFull oldSeed t).headB ∧
      ∀ z,stationarySlotOld gr ((R (t+1)).tapeB z)=stationarySlotOld gr ((run oldFull oldSeed t).tapeB z) := by
    have f : (R (t+1)).tapeA=(run oldFull seed t).tapeA ∧
      (R (t+1)).headA=(run oldFull seed t).headA ∧
      (R (t+1)).headB=(run oldFull seed t).headB ∧
      ∀ z,stationarySlotOld gr ((R (t+1)).tapeB z)=stationarySlotOld gr ((run oldFull seed t).tapeB z) :=physical t ht
    rwa [←seedEq] at f
  obtain ⟨aEnd,headAEnd,headBEnd,bEnd⟩:=aFields endTime (Nat.le_refl _)
  change out.tapeA=(run oldFull oldSeed endTime).tapeA at aEnd
  change out.headA=(run oldFull oldSeed endTime).headA at headAEnd
  change out.headB=(run oldFull oldSeed endTime).headB at headBEnd
  change ∀ z,stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr ((run oldFull oldSeed endTime).tapeB z) at bEnd
  have originalFields : ∀ t≤endTime+1,∀ z,
      permanentA ((R t).tapeA z)=permanentA (c.tapeA z) ∧
      stationaryB ((R t).tapeB z)=stationaryB (c.tapeB z) ∧
      stationEnd ((R t).tapeB z)=stationEnd (c.tapeB z) ∧
      stationData ((R t).tapeB z)=stationData (c.tapeB z) := by
    intro t ht z
    cases t with
    | zero => exact ⟨rfl,rfl,rfl,rfl⟩
    | succ t =>
      obtain ⟨aWord,_,_,bWord⟩:=aFields t (Nat.le_of_succ_le_succ ht)
      have oldFields := texSelectedFullStartupOuterOriginalFieldsEveryPrefix hg ha0 hN hw ha hA hrA h0 hc hb hs hinner hp hB hd hr blocks K shortSeed t z
      refine ⟨?_,?_,?_,?_⟩
      · rw [aWord]
        exact oldFields.1
      · change texSelectedStartupDeepB h0 hc hb hp hB hd hr (stationarySlotOld gr ((R (t+1)).tapeB z))=
          texSelectedStartupDeepB h0 hc hb hp hB hd hr (stationarySlotOld gr (c.tapeB z))
        rw [bWord z]
        exact oldFields.2.1
      · change stationaryTaggedSlotLast (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr ((R (t+1)).tapeB z))))=
          stationaryTaggedSlotLast (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z))))
        rw [bWord z]
        exact oldFields.2.2.1
      · change texSelectedStartupStationaryData (b:=b) hp hd hr (stationarySlotOld gr ((R (t+1)).tapeB z))=
          texSelectedStartupStationaryData (b:=b) hp hd hr (stationarySlotOld gr (c.tapeB z))
        rw [bWord z]
        exact oldFields.2.2.2
  have originalChart : ∀ t≤endTime+1,∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg enc ((R t).tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L)) := by
    intro t ht
    exact texSelectedStartupStationaryColumnsOfActualI1 hg ha hA hrA hinner hp hB hd hr enc c (R t)
      A1 Bparent s L logical.data logical.head ownsB input.2.1 (fun z=>(originalFields t ht z).2.2.2)
  refine ⟨finalState,headAEnd.trans atA,headBEnd.trans atB,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,work,originalFields,originalChart,firstOld,hitOld,?_,aEnd,?_,?_⟩
  · intro t ht
    cases t with
    | zero =>
      change ownsA c.headA ∧ ownsB c.headB
      have a0:=(frameA 0 (Nat.two_pow_pos _)).1
      have b0:=(frameB 0 (Nat.two_pow_pos _)).1
      change ownsA (c.headA+0) at a0
      change ownsB (c.headB+0) at b0
      simpa only [Int.add_zero] using And.intro a0 b0
    | succ t =>
      obtain ⟨_,aHead,bHead,_⟩:=aFields t (by omega)
      rw [aHead,bHead]
      have tFit : t≤endTime := Nat.le_of_succ_le_succ ht
      exact visits t tFit
  · intro t ht z
    cases t with
    | zero =>rfl
    | succ t =>
      obtain ⟨aWord,_,_,_⟩:=aFields t (by omega)
      rw [aWord]
      have tFit : t≤endTime := Nat.le_of_succ_le_succ ht
      exact (outerFields t tFit z).1
  · intro t ht z
    exact (aFields t ht).2.2.2 z
  · intro t ht
    let loc:=texActualR6StartupSentinelProducerLocalMaterial W
    let mode:=fun i : Fin W.startupModes=>lift (texActualR6CoreModeMaterial q W 0 (loc i))
    have eq : R (t+1)=((⟨mode (run full seed t).state,(run full seed t).tapeA,
      (run full seed t).tapeB,(run full seed t).headA,(run full seed t).headB⟩) : Configuration Q A D) :=
      actualRun t ht
    have fields:=congrArg (fun x : Configuration Q A D=>x.tapeB) eq
    change (R (t+1)).tapeB=(run full seed t).tapeB at fields
    rwa [←seedEq] at fields
  · intro i hi
    rw [aEnd]
    exact long i hi
  · intro i hi
    rw [aEnd]
    exact short i hi
  · intro i hi
    rw [bEnd (B0+Int.ofNat i)]
    exact bshort i hi
  · intro i hi
    rw [bEnd (c.headB+Int.ofNat i)]
    exact headerFirst i hi
  · intro z lo hi
    rw [aEnd]
    exact unique z lo hi
  · intro j hj t ht
    rw [aEnd]
    exact (navTiles j hj t ht).1
  · intro j hj t ht
    rw [aEnd]
    exact (navTiles j hj t ht).2

  · intro t ht z
    cases t with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ t =>
      have tFit:t≤endTime:=Nat.le_of_succ_le_succ ht
      let loc:=texActualR6StartupSentinelProducerLocalMaterial W
      let mode:=fun i:Fin W.startupModes=>lift (texActualR6CoreModeMaterial q W 0 (loc i))
      have eq:R (t+1)=((⟨mode (run full seed t).state,(run full seed t).tapeA,
        (run full seed t).tapeB,(run full seed t).headA,(run full seed t).headB⟩):Configuration Q A D):=actualRun t tFit
      have same:(R (t+1)).tapeB=(run full oldSeed t).tapeB:=by
        have fields:=congrArg (fun x:Configuration Q A D=>x.tapeB) eq
        change (R (t+1)).tapeB=(run full seed t).tapeB at fields
        rwa [←seedEq] at fields
      exact texActualSelectedEnlargedGuidedStartupBpHeaderDigitsMaterial mirrorCodec hg ha0 hN hw ha hA hrA h0 hc hb hs hinner hp hB hd hr
        blocks K (phaseSpliceView (0:Fin 116) c) t (run full oldSeed t).tapeB (R (t+1)).tapeB rfl
        (fun w=>congrArg (fun tape=>texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (tape w)) same) z

  · intro t ht
    cases t with
    | zero =>
      change c.state≠returned
      rw [atPrep]
      exact (texActualFirstStartupSentinelModesNeverReturnedMaterial q opening closing W allocatorStop).1
    | succ t =>
      have tFit:t≤endTime:=Nat.le_of_succ_le_succ ht
      let loc:=texActualR6StartupSentinelProducerLocalMaterial W
      let mode:=fun i:Fin W.startupModes=>lift (texActualR6CoreModeMaterial q W 0 (loc i))
      have eq:R (t+1)=((⟨mode (run full seed t).state,(run full seed t).tapeA,
        (run full seed t).tapeB,(run full seed t).headA,(run full seed t).headB⟩):Configuration Q A D):=actualRun t tFit
      rw [eq]
      exact (texActualFirstStartupSentinelModesNeverReturnedMaterial q opening closing W allocatorStop).2.1
        (loc (run full seed t).state)

end TwoTapes.Physical.Preparation
