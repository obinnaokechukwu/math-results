module
public import WindowTexActualSelectedFixedR6EnlargedGuidedPositiveStartupProducerFullNavMaterialAndHeaderPrefixesAndNonreturn
public import WindowTexActualSelectedFixedR6MarkedHomeCornerPaidMaterialAndNonreturn
public import WindowTexActualQuietPhysicalWorkConcatMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual enlarged W-guide-authoring startup home/corner continues on the distinct chosen P, with physical reserving blocks kept separate from the unchanged logical lanes k. All measured physical paid clocks and same-witness original raw field/record/navigation charts are preserved. The new outer guide chart must be supplied by the actual independent producing-mode measurement; no old compact P identity or new W-chart premise is asserted. -/
theorem texActualSelectedFixedR6EnlargedGuidedPositiveStartupCornerFullNavMaterialAndHeaderPrefixesAndNonreturn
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
    (s+4*L+1+(blocks+2)*m≤SB*L) →
    ∃ firstPaid,q50<firstPaid ∧ firstPaid≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let cut:=firstPaid+localPaid+(4*(L+L)+1+(blocks+1)*(m+m)+m+m)
    let arithPaid:=if e=0 then 2+s else u+u
    ∃ allocPaid,0<allocPaid ∧ allocPaid≤(K+11)*L ∧
    let firstCut:=cut+arithPaid+allocPaid+1
    let homeLen:=K*L
    let cornerPaid:=(if K%2=0 then 1 else m)+1
    let stampedSeed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
    let producer:=R firstCut
    let out:=R (firstCut+(homeLen+cornerPaid))
    let cmode:=fun i : Fin 3=>lift (texActualR6CoreModeMaterial q W 0 (texActualR6StartupRightCornerLocalModeMaterial W i))
    let permanentA:=fun w : Fin A=>texSelectedStartupDeepA ha0 hN hw ha hA hrA (stationarySlotOld (by decide : 0<2) w)
    let stationaryB:=fun w : Fin D=>texSelectedStartupDeepB h0 hc hb hp hB hd hr (stationarySlotOld gr w)
    let stationEnd:=fun w : Fin D=>stationaryTaggedSlotLast (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr w)))
    let stationData:=fun w : Fin D=>texSelectedStartupStationaryData (b:=b) hp hd hr (stationarySlotOld gr w)
    producer.state=Fin.castSucc prod ∧
    out.state=cmode 2 ∧ out.headA=A1 ∧ out.headB=Bc-1 ∧
    0<cornerPaid ∧ cornerPaid≤m+1 ∧
    (∀ t≤firstCut+(homeLen+cornerPaid),ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (out.tapeA z)=stationarySlotOld (by decide : 0<2) (producer.tapeA z)) ∧
    out.tapeB=producer.tapeB ∧
    producer.tapeB=(run full stampedSeed (cut+arithPaid+allocPaid)).tapeB ∧
    (∀ i<homeLen,stationarySlotPayload (by decide : 0<2) (out.tapeA (producer.headA-Int.ofNat i))=
      if i=K*m-1 then (1:Fin 2) else 0) ∧
    (∀ i<L,let w:=stationarySlotOld (by decide : 0<2) (out.tapeA (c.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hrA w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hrA w))=decide (i+1=L)) ∧
    (∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (out.tapeA (c.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hrA w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA w))=decide (i+1=m)) ∧
    (∀ i<m,unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr (out.tapeB (B0+Int.ofNat i))))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i<s,(texChildHeaderPackedWriter hd).first (unitRulerOld hr (stationarySlotOld gr (out.tapeB (c.headB+Int.ofNat i))))=decide (i=0)) ∧
    (∀ t≤firstCut+(homeLen+cornerPaid),texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) ∧
    (∀ t≤firstCut+(homeLen+cornerPaid),∀ z,permanentA ((R t).tapeA z)=permanentA (c.tapeA z) ∧
      stationaryB ((R t).tapeB z)=stationaryB (c.tapeB z) ∧
      stationEnd ((R t).tapeB z)=stationEnd (c.tapeB z) ∧
      stationData ((R t).tapeB z)=stationData (c.tapeB z)) ∧
    (∀ t≤firstCut+(homeLen+cornerPaid),∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg enc ((R t).tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L))) ∧
    (∀ t<cut+arithPaid+allocPaid,(run oldFull stampedSeed t).state≠allocatorStop) ∧
    (run oldFull stampedSeed (cut+arithPaid+allocPaid)).state=allocatorStop ∧
    (∀ j<2^u,∀ t<K*m,low (stationarySlotOld (by decide : 0<2)
      (out.tapeA (c.headA+Int.ofNat (j*(K*m)+t))))=decide (t=0)) ∧
    (∀ j<2^u,∀ t<K*m,rulerHighBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hrA
      (stationarySlotOld (by decide : 0<2) (out.tapeA (c.headA+Int.ofNat (j*(K*m)+t))))))=decide (t+1=K*m)) ∧
    (∀ z,c.headA≤z → z≤c.headA+Int.ofNat (K*L-1) → home (stationarySlotOld (by decide : 0<2) (out.tapeA z))=decide (z=c.headA)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (out.tapeA z)=stationarySlotOld (by decide : 0<2) ((run oldFull stampedSeed (cut+arithPaid+allocPaid)).tapeA z)) ∧
    (∀ t≤firstCut+(homeLen+cornerPaid),∀ z,
      texActualSharedUnitTokenMaterial hr gr ((R t).tapeB z)=texActualSharedUnitTokenMaterial hr gr (c.tapeB z) ∧
      rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr ((R t).tapeB z))))=
        rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z)))) ∧
      rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr ((R t).tapeB z))))=
        rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z))))) ∧
    (∀t≤firstCut+(homeLen+cornerPaid),(R t).state≠returned) := by
  intro W E A D Q rawFull oldFull full allocatorStop home low high oldA gr highB H raw base U V read token first last put
    old B ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord c unit launch core lift zero returned entry
    code prod live done S P R wrap L e u m Bp B0 Bc q50 input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room
  have initial:=texActualSelectedFixedR6EnlargedGuidedPositiveStartupProducerFullNavMaterialAndHeaderPrefixesAndNonreturn hg ha0 hN hw ha hA hrA h0 hc hb hp hB hd hh hr hs hinner
    mirrorCodec enc kPos KPos source coins s epochStart row SB positive A1 Bparent logical ordinal coin cursor latch
    ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA
    old B ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord c input frameA frameB
    countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  obtain ⟨firstPaid,late,bound,rest⟩:=initial
  refine ⟨firstPaid,late,bound,?_⟩
  intro localPaid cut arithPaid
  obtain ⟨allocPaid,ap,ab,hit,aHead,bHead,visits,_initialOuter,_initialRawB,stampedB,long,short,bshort,headerFirst,unique,navTiles,firstWork,originalFields,originalChart,firstOld,hitOld,navHigh,producerAExact,producerHeader,producerSafe⟩:=rest
  refine ⟨allocPaid,ap,ab,?_⟩
  intro firstCut homeLen cornerPaid stampedSeed producer out cmode permanentA stationaryB stationEnd stationData
  let slots:=2^u
  let width:=K*m
  have slotsPos:0<slots:=Nat.two_pow_pos _
  have mPos:0<m:=Nat.two_pow_pos _
  have widthPos:0<width:=Nat.mul_pos KPos mPos
  have widthEq:slots*width=homeLen := by
    calc
      slots*width=K*(slots*m) := by dsimp [width]; ac_rfl
      _=K*L := congrArg (fun v:Nat=>K*v) (texLiteralAllocatorWidthTimesSlots s).1
      _=homeLen := rfl
  have park:ownsB producer.headB := (visits firstCut (Nat.le_refl _)).2
  have atA:producer.headA=c.headA+Int.ofNat (slots*width-1) := by
    rw [widthEq]
    exact aHead
  have homeLease : ∀ i<slots*width,ownsA (c.headA+Int.ofNat i) := by
    intro i hi
    rw [widthEq] at hi
    exact (navGrant i hi).1
  have homeChart : ∀ i<slots*width,home (stationarySlotOld (by decide : 0<2) (producer.tapeA (c.headA+Int.ofNat i)))=decide (i=0) := by
    intro i hi
    rw [widthEq] at hi
    have hiK : i<K*L := hi
    have nonneg : 0≤Int.ofNat i := Int.natCast_nonneg _
    have cap : Int.ofNat i≤Int.ofNat (K*L-1) := Int.ofNat_le.mpr (by omega)
    have fact : home (stationarySlotOld (by decide : 0<2) (producer.tapeA (c.headA+Int.ofNat i)))=
        decide (c.headA+Int.ofNat i=c.headA) :=
      unique (c.headA+Int.ofNat i) (by omega) (by
        change c.headA+Int.ofNat i≤c.headA+Int.ofNat (K*L-1)
        omega)
    have eq : c.headA+Int.ofNat i=c.headA ↔ i=0 := by
      simp only [Int.ofNat_eq_natCast]
      omega
    exact fact.trans (decide_eq_decide.mpr eq)
  have shortChart : ∀ i<m,highB (producer.tapeB (B0+Int.ofNat i))=decide (i+1=m) := by
    intro i hi
    change rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr
      (stationarySlotOld gr (producer.tapeB (B0+Int.ofNat i)))))=_
    rw [bshort i hi]
    exact (rulerTwoBitsRead (decide (i=0)) (decide (i+1=m))).2
  have align : B0+Int.ofNat (m-1)=Bc-2 :=
    (texActualSelectedArithmeticBLeaseFromPlacement s blocks positive Bp ownsB scratchB arithB corridor deposit author).2.2.symm
  have grant : ∀ z, B0≤z → z≤Bc-1 → ownsB z := by
    intro z lo hi
    have bpPose:c.headB=Bparent := input.2.1.poseB
    have left : Bparent≤B0 := by
      change Bparent≤c.headB+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
      rw [bpPose]
      simp only [Int.ofNat_eq_natCast]
      omega
    have roomCast : Int.ofNat (s+4*L+1+(blocks+2)*m)≤Int.ofNat (SB*L) := Int.ofNat_le.mpr room
    have right : Bc≤Bparent+Int.ofNat (SB*L) := by
      change c.headB+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)≤Bparent+Int.ofNat (SB*L)
      rw [bpPose]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add] at roomCast ⊢
      omega
    have zLt : z<Bparent+Int.ofNat (SB*L) := by omega
    exact (input.2.2.2.2.2.2.2.2 z (left.trans lo) zLt).1
  have measured:=texActualSelectedFixedR6MarkedHomeCornerPaidMaterialAndNonreturn W ha0 hN hw ha hA hrA hb hB hp hd hh hr hg hinner
    enc old full allocatorStop B ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord source coins
    ordinal coin cursor slots width m K slotsPos widthPos mPos latch c.headA B0 Bc producer ownsA ownsB park atA homeLease
    bHead align grant hit homeChart navTiles shortChart
  obtain ⟨cp,cb,mode,finalA,finalB,postFields,marker,_exterior,postWork,postSafe⟩:=measured
  let C:=run S producer
  have postEnd : out=C (slots*width+cornerPaid) := by
    rw [widthEq]
    exact texActualPhysicalRunAddMaterial S c firstCut (homeLen+cornerPaid)
  have ownAll (t : Nat) (ht:t≤firstCut+(homeLen+cornerPaid)) : ownsA (R t).headA ∧ ownsB (R t).headB := by
    by_cases small:t≤firstCut
    · exact visits t small
    · let i:=t-firstCut
      have iFit:i≤slots*width+cornerPaid := by rw [widthEq]; dsimp [i]; omega
      have date:firstCut+i=t := by dsimp [i]; omega
      have eq : R t=C i := by rw [←date]; exact texActualPhysicalRunAddMaterial S c firstCut i
      rw [eq]
      exact (postFields i iFit).2.2
  have endFields:=postFields (slots*width+cornerPaid) (Nat.le_refl _)
  have aSame : ∀ z,stationarySlotOld (by decide : 0<2) (out.tapeA z)=stationarySlotOld (by decide : 0<2) (producer.tapeA z) := by
    rw [postEnd]
    exact endFields.1
  have bSame : out.tapeB=producer.tapeB := by
    rw [postEnd]
    exact endFields.2.1
  have work:=texActualQuietPhysicalWorkConcatEveryPrefixMaterial S c (originalPaperPreDriver P) source coins wrap
    cursor ordinal firstCut (slots*width+cornerPaid) firstWork postWork
  rw [widthEq] at work
  have producerB : producer.tapeB=(run full stampedSeed (cut+arithPaid+allocPaid)).tapeB :=
    stampedB (cut+arithPaid+allocPaid) (Nat.le_refl _)
  have protectedAfter (t : Nat) (ht:t≤firstCut+(homeLen+cornerPaid)) (z : Int) :
      permanentA ((R t).tapeA z)=permanentA (c.tapeA z) ∧
      stationaryB ((R t).tapeB z)=stationaryB (c.tapeB z) ∧
      stationEnd ((R t).tapeB z)=stationEnd (c.tapeB z) ∧
      stationData ((R t).tapeB z)=stationData (c.tapeB z) := by
    by_cases small:t≤firstCut
    · exact originalFields t small z
    · let i:=t-firstCut
      have iFit:i≤slots*width+cornerPaid := by rw [widthEq]; dsimp [i]; omega
      have date:firstCut+i=t := by dsimp [i]; omega
      have eq : R t=C i := by rw [←date]; exact texActualPhysicalRunAddMaterial S c firstCut i
      have here:=postFields i iFit
      have initial:=originalFields firstCut (Nat.le_refl _) z
      have deepA : permanentA ((C i).tapeA z)=permanentA (producer.tapeA z) :=
        congrArg (texSelectedStartupDeepA ha0 hN hw ha hA hrA) (here.1 z)
      have echoB : (C i).tapeB=producer.tapeB := here.2.1
      have finalDeep : stationaryB ((C i).tapeB z)=stationaryB (c.tapeB z) := by
        rw [echoB]
        exact initial.2.1
      have finalEnd : stationEnd ((C i).tapeB z)=stationEnd (c.tapeB z) := by
        rw [echoB]
        exact initial.2.2.1
      have finalData : stationData ((C i).tapeB z)=stationData (c.tapeB z) := by
        rw [echoB]
        exact initial.2.2.2
      rw [eq]
      exact ⟨deepA.trans initial.1,finalDeep,finalEnd,finalData⟩
  have chartAfter (t : Nat) (ht:t≤firstCut+(homeLen+cornerPaid)) (i : Nat) (hi:i<4*L+1) (j : Fin k) :
      texActualSelectedRecordColumnMaterial hp hd hr hg enc ((R t).tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L)) := by
    by_cases small:t≤firstCut
    · exact originalChart t small i hi j
    · let n:=t-firstCut
      have nFit:n≤slots*width+cornerPaid := by rw [widthEq]; dsimp [n]; omega
      have date:firstCut+n=t := by dsimp [n]; omega
      have eq : R t=C n := by rw [←date]; exact texActualPhysicalRunAddMaterial S c firstCut n
      have echo : (R t).tapeB=producer.tapeB := (congrArg Configuration.tapeB eq).trans (postFields n nFit).2.1
      rw [echo]
      exact originalChart firstCut (Nat.le_refl _) i hi j
  refine ⟨hit,?_,?_,?_,cp,cb,ownAll,aSame,bSame,producerB,?_,?_,?_,?_,?_,work,protectedAfter,chartAfter,firstOld,hitOld,?_,?_,?_,?_,?_,?_⟩
  · rw [postEnd]
    exact mode
  · rw [postEnd]
    exact finalA.trans input.2.1.poseA
  · rw [postEnd]
    exact finalB
  · intro i hi
    rw [postEnd]
    have fit:i<slots*width := by rw [widthEq]; exact hi
    exact marker i fit
  · intro i hi
    rw [aSame]
    exact long i hi
  · intro i hi
    rw [aSame]
    exact short i hi
  · intro i hi
    rw [bSame]
    exact bshort i hi
  · intro i hi
    rw [bSame]
    exact headerFirst i hi
  · intro j hj t ht
    rw [aSame]
    exact navTiles j hj t ht
  · intro j hj t ht
    rw [aSame]
    exact navHigh j hj t ht
  · intro z lo hi
    rw [aSame]
    exact unique z lo hi
  · intro z
    exact (aSame z).trans (congrArg (fun tape=>stationarySlotOld (by decide : 0<2) (tape z)) producerAExact)

  · intro t ht z
    by_cases small:t≤firstCut
    · exact producerHeader t small z
    · let n:=t-firstCut
      have nFit:n≤slots*width+cornerPaid:=by rw [widthEq]; dsimp [n]; omega
      have date:firstCut+n=t:=by dsimp [n]; omega
      have eq:R t=C n:=by rw [←date]; exact texActualPhysicalRunAddMaterial S c firstCut n
      have echo:(R t).tapeB=producer.tapeB:=(congrArg Configuration.tapeB eq).trans (postFields n nFit).2.1
      rw [echo]
      exact producerHeader firstCut le_rfl z

  · intro t ht
    by_cases small:t≤firstCut
    · exact producerSafe t small
    · let n:=t-firstCut
      have nFit:n≤slots*width+cornerPaid:=by rw [widthEq]; dsimp [n]; omega
      have date:firstCut+n=t:=by dsimp [n]; omega
      have eq:R t=C n:=by rw [←date]; exact texActualPhysicalRunAddMaterial S c firstCut n
      rw [eq]
      exact postSafe n nFit

end TwoTapes.Physical.Preparation
