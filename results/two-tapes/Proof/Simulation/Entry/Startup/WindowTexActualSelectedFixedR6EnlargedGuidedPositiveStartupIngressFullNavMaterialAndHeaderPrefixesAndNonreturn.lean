module
public import WindowTexActualSelectedFixedR6EnlargedGuidedPositiveStartupCornerFullNavMaterialAndHeaderPrefixesAndNonreturn
public import WindowTexActualSelectedFixedR6BpIngressAllProtectedPaidMaterialAndNonreturn
public import WindowTexActualQuietPhysicalWorkConcatMaterial
public import WindowTexActualSelectedEnlargedGuidedStartupBpHeaderDigitsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual enlarged W-guide-authoring startup through Bp ingress continues on the distinct chosen P, with physical reserving blocks kept separate from the unchanged logical lanes k. All measured physical paid clocks and same-witness original raw field/record/navigation charts are preserved. The new outer guide chart must be supplied by the actual independent producing-mode measurement; no old compact P identity or new W-chart premise is asserted. -/
theorem texActualSelectedFixedR6EnlargedGuidedPositiveStartupIngressFullNavMaterialAndHeaderPrefixesAndNonreturn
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
    (ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA writeGuide : Int → Prop) :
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
    let longLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let longHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let shortLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let shortHi:=high
    let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr blocks longLo longHi shortLo shortHi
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
    ∀ (old : Table q A D)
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
    (∀ z,Bparent≤z → z≤Bc-1 → writeGuide z) →
    ∃ firstPaid,q50<firstPaid ∧ firstPaid≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let cut:=firstPaid+localPaid+(4*(L+L)+1+(blocks+1)*(m+m)+m+m)
    let arithPaid:=if e=0 then 2+s else u+u
    ∃ allocPaid,0<allocPaid ∧ allocPaid≤(K+11)*L ∧
    let firstCut:=cut+arithPaid+allocPaid+1
    let homeLen:=K*L
    let cornerPaid:=(if K%2=0 then 1 else m)+1
    let cornerAt:=firstCut+(homeLen+cornerPaid)
    let stampedSeed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
    let producer:=R firstCut
    let beforeBp:=R cornerAt
    let bpPaid:=1+((blocks+2)*(m+m)+4*(L+L))+(s+1)
    let out:=R (cornerAt+(bpPaid+1))
    let next:=lift (texActualR6CoreModeMaterial q W 14 ingressEntry)
    let guideRead:=texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr
    let permanentA:=fun w : Fin A=>texSelectedStartupDeepA ha0 hN hw ha hA hrA (stationarySlotOld (by decide : 0<2) w)
    let stationaryB:=fun w : Fin D=>texSelectedStartupDeepB h0 hc hb hp hB hd hr (stationarySlotOld gr w)
    let stationEnd:=fun w : Fin D=>stationaryTaggedSlotLast (texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr w)))
    let stationData:=fun w : Fin D=>texSelectedStartupStationaryData (b:=b) hp hd hr (stationarySlotOld gr w)
    0<cornerPaid ∧ cornerPaid≤m+1 ∧ 0<bpPaid ∧ bpPaid≤(2*(blocks+2)+11)*L ∧
    out.state=next ∧ out.headA=A1 ∧ out.headB=Bparent ∧ out.tapeA=beforeBp.tapeA ∧
    (∀ i<homeLen,stationarySlotPayload (by decide : 0<2) (out.tapeA (producer.headA-Int.ofNat i))=
      if i=K*m-1 then (1:Fin 2) else 0) ∧
    (∀ i<L,let w:=out.tapeA (c.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L)) ∧
    (∀ i<m,let w:=out.tapeA (c.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m)) ∧
    (∀ z,Bparent≤z → z≤Bc-1 → guideRead (out.tapeB z)=(if z=Bparent ∨ z=Bc-1 then 1 else 0)) ∧
    (∀ z,stationarySlotPayload gr (out.tapeB z)=stationarySlotPayload gr (beforeBp.tapeB z)) ∧
    (∀ z,z<Bparent ∨ Bc-1<z → out.tapeB z=beforeBp.tapeB z) ∧
    (∀ t≤cornerAt+(bpPaid+1),ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤cornerAt+(bpPaid+1),texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) ∧
    (∀ z,stationarySlotPayload gr (out.tapeB z)=
      stationarySlotPayload gr ((run full stampedSeed (cut+arithPaid+allocPaid)).tapeB z)) ∧
    (∀ t≤bpPaid+1,(run S beforeBp t).tapeA=beforeBp.tapeA) ∧
    (∀ t≤bpPaid+1,∀ z,
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr ((run S beforeBp t).tapeB z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (beforeBp.tapeB z)) ∧
    (∀ t≤cornerAt+(bpPaid+1),∀ z,permanentA ((R t).tapeA z)=permanentA (c.tapeA z) ∧
      stationaryB ((R t).tapeB z)=stationaryB (c.tapeB z) ∧
      stationEnd ((R t).tapeB z)=stationEnd (c.tapeB z) ∧
      stationData ((R t).tapeB z)=stationData (c.tapeB z)) ∧
    (∀ t≤cornerAt+(bpPaid+1),∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg enc ((R t).tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L))) ∧
    (∀ t<cut+arithPaid+allocPaid,(run oldFull stampedSeed t).state≠allocatorStop) ∧
    (run oldFull stampedSeed (cut+arithPaid+allocPaid)).state=allocatorStop ∧
    (∀ j<2^u,∀ t<K*m,low (stationarySlotOld (by decide : 0<2)
      (out.tapeA (c.headA+Int.ofNat (j*(K*m)+t))))=decide (t=0)) ∧
    beforeBp.tapeB=(run full stampedSeed (cut+arithPaid+allocPaid)).tapeB ∧
    out=run S beforeBp (bpPaid+1) ∧
    (∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (out.tapeB z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (beforeBp.tapeB z)) ∧
    (∀ j<2^u,∀ t<K*m,rulerHighBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hrA
      (stationarySlotOld (by decide : 0<2) (out.tapeA (c.headA+Int.ofNat (j*(K*m)+t))))))=decide (t+1=K*m)) ∧
    (∀ z,c.headA≤z → z≤c.headA+Int.ofNat (K*L-1) → home (stationarySlotOld (by decide : 0<2) (out.tapeA z))=decide (z=c.headA)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (out.tapeA z)=stationarySlotOld (by decide : 0<2) ((run oldFull stampedSeed (cut+arithPaid+allocPaid)).tapeA z)) ∧
    (∀ t≤cornerAt+(bpPaid+1),∀ z,
      texActualSharedUnitTokenMaterial hr gr ((R t).tapeB z)=texActualSharedUnitTokenMaterial hr gr (c.tapeB z) ∧
      rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr ((R t).tapeB z))))=
        rulerLowBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z)))) ∧
      rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr ((R t).tapeB z))))=
        rulerHighBit (texHeaderFlags hd (unitRulerOld hr (stationarySlotOld gr (c.tapeB z))))) ∧
    (∀t≤cornerAt+(bpPaid+1),(R t).state≠returned) := by
  intro W E A D Q rawFull oldFull full allocatorStop home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U V read token first last put
    old ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord c unit launch core lift zero returned entry
    code prod live done S P R wrap L e u m Bp B0 Bc q50 input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant
  have startup:=texActualSelectedFixedR6EnlargedGuidedPositiveStartupCornerFullNavMaterialAndHeaderPrefixesAndNonreturn (blocks:=blocks)
    hg ha0 hN hw ha hA hrA h0 hc hb hp hB hd hh hr hs hinner
    mirrorCodec enc kPos KPos source coins s epochStart row SB positive A1 Bparent logical ordinal coin cursor latch
    ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA
    old B ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord c input frameA frameB
    countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room
  obtain ⟨firstPaid,late,bound,rest⟩:=startup
  refine ⟨firstPaid,late,bound,?_⟩
  intro localPaid cut arithPaid
  obtain ⟨allocPaid,ap,ab,rest⟩:=rest
  refine ⟨allocPaid,ap,ab,?_⟩
  intro firstCut homeLen cornerPaid cornerAt stampedSeed producer beforeBp bpPaid out next guideRead permanentA stationaryB stationEnd stationData
  obtain ⟨_producerMode,cornerMode,cornerA,cornerB,cornerPos,cornerBound,cornerVisits,_aSame,bSame,producerB,marker,long,short,_bshort,header,startupWork,cornerOriginalFields,cornerOriginalChart,firstOld,hitOld,cornerNav,cornerHigh,cornerOrigin,cornerRawA,cornerHeader,cornerSafe⟩:=rest
  have mp:0<m:=Nat.two_pow_pos _
  have fit:m≤L := by
    change 2^texShortExponent s≤2^s
    exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ _)
  have sFit:s≤L := Nat.le_of_lt Nat.lt_two_pow_self
  have laneCrosswalk:W.blocks=blocks := rfl
  have exactLayout : Bc=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(W.blocks+2)*m) := by
    rw [laneCrosswalk,←input.2.1.poseB]
  have oneK:1≤K:=KPos
  have aLen:L≤K*L := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right L oneK
  have leaseA : ∀ i<L,ownsA (beforeBp.headA+Int.ofNat i) := by
    intro i hi
    rw [cornerA,←input.2.1.poseA]
    exact (navGrant i (hi.trans_le aLen)).1
  have leaseB : ∀ z,Bparent≤z → z≤Bc-1 → ownsB z ∧ writeGuide z := by
    intro z lo hi
    have roomCast : Int.ofNat (s+4*L+1+(blocks+2)*m)≤Int.ofNat (SB*L) := Int.ofNat_le.mpr room
    have bcle : Bc≤Bparent+Int.ofNat (SB*L) := by
      change c.headB+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)≤Bparent+Int.ofNat (SB*L)
      rw [input.2.1.poseB]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add] at roomCast ⊢
      omega
    have zLt : z<Bparent+Int.ofNat (SB*L) := by omega
    exact ⟨(input.2.2.2.2.2.2.2.2 z lo zLt).1,guideGrant z lo hi⟩
  have longAt : ∀ i<L,let w:=beforeBp.tapeA (beforeBp.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L) := by
    intro i hi
    change longLo (beforeBp.tapeA (beforeBp.headA+Int.ofNat i))=_ ∧ longHi (beforeBp.tapeA (beforeBp.headA+Int.ofNat i))=_
    rw [cornerA,←input.2.1.poseA]
    exact long i hi
  have shortAt : ∀ i<m,let w:=beforeBp.tapeA (beforeBp.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m) := by
    intro i hi
    change shortLo (beforeBp.tapeA (beforeBp.headA+Int.ofNat i))=_ ∧ shortHi (beforeBp.tapeA (beforeBp.headA+Int.ofNat i))=_
    rw [cornerA,←input.2.1.poseA]
    exact short i hi
  have headerAt : ∀ i<s,(texChildHeaderPackedWriter hd).first
      (unitRulerOld hr (stationarySlotOld gr (beforeBp.tapeB (Bparent+Int.ofNat i))))=decide (i=0) := by
    intro i hi
    rw [←input.2.1.poseB]
    exact header i hi
  have measured:=texActualSelectedFixedR6BpIngressAllProtectedPaidMaterialAndNonreturn W ha0 hN hw ha hA hrA h0 hc hb hB hp hd hh hr hg
    hinner enc old full allocatorStop ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord
    source coins ordinal coin cursor L m s mp fit positive sFit latch Bparent Bc beforeBp ownsA ownsB writeGuide exactLayout
    cornerB leaseA leaseB cornerMode longAt shortAt headerAt
  obtain ⟨bpAllA,bpAllObs,_lastEcho,bpPos,bpBound,_bpMount,_terminal,finalMode,finalA,finalB,finalTapeA,finalTags,finalOuter,finalExterior,bpVisits,bpWork,bpSafe⟩:=measured
  let C:=run S beforeBp
  have outEq:out=C (bpPaid+1) := texActualPhysicalRunAddMaterial S c cornerAt (bpPaid+1)
  have sameA : out.tapeA=beforeBp.tapeA := by rw [outEq]; exact finalTapeA
  have beforeExact : beforeBp.tapeB=(run full stampedSeed (cut+arithPaid+allocPaid)).tapeB :=
    bSame.trans producerB
  have finalObs : ∀ z,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (out.tapeB z)=
      texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (beforeBp.tapeB z) := by
    intro z
    rw [outEq]
    exact bpAllObs (bpPaid+1) (Nat.le_refl _) z
  have allVisits (t : Nat) (ht:t≤cornerAt+(bpPaid+1)) : ownsA (R t).headA ∧ ownsB (R t).headB := by
    by_cases small:t≤cornerAt
    · exact cornerVisits t small
    · let i:=t-cornerAt
      have fitTime:i≤bpPaid+1 := by dsimp [i]; omega
      have date:cornerAt+i=t := by dsimp [i]; omega
      have eq : R t=C i := by rw [←date]; exact texActualPhysicalRunAddMaterial S c cornerAt i
      rw [eq]
      exact bpVisits i fitTime
  have work:=texActualQuietPhysicalWorkConcatEveryPrefixMaterial S c (originalPaperPreDriver P) source coins wrap
    cursor ordinal cornerAt (bpPaid+1) startupWork bpWork
  have bpDeepDataEnd (i : Nat) (hi:i≤bpPaid+1) (z : Int) :
      stationaryB ((C i).tapeB z)=stationaryB (beforeBp.tapeB z) ∧
      stationEnd ((C i).tapeB z)=stationEnd (beforeBp.tapeB z) ∧
      stationData ((C i).tapeB z)=stationData (beforeBp.tapeB z) := by
    have obs : texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr ((C i).tapeB z)=
        texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (beforeBp.tapeB z) :=
      bpAllObs i hi z
    exact ⟨congrArg (fun f=>f.2.2.2.2.2.2.2.1) obs,
      congrArg (fun f=>f.2.2.2.2.2.2.2.2.2.1) obs,
      congrArg (fun f=>f.2.2.2.2.2.2.2.2.1) obs⟩
  have allOriginal (t : Nat) (ht:t≤cornerAt+(bpPaid+1)) (z : Int) :
      permanentA ((R t).tapeA z)=permanentA (c.tapeA z) ∧
      stationaryB ((R t).tapeB z)=stationaryB (c.tapeB z) ∧
      stationEnd ((R t).tapeB z)=stationEnd (c.tapeB z) ∧
      stationData ((R t).tapeB z)=stationData (c.tapeB z) := by
    by_cases small:t≤cornerAt
    · exact cornerOriginalFields t small z
    · let i:=t-cornerAt
      have fitTime:i≤bpPaid+1 := by dsimp [i]; omega
      have date:cornerAt+i=t := by dsimp [i]; omega
      have eq : R t=C i := by rw [←date]; exact texActualPhysicalRunAddMaterial S c cornerAt i
      have aEq : (C i).tapeA=beforeBp.tapeA := bpAllA i fitTime
      have bFields:=bpDeepDataEnd i fitTime z
      have initial:=cornerOriginalFields cornerAt (Nat.le_refl _) z
      rw [eq]
      refine ⟨?_,?_,?_,?_⟩
      · rw [aEq]
        exact initial.1
      · exact bFields.1.trans initial.2.1
      · exact bFields.2.1.trans initial.2.2.1
      · exact bFields.2.2.trans initial.2.2.2
  have allOriginalChart (t : Nat) (ht:t≤cornerAt+(bpPaid+1)) (i : Nat) (hi:i<4*L+1) (j : Fin k) :
      texActualSelectedRecordColumnMaterial hp hd hr hg enc ((R t).tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L)) := by
    by_cases small:t≤cornerAt
    · exact cornerOriginalChart t small i hi j
    · let n:=t-cornerAt
      have nFit:n≤bpPaid+1 := by dsimp [n]; omega
      have date:cornerAt+n=t := by dsimp [n]; omega
      have eq : R t=C n := by rw [←date]; exact texActualPhysicalRunAddMaterial S c cornerAt n
      rw [eq]
      have dataEq := (bpDeepDataEnd n nFit (Bparent+Int.ofNat s+Int.ofNat i)).2.2
      have columnEq :
          texActualSelectedRecordColumnMaterial hp hd hr hg enc ((C n).tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j=
          texActualSelectedRecordColumnMaterial hp hd hr hg enc (beforeBp.tapeB (Bparent+Int.ofNat s+Int.ofNat i)) j :=
        congrArg (fun d : Fin p=>enc d j) dataEq
      exact columnEq.trans (cornerOriginalChart cornerAt (Nat.le_refl _) i hi j)
  refine ⟨cornerPos,cornerBound,bpPos,bpBound,?_,?_,?_,sameA,?_,?_,?_,?_,?_,?_,allVisits,work,?_,bpAllA,bpAllObs,allOriginal,allOriginalChart,firstOld,hitOld,?_,beforeExact,outEq,finalObs,?_,?_,?_,?_,?_⟩
  · rw [outEq]
    exact finalMode
  · rw [outEq]
    exact finalA.trans cornerA
  · rw [outEq]
    exact finalB
  · intro i hi
    rw [sameA]
    exact marker i hi
  · intro i hi
    change longLo (out.tapeA (c.headA+Int.ofNat i))=_ ∧ longHi (out.tapeA (c.headA+Int.ofNat i))=_
    rw [sameA]
    exact long i hi
  · intro i hi
    change shortLo (out.tapeA (c.headA+Int.ofNat i))=_ ∧ shortHi (out.tapeA (c.headA+Int.ofNat i))=_
    rw [sameA]
    exact short i hi
  · intro z lo hi
    rw [outEq]
    exact finalTags z lo hi
  · intro z
    rw [outEq]
    exact finalOuter z
  · intro z ext
    rw [outEq]
    exact finalExterior z ext
  · intro z
    have outerAt : stationarySlotPayload gr (out.tapeB z)=stationarySlotPayload gr (beforeBp.tapeB z) := by
      rw [outEq]
      exact finalOuter z
    rw [bSame,producerB] at outerAt
    exact outerAt
  · intro j hj t ht
    rw [sameA]
    exact cornerNav j hj t ht
  · intro j hj t ht
    rw [sameA]
    exact cornerHigh j hj t ht
  · intro z lo hi
    rw [sameA]
    exact cornerOrigin z lo hi
  · intro z
    rw [sameA]
    exact cornerRawA z

  · intro t ht z
    by_cases small:t≤cornerAt
    · exact cornerHeader t small z
    · let n:=t-cornerAt
      have nFit:n≤bpPaid+1:=by dsimp [n]; omega
      have date:cornerAt+n=t:=by dsimp [n]; omega
      have eq:R t=C n:=by rw [←date]; exact texActualPhysicalRunAddMaterial S c cornerAt n
      have field:∀ w,texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr ((R t).tapeB w)=
          texActualBpIngressProtectedFieldsMaterial hg h0 hc hb hp hB hd hr (beforeBp.tapeB w):=by
        intro w
        rw [eq]
        exact bpAllObs n nFit w
      exact texActualSelectedEnlargedGuidedStartupBpHeaderDigitsMaterial mirrorCodec hg ha0 hN hw ha hA hrA h0 hc hb hs hinner hp hB hd hr
        blocks K (phaseSpliceView (0:Fin 116) c) (cut+arithPaid+allocPaid) beforeBp.tapeB (R t).tapeB beforeExact field z

  · intro t ht
    by_cases small:t≤cornerAt
    · exact cornerSafe t small
    · let n:=t-cornerAt
      have nFit:n≤bpPaid+1:=by dsimp [n]; omega
      have date:cornerAt+n=t:=by dsimp [n]; omega
      have eq:R t=C n:=by rw [←date]; exact texActualPhysicalRunAddMaterial S c cornerAt n
      rw [eq]
      exact bpSafe n nFit

end TwoTapes.Physical.Preparation
