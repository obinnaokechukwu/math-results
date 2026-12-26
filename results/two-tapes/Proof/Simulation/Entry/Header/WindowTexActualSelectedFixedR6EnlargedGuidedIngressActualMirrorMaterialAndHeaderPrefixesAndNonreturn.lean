module
public import WindowTexActualSelectedFixedR6EnlargedGuidedPositiveStartupIngressFullNavMaterialAndHeaderPrefixesAndNonreturn
public import WindowTexActualSelectedFullStartupOuterDepositModesMaterial
public import WindowTexActualR6EnlargedCleanGuidedMirrorCorridorMaterial
public import WindowTexActualSelectedPositiveIngressClockCapMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual distinct enlarged selected first ingress mirror
corridor on the same physical full-nav witness. The independent
measured original raw first allocator clock (physical blocks)
is aligned by true first-hit uniqueness; actual new guide-
authoring mirror corridor theorem then supplies the unique
temporary mirror at Bc-2 on the entire parent corridor.
The actual Bp protected outer payload carries it to reached
ingress, while logical k/E/G remain unchanged. W-local guide
chart and revised full frame invoice are separate obligations. -/
theorem texActualSelectedFixedR6EnlargedGuidedIngressActualMirrorMaterialAndHeaderPrefixesAndNonreturn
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
    cornerAt+(bpPaid+1)≤(4*blocks+2*K+115)*L ∧
    (∀ z,Bp≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (beforeBp.tapeB z)=decide (z=Bc-2)) ∧
    (∀ z,Bp≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (out.tapeB z)=decide (z=Bc-2)) ∧
    (∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (beforeBp.tapeB z)=decide (z=Bc-2)) ∧
    (∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (out.tapeB z)=decide (z=Bc-2)) ∧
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
  have measured:=texActualSelectedFixedR6EnlargedGuidedPositiveStartupIngressFullNavMaterialAndHeaderPrefixesAndNonreturn
    hg ha0 hN hw ha hA hrA h0 hc hb hp hB hd hh hr hs hinner
    mirrorCodec enc kPos KPos source coins s epochStart row SB positive A1 Bparent logical ordinal coin cursor latch
    ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA writeGuide
    old ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord c input frameA frameB
    countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant
  obtain ⟨firstPaid,late,bound,rest⟩:=measured
  refine ⟨firstPaid,late,bound,?_⟩
  intro localPaid cut arithPaid
  obtain ⟨allocPaid,ap,ab,fields⟩:=rest
  refine ⟨allocPaid,ap,ab,?_⟩
  intro firstCut homeLen cornerPaid cornerAt stampedSeed producer beforeBp bpPaid out next guideRead permanentA stationaryB stationEnd stationData
  have fieldsCopy:=fields
  obtain ⟨_cornerPos,_cornerBound,_bpPos,_bpBound,_outMode,_outA,_outB,_sameA,_marker,_long,_short,_guide,_outer,_exterior,
    _visits,_work,stampedPayload,_bpAllA,_bpAllObs,_allOriginal,_allOriginalChart,firstOld,hitOld,_nav,beforeExact,_outEq,_finalObs,_high,_origin,_rawA,_headerPrefixes⟩:=fieldsCopy
  let shortSeed:=phaseSpliceView (0:Fin 116) c
  let cRaw:=texActualSelectedOuterStartupProject hg shortSeed
  have hdr : unaryCountHeader base cRaw.tapeB cRaw.headB s := by
    intro i hi
    have h:=input.2.1.header i hi
    rw [←input.2.1.poseB] at h
    exact h
  have chronology:=texActualSelectedFullStartupOuterDepositModesMaterial hg ha0 hN hw ha hA hrA h0 hc hb hp hB hd hr hs hinner
    c blocks K s positive KPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    hdr frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  obtain ⟨total,depositAt,timeFit,earlier,hit,_startB,atCut,pre,dep,post⟩:=chronology
  let endTime:=cut+arithPaid+allocPaid
  have oldHit : (run oldFull stampedSeed total).state=allocatorStop := hit
  have oldEarlier : ∀ t<total,(run oldFull stampedSeed t).state≠allocatorStop := earlier
  have measuredEarlier : ∀ t<endTime,(run oldFull stampedSeed t).state≠allocatorStop :=firstOld
  have measuredHit : (run oldFull stampedSeed endTime).state=allocatorStop :=hitOld
  have totalEq : total=endTime := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun later=>oldEarlier endTime later measuredHit)
    · exact Nat.le_of_not_gt (fun later=>measuredEarlier total later oldHit)
  have mPos : 0<m := Nat.two_pow_pos _
  have align : B0+Int.ofNat (m-1)=Bc-2 :=
    (texActualSelectedArithmeticBLeaseFromPlacement s blocks positive Bp ownsB scratchB arithB corridor deposit author).2.2.symm
  -- The actual seek begins at the parent header, not at record data.
  -- The zero-time stamped seed keeps the real entering B head.
  have startParent : (run oldFull stampedSeed 0).headB≤Bparent := by
    change c.headB≤Bparent
    exact le_of_eq input.2.1.poseB
  have parentLe : Bparent≤Bp := by
    change Bparent≤c.headB+Int.ofNat s
    rw [input.2.1.poseB]
    have sNonneg : (0:Int)≤Int.ofNat s := Int.ofNat_le.mpr (Nat.zero_le s)
    simpa only [Int.add_zero] using (Int.add_le_add_left sNonneg Bparent)
  have nativeMirror:=texActualR6EnlargedCleanGuidedMirrorCorridorMaterial mirrorCodec hg blocks rawFull
    (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))) stampedSeed
    depositAt m total Bparent B0 Bc mPos timeFit align startParent atCut pre (fun i hi=>(dep i hi).1) (fun i hi=>(dep i hi).2) post
  rw [totalEq] at nativeMirror
  have parentBefore : ∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (beforeBp.tapeB z)=decide (z=Bc-2) := by
    intro z lo hi
    rw [beforeExact]
    exact nativeMirror z lo hi
  have parentOut : ∀ z,Bparent≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (out.tapeB z)=decide (z=Bc-2) := by
    intro z lo hi
    have eq : texEpochMirrorHighMarker mirrorCodec hg (out.tapeB z)=
        texEpochMirrorHighMarker mirrorCodec hg ((run full stampedSeed endTime).tapeB z) := by
      unfold texEpochMirrorHighMarker texEpochRecordLeftRead texEpochLaneGuideRead texEpochRecordGuideRead
      rw [stampedPayload z]
    exact eq.trans (nativeMirror z lo hi)
  have markerBefore : ∀ z,Bp≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (beforeBp.tapeB z)=decide (z=Bc-2) :=
    fun z lo hi=>parentBefore z (parentLe.trans lo) hi
  have markerOut : ∀ z,Bp≤z → z≤Bc-2 → texEpochMirrorHighMarker mirrorCodec hg (out.tapeB z)=decide (z=Bc-2) :=
    fun z lo hi=>parentOut z (parentLe.trans lo) hi
  have startupCap : cornerAt+(bpPaid+1)≤(4*blocks+2*K+115)*L :=
    texActualSelectedPositiveIngressClockCapMaterial blocks K s firstPaid allocPaid positive bound ab
  exact ⟨startupCap,markerBefore,markerOut,parentBefore,parentOut,fields⟩


end TwoTapes.Physical.Preparation
