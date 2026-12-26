module
public import WindowTexActualFirstReturnSelectedBShortReadsMaterial
public import WindowTexActualSelectedEnlargedGuidedIngressStartAndLocalOutcomeCallerBpSameProgramMaterialAndLocalRawB
public import WindowTexActualSelectedFirstIngressJoinedOriginalFieldsMaterial
public import WindowTexActualR6EpochSentinelFirstIngressAtReachedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

private theorem firstPreHeaderBelow (Bp:Int) (s i arena:Nat) (hi:i<s) (ha:0<arena) :
    Bp+Int.ofNat i<Bp+Int.ofNat s+Int.ofNat arena-1:=by
  have h:Int.ofNat i<Int.ofNat s:=Int.ofNat_lt.mpr hi
  have hA:(0:Int)<Int.ofNat arena:=Int.ofNat_lt.mpr ha
  omega

/-- Original physical first-pre fields on the already acquired raw
first-stop date. The existing child/packet retains that exact raw
firstness and hit; uniqueness fixes the actual preceding startup
clock. Local stage and ingress clocks are deterministic formulas.
No second child receipt is elected and no new Work is constructed. -/
theorem texActualSelectedFirstIngressCallerAndShortAtKnownRawStopMaterial
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}
    (hg : 0<h) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (mirrorCodec : (Fin (k+1) → Bool)≃Fin h)
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (KPos : 0<K) (KRoom : 8≤K)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row SB : Nat) (positive : 0<s) (SBShape : SB=blocks+15)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA writeGuide : Int → Prop) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let full:=texActualR6EnlargedCleanGuidedFullStartupMaterial mirrorCodec hg blocks rawFull
      (fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))))
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let highB:=fun w : Fin D=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let H:=texRefinedActualPostAllocatorRightCornerTable (a:=A) highB
    let longLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let longHi:=fun w : Fin A=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortLo:=fun w : Fin A=>rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w)))
    let shortHi:=high
    let B:=texRefinedActualReverseTwoSidedBpBank hg h0 hc hb hp hB hd hr blocks longLo longHi shortLo shortHi
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    ∀ (old : Table q A D)
      (direct rest : Fin (texActualR6CoreExtraMaterial W) → Fin A → Fin D → Instruction (q+texActualR6CoreExtraMaterial W) A D)
      (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
      (T : TexActualEpochGlobalPhaseTablesMaterial A D opening closing)
      (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
      (blank : Fin g) (blankWord : Fin D)
      (c : Configuration Q A D),
    let width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k :=rfl
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let ingressEntry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let _unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let _launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let _returned:=lift (texActualR6ReturnedModeMaterial q W)
    let entry:=lift (texActualR6PreparedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let R:=run S c
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(blocks+2)*m)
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
    ∀ observed:Nat,
    let rawSeed:=texActualSelectedFullStartupOuterSeed blocks K (phaseSpliceView (0:Fin 116) c)
    (∀t<observed,(run oldFull rawSeed t).state≠allocatorStop) →
    (run oldFull rawSeed observed).state=allocatorStop →
    let preCut:=(observed+1)+(K*L+((if K%2=0 then 1 else m)+1))+
      ((1+((blocks+2)*(m+m)+4*(L+L))+(s+1))+1)
    let BcLocal:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let center:=fun _ : Fin k=>2*L
    let stageLen:=((BcLocal-2)-Bparent).toNat+1
    let stageCut:=(1+(4*m+2))+((4*m+1)+((BcLocal-2-Bparent).toNat+1+s))
    let n:=4*m+1
    let bill:=fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let stagePaid:=stageLen+(stageCut+(List.ofFn bill).sum)
    let aTime:=((BcLocal-1)-(Bparent+Int.ofNat s)).toNat+1+1
    let pTime:=(s+1)+(e+(e+e))+s
    let branchPaid:=if e=0 then aTime+11+2 else pTime+aTime+(e+(e+e)+2+e)+(n+(n+n+(e+e)))
    let ingressPaid:=stagePaid+1+branchPaid
    let child:=R (preCut+ingressPaid)
    let parentShort:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    texActualLaneGuideCallerCode gr (child.tapeB (BcLocal-1))=1 ∧
    child.headB=BcLocal ∧
    (∀ i<m,let bits:=texActualFirstReturnSelectedBShortBitsMaterial hb hp hB hd hr hg (child.tapeB (parentShort+Int.ofNat i))
      rulerLowBit bits=decide (i=0) ∧ rulerHighBit bits=decide (i+1=m)) :=by
  intro ingress W E A D Q rawFull oldFull full allocatorStop home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U V read token first last put
    old direct rest repaintStart movingEntry T rootEntry blank blankWord c width C ingressEntry suffix
    _unit _launch core lift zero _returned entry code prod live done S R L e u m Bp B0 Bc
    input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant
    observed rawSeed knownFirst knownHit preCut BcLocal center stageLen stageCut n bill stagePaid aTime pTime branchPaid ingressPaid child parentShort
  have measured:=texActualSelectedEnlargedGuidedIngressStartAndLocalOutcomeCallerBpSameProgramMaterialAndLocalRawB (blocks:=blocks)
    hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner mirrorCodec enc kPos KPos KRoom
    source coins s epochStart row SB positive SBShape A1 Bparent logical ordinal coin cursor latch
    ownsA ownsB writesA writesB scratchA scratchB countLease stripeLease shelfLease arithB navA writeGuide
    old direct rest repaintStart movingEntry T rootEntry blank blankWord c
    input frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant room guideGrant
  obtain ⟨firstPaid,_,_,tail⟩:=measured
  obtain ⟨allocPaid,_,_,fields⟩:=tail
  let startupLocalPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
  let startupCut:=firstPaid+startupLocalPaid+(4*(L+L)+1+(blocks+1)*(m+m)+m+m)
  let arithPaid:=if e=0 then 2+s else u+u
  let rawDate:=startupCut+arithPaid+allocPaid
  let homeLen:=K*L
  let cornerPaid:=(if K%2=0 then 1 else m)+1
  let cornerAt:=rawDate+1+(homeLen+cornerPaid)
  let bpPaid:=1+((blocks+2)*(m+m)+4*(L+L))+(s+1)
  let actualPre:=cornerAt+(bpPaid+1)
  let reached:=R actualPre
  let stageCfg:Configuration 2 A D:=⟨0,reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩
  let stageSeed:=phaseSpliceOldCfg (15+(11*k+1)) stageCfg
  let localSeed:=phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 stageSeed))
  let localRun:=run (texActualR6FirstDirectFixedIngressTableMaterial C) localSeed
  obtain ⟨startupFields,localFields,short,_,_,rawBelow⟩:=fields
  obtain ⟨_,_,_,_,_,_,_,_,_,hit,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_startupObs,_,firstOld,hitOld,_,_,_,_,_,_,_,_headerPrefixes⟩:=startupFields
  have actualFirst:∀t<rawDate,(run oldFull rawSeed t).state≠allocatorStop:=firstOld
  have actualHit:(run oldFull rawSeed rawDate).state=allocatorStop:=hitOld
  have sameDate:rawDate=observed:=by
    by_contra h
    rcases lt_or_gt_of_ne h with small | large
    · exact knownFirst rawDate small actualHit
    · exact actualFirst observed large knownHit
  have samePre:actualPre=preCut:=by
    change rawDate+1+(K*L+((if K%2=0 then 1 else m)+1))+(bpPaid+1)=preCut
    rw [sameDate]
  obtain ⟨_,_,_,_,_,_,_,_,outcome,_,_,_,_⟩:=localFields
  have positiveCut:0<ingressPaid:=by
    change 0<stagePaid+1+branchPaid
    exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ stagePaid) (Nat.le_add_right _ _)
  have mounted:=texActualR6EpochSentinelFirstIngressAtReachedMaterial W gr hd hr old full allocatorStop oldA H B
    width C direct rest repaintStart movingEntry token T rootEntry home low c actualPre ingressPaid positiveCut hit outcome.1
  have sameB : (R (actualPre+ingressPaid)).tapeB=(localRun ingressPaid).tapeB := by
    have eq:=mounted.1 ingressPaid le_rfl
    exact congrArg Configuration.tapeB eq
  have sameHead : (R (actualPre+ingressPaid)).headB=(localRun ingressPaid).headB := by
    have eq:=mounted.1 ingressPaid le_rfl
    exact congrArg Configuration.headB eq
  have localCode : unitRulerBits (stationarySlotOld gr ((localRun ingressPaid).tapeB (BcLocal-1)))=texFirstDirectReturnCode :=
    outcome.2.2.2.2.2.1
  have localHead : (localRun ingressPaid).headB=BcLocal := outcome.2.2.2.1
  have realCode : texActualLaneGuideCallerCode gr ((R (actualPre+ingressPaid)).tapeB (BcLocal-1))=1 := by
    rw [sameB]
    exact localCode
  have shortOut (i:Nat)(hi:i<m) :
      let bits:=texActualFirstReturnSelectedBShortBitsMaterial hb hp hB hd hr hg ((R (actualPre+ingressPaid)).tapeB (parentShort+Int.ofNat i))
      rulerLowBit bits=decide (i=0)∧rulerHighBit bits=decide (i+1=m) := by
    let z:=parentShort+Int.ofNat i
    have right : BcLocal-1=parentShort+Int.ofNat m := by
      let n0:=(blocks+1)*m
      have mp:0<m:=Nat.two_pow_pos e
      have nPos:0<n0:=Nat.mul_pos (Nat.succ_pos _) mp
      have width' : (blocks+2)*m=n0+m := by
        change ((blocks+1)+1)*m=(blocks+1)*m+m
        rw [Nat.add_mul,Nat.one_mul]
      have natEq : 4*L+1+(blocks+2)*m=(4*L+1+((blocks+1)*m-1))+(m+1) := by
        rw [width']
        change 4*L+1+(n0+m)=(4*L+1+(n0-1))+(m+1)
        omega
      have pose:BcLocal=parentShort+Int.ofNat (m+1):=by
        change Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)=
          Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))+Int.ofNat (m+1)
        rw [natEq]
        have sumCast : Int.ofNat ((4*L+1+((blocks+1)*m-1))+(m+1))=
            Int.ofNat (4*L+1+((blocks+1)*m-1))+Int.ofNat (m+1) :=(Int.ofNat_add_ofNat _ _).symm
        rw [sumCast,←Int.add_assoc]
      have sumCast:Int.ofNat (m+1)=Int.ofNat m+1:=(Int.ofNat_add_ofNat m 1).symm
      rw [pose,sumCast,←Int.add_assoc]
      exact Int.add_sub_cancel _ _
    have below : z<BcLocal-1 := by
      rw [right]
      exact Int.add_lt_add_left (Int.ofNat_lt.mpr hi) parentShort
    have held : stationarySlotOld gr ((localRun ingressPaid).tapeB z)=stationarySlotOld gr (reached.tapeB z) :=
      rawBelow ingressPaid le_rfl z below
    change rulerLowBit (texActualFirstReturnSelectedBShortBitsMaterial hb hp hB hd hr hg ((R (actualPre+ingressPaid)).tapeB z))=decide (i=0)∧
      rulerHighBit (texActualFirstReturnSelectedBShortBitsMaterial hb hp hB hd hr hg ((R (actualPre+ingressPaid)).tapeB z))=decide (i+1=m)
    rw [sameB]
    unfold texActualFirstReturnSelectedBShortBitsMaterial texActualFirstReturnSelectedBShortWordMaterial
    rw [held]
    exact short i hi
  rw [show child=R (preCut+ingressPaid) from rfl,←samePre]
  exact ⟨realCode,sameHead.trans localHead,shortOut⟩

end TwoTapes.Physical.Preparation
