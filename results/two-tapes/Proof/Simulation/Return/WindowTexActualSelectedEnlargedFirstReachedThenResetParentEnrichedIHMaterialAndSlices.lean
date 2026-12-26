module
public import WindowTexActualSelectedEnlargedFirstReachedChildInputMaterial
public import WindowTexActualSelectedFixedR6StrictFirstChildThenResetHeaderFirstRecordLeftFromReceiptMaterialAndSlices
public import WindowTexActualCleanFirstIngressResetShortChartMaterial
public import WindowTexActualFirstAcquiredSlicesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual enlarged reached child with original I1 plus
independently authored physical RecordEnd and RecordLeft.
Apply the strictly smaller enriched induction hypothesis
once to that same attained configuration, using actual
mount equality and native local charts, then its one
chosen I4 through actual caller/reset/Work and exact
parent prefix fence. No overbroad I1-only assumption. -/
theorem texActualSelectedEnlargedFirstReachedThenResetParentEnrichedIHMaterialAndSlices
    {q a b p h g k blocks K movingCopy movingFit movingShift movingWrite allLanes opening closing : Nat}{OA : Type}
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
    (enc : Fin p≃(Fin k → Fin g×Bool)) (kPos : 0<k) (Kroom : 8≤K)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (s epochStart row price : Nat) (positive : 0<s)
    (A1 Bparent : Int) (logical : TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB navA : Int → Prop) :
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualR6EnlargedSelectedStartupWidthsMaterial blocks K k movingCopy movingFit movingShift movingWrite allLanes ingress
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexSelectedAllocatorFullA p a
    let D:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hp h0 hc hb hp hB hd hr hs hinner
      (texFixedActualOriginalPrepared116Material ha hA hp hb hp hB hd hr hs hinner) blocks K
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
    let marked:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    ∀ (old : Table q A D)
      (restDirect rest : Fin (texActualR6CoreExtraMaterial W) → Fin A → Fin D → Instruction (q+texActualR6CoreExtraMaterial W) A D)
      (next : Fin (texActualR6CoreRangeWidthMaterial W 6)) (movingEntry : Fin W.movingCopy)
      (T : TexActualEpochGlobalPhaseTablesMaterial A D opening closing)
      (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
      (blank : Fin g) (blankWord : Fin D)
      (permanentA : Option (TexTwoTapeOriginalWord A D) → OA)
      (c : Configuration Q A D) (preCut stagePaid cut : Nat) (cutPos : 0<cut),
    let width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k :=rfl
    let C:=texActualSelectedCleanFirstDirectConcreteBanksMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg kPos mirrorCodec enc
    let ingressEntry:=texActualR6FirstIngressEntryMaterial W width
    let suffix:=texActualR6FirstIngressSuffixMaterial W width C rest
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=p) (a:=a) ha0 hN hw ha hA hp
    let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=h) hb hp hB hd hr hg
    let loB:=fun w : Fin D=>rulerLowBit (bBits w)
    let hiB:=fun w : Fin D=>rulerHighBit (bBits w)
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=p) (a:=a) hN hw ha hA hp
    let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0
      (texActualFirstReturnSelectedANavWordMaterial (r:=p) (a:=a) hN hw ha hA hp w)
    let edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA p a) (by decide) w
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next restDirect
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
    let m:=2^e
    let SB:=blocks+15
    let B0:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let Bc:=Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)
    let readEnd:=fun w : Fin D=>stationaryTaggedSlotLast
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr w))))
    let reached:=R preCut
    let stageSeed : Configuration (texActualR6FirstDirectStageModeCountMaterial k) A D:=
      ⟨⟨0,by unfold texActualR6FirstDirectStageModeCountMaterial; omega⟩,reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩
    let localRun:=run (texActualR6FirstDirectFixedIngressTableMaterial C)
      (phaseSpliceOldCfg 13 (phaseSpliceOldCfg 35 (phaseSpliceOldCfg 3 stageSeed)))
    let localEnd:=localRun cut
    let child:=R (preCut+cut)
    let stageOut:=run C.stage stageSeed stagePaid
    (∀ sz ix,sz<s → ∀ (aHome bHome:Int)(x:Configuration Q A D)(data:TexActualVirtualRecordMaterial k g)
      (ctrl:Fin 1)(ord co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart ix sz K SB
        aHome bHome x data ord cur ownsA ownsB writesA writesB →
      (∀ i≤4*2^sz,readEnd (x.tapeB (bHome+Int.ofNat sz+Int.ofNat i))=(if i=4*2^sz then (1:Fin 2) else 0)) →
      (∀ i≤4*2^sz,recordLeft (x.tapeB (bHome+Int.ofNat sz+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price ix sz K SB aHome bHome x data ctrl ord co cur lat ownsA ownsB) →
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bparent c logical ordinal cursor ownsA ownsB writesA writesB →
    reached.state=lift (texActualR6CoreModeMaterial q W 14 ingressEntry) →
    (∀ t≤preCut,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=
      some (wrap (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) →
    (∀ t≤preCut,ownsA (R t).headA ∧ ownsB (R t).headB) →
    (∀ t<cut,(localRun t).state≠texActualR6FirstDirectPositiveTerminalMaterial k ∧
      (localRun t).state≠texActualR6FirstDirectZeroTerminalMaterial k) →
    (∀ t≤cut,ownsA (localRun t).headA ∧ ownsB (localRun t).headB) →
    localEnd.state=(if e=0 then texActualR6FirstDirectZeroTerminalMaterial k else texActualR6FirstDirectPositiveTerminalMaterial k) →
    localEnd.headA=A1 → localEnd.headB=Bc → code (localEnd.tapeB (Bc-1))=1 →
    (∀ i<e,let w:=localEnd.tapeB (Bc+Int.ofNat i)
      let headWord:=unitRulerOld hr (stationarySlotOld gr w)
      texActualSharedUnitTokenMaterial hr gr w=true ∧
      rulerLowBit (texHeaderFlags hd headWord)=decide (i=0) ∧
      rulerHighBit (texHeaderFlags hd headWord)=decide (i+1=e)) →
    (e=0 → texActualSharedUnitTokenMaterial hr gr (localEnd.tapeB Bc)=false ∧
      high (localEnd.tapeA A1)=true) →
    (∀ i<4*m+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg enc (localEnd.tapeB (Bc+Int.ofNat e+Int.ofNat i)) j=
      (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) →
    (∀ i≤4*m,readEnd (localEnd.tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i=4*m then (1:Fin 2) else 0)) →
    (∀ i≤4*m,recordLeft (localEnd.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) →
    (∀ i<m,let w:=stationarySlotOld gr (reached.tapeB (B0+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m)) →
    (∀ z,stationarySlotOld gr (stageOut.tapeB z)=stationarySlotOld gr (reached.tapeB z)) →
    (∀ z,z<Bc-1 → localEnd.tapeB z=stageOut.tapeB z) →
    (∀ i≤2,ownsB (Bc-Int.ofNat i)) →
    (∀ i<K*m,ownsA (A1+Int.ofNat i) ∧ navA (A1+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i)) →
    ∃ (paid : Nat)(finish : Configuration Q A D)(virt : Fin 1)(ord co cur : Nat)
      (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)))
      (logicalOut : TexActualVirtualRecordMaterial k g)(tree : ClockTree),
      let retRun:=run S finish
      let resumed:=retRun 2
      let Reset:=run S resumed
      let offset:=if K%2=0 then m-1 else 0
      let resetPaid:=2+K*m+(K*m+(m-offset)+2)
      let out:=Reset resetPaid
      let afterWrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x virt ord co cur lat
      let reports:=rows++texTwoTapeOriginalQuietReports retRun cur ord 0 2++texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid
      let prefixRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k → Fin g) R cursor ordinal 0 (preCut+cut)
      0<paid ∧ finish.state=returned ∧ finish.headA=A1 ∧ finish.headB=Bc ∧
      TexActualRelativeChildEvidenceMaterial P source coins read marked epochStart price e
        row (arity s) 0 paid finish rows ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=paid ∧
      ClockTree.TexActualExponentCertificate source epochStart price e (row*arity s) tree ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins ((preCut+cut)+((paid+2)+resetPaid)) (wrap c)=
        some (afterWrap out,prefixRows++reports) ∧
      (∀ t≤(preCut+cut)+((paid+2)+resetPaid),∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap c)=some (z,rs) →
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      TexActualVirtualExitMaterial source m cursor (Bc+Int.ofNat e) read marked child out logical logicalOut reports ∧
      cur=cursor+m ∧ ord=ordinal+m ∧
      out.state=lift (texActualR6CoreModeMaterial q W 6 next) ∧ out.headA=A1 ∧ out.headB=Bc ∧
      resetPaid≤(2*K+5)*m ∧
      (∀ i<e,token (out.tapeB (Bc+Int.ofNat i))=true ∧
        first (out.tapeB (Bc+Int.ofNat i))=decide (i=0) ∧
        last (out.tapeB (Bc+Int.ofNat i))=decide (i+1=e)) ∧
      (e=0 → token (out.tapeB Bc)=false ∧ paid=13) ∧
      (∀ i<4*m+1,readEnd (out.tapeB (Bc+Int.ofNat e+Int.ofNat i))=(if i+1=4*m+1 then 1 else 0)) ∧
      (∀ i<K*m,let w:=out.tapeA (A1+Int.ofNat i)
        lowA w=decide (i=0) ∧ highA w=decide (i+1=K*m) ∧
        originA w=decide (i=0) ∧ edgeA w=(if i+1=K*m then 1 else 0)) ∧
      (∀ z,z<A1 ∨ A1+Int.ofNat (K*m)≤z → out.tapeA z=child.tapeA z) ∧
      (∀ z,z<Bc ∨ Bc+Int.ofNat (SB*m)≤z → out.tapeB z=child.tapeB z) ∧
      (∀ i≤4*m,recordLeft (out.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
      TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K SB (preCut+cut) paid resetPaid
        c child finish (0:Fin 1) virt ordinal coin cursor ord co cur latch lat logical logicalOut rows ownsA ownsB := by
  intro ingress W E A D Q rawFull full allocatorStop home low high oldA gr highB H longLo longHi shortLo shortHi B raw base U V read marked token first last put stationaryB recordLeft
    old restDirect rest next movingEntry T rootEntry blank blankWord permanentA c preCut stagePaid cut cutPos width C ingressEntry suffix unit launch
    resetPut bBits loB hiB aBits lowA highA originA edgeA repaintStart direct core lift zero returned entry code prod live done S P R wrap L e m SB B0 Bc readEnd reached stageSeed localRun localEnd child stageOut
    smaller parentInput hit priorWork priorVisits localFirst localVisits localMode localHeadA localHeadB localCode localHeader localZero localColumns localRecordEnd localRecordLeft inletShort stageRaw branchExterior approach leaseA leaseB
  obtain ⟨strict,caller,authored,_sameA,sameB,input,recordEnd,prefixWork,prefixFence⟩:=
    texActualSelectedEnlargedFirstReachedChildInputMaterial (blocks:=blocks) hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner
      mirrorCodec enc kPos Kroom source coins s epochStart row positive A1 Bparent logical ordinal coin cursor latch
      ownsA ownsB writesA writesB old direct rest repaintStart movingEntry T rootEntry blank blankWord c preCut cut cutPos
      parentInput hit priorWork priorVisits localFirst localVisits localMode localHeadA localHeadB localCode localHeader localZero localColumns localRecordEnd
  let n:=(blocks+1)*m
  have nPos : 0<n :=Nat.mul_pos (Nat.succ_pos blocks) (Nat.two_pow_pos e)
  have widthEq : (blocks+2)*m=n+m := by
    change ((blocks+1)+1)*m=(blocks+1)*m+m
    rw [Nat.add_mul,Nat.one_mul]
  have natEq : 4*L+1+(blocks+2)*m=(4*L+1+((blocks+1)*m-1))+(m+1) := by
    rw [widthEq]
    change 4*L+1+(n+m)=(4*L+1+(n-1))+(m+1)
    omega
  have pose : Bc=B0+Int.ofNat (m+1) := by
    change Bparent+Int.ofNat s+Int.ofNat (4*L+1+(blocks+2)*m)=
      Bparent+Int.ofNat s+Int.ofNat (4*L+1+((blocks+1)*m-1))+Int.ofNat (m+1)
    rw [natEq]
    have sumCast : Int.ofNat ((4*L+1+((blocks+1)*m-1))+(m+1))=
        Int.ofNat (4*L+1+((blocks+1)*m-1))+Int.ofNat (m+1) :=(Int.ofNat_add_ofNat _ _).symm
    rw [sumCast,←Int.add_assoc]
  have resetShort : ∀ i<m,loB (child.tapeB (B0+Int.ofNat i))=decide (i=0) ∧
      hiB (child.tapeB (B0+Int.ofNat i))=decide (i+1=m) :=
    texActualCleanFirstIngressResetShortChartMaterial hb hp hB hd hr hg B0 Bc m pose reached.tapeB stageOut.tapeB localEnd.tapeB child.tapeB
      inletShort stageRaw branchExterior sameB
  have KPos : 0<K :=(by decide : 0<8).trans_le Kroom
  have childLeft (i : Nat) (hi : i≤4*m) : recordLeft (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0) :=by
    rw [sameB]
    exact localRecordLeft i hi
  have chosen:=smaller e (row*arity s) strict A1 Bc child logical (0:Fin 1) ordinal coin cursor latch input recordEnd childLeft
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,logicalOut,tree,pos,ret,atA,atB,evidence,treeBegin,treeStop,cert,
    childWork,childFence,exit,curAt,ordAt,doneReset,homeA,homeB,resetBound,header,unitToken,endChart,navChart,exteriorA,exteriorB,positiveLeft,unitLeft,slices⟩:=
    texActualSelectedFixedR6StrictFirstChildThenResetHeaderFirstRecordLeftFromReceiptMaterialAndSlices W ha0 hN hw ha hA hp h0 hc hb hB hp hd hh hr hg hinner
      enc old full allocatorStop H B ingressEntry restDirect suffix next movingEntry T rootEntry blank blankWord permanentA source coins
      epochStart price s e row (arity s) SB strict A1 Bc B0 pose KPos ownsA ownsB writesA writesB navA
      child logical (0:Fin 1) ordinal coin cursor latch caller.1 authored input approach leaseA leaseB resetShort recordEnd chosen
  let retRun:=run S finish
  let resumed:=retRun 2
  let Reset:=run S resumed
  let offset:=if K%2=0 then m-1 else 0
  let resetPaid:=2+K*m+(K*m+(m-offset)+2)
  let out:=Reset resetPaid
  let afterWrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x virt ord co cur lat
  let reports:=rows++texTwoTapeOriginalQuietReports retRun cur ord 0 2++texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid
  let prefixRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k → Fin g) R cursor ordinal 0 (preCut+cut)
  have left : texUnitOriginalRunWork (originalPaperPreDriver P) source coins (preCut+cut) (wrap c)=some (wrap child,prefixRows) :=
    prefixWork (preCut+cut) le_rfl
  have right : texUnitOriginalRunWork (originalPaperPreDriver P) source coins ((paid+2)+resetPaid) (wrap child)=some (afterWrap out,reports) :=
    childWork
  have joined:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins (preCut+cut) ((paid+2)+resetPaid)
    (wrap c) (wrap child) (afterWrap out) prefixRows reports (fun z=>ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))
    left right prefixFence childFence
  have acquired:TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc e K SB (preCut+cut) paid resetPaid
      c child finish (0:Fin 1) virt ordinal coin cursor ord co cur latch lat logical logicalOut rows ownsA ownsB:=
    ⟨rfl,prefixWork,prefixFence,slices⟩
  refine ⟨paid,finish,virt,ord,co,cur,lat,rows,logicalOut,tree,pos,ret,atA,atB,evidence,treeBegin,treeStop,cert,joined.1,joined.2,
    exit,curAt,ordAt,doneReset,homeA,homeB,resetBound,header,unitToken,endChart,navChart,exteriorA,exteriorB,?_,acquired⟩
  intro i hi
  by_cases zeroE : e=0
  · have childHeld:=unitLeft zeroE i hi
    rw [sameB] at childHeld
    exact childHeld.trans (localRecordLeft i hi)
  · exact positiveLeft (Nat.pos_of_ne_zero zeroE) i hi

end TwoTapes.Physical.Preparation
