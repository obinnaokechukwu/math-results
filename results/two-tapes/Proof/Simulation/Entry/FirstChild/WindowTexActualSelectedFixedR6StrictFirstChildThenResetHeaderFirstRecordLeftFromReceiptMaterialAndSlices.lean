module
public import WindowTexActualSelectedFixedR6StrictChildCallerExteriorHeaderTreeFromReceiptMaterial
public import WindowTexActualFirstStrictReturnSlicesMaterial
public import WindowTexActualSelectedFixedR6FirstResetFromActualResumeMaterial
public import WindowTexActualFirstReturnBRecordReadsMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual one supplied strict child receipt followed by the
exact two-tick caller and measured reset. Preserve all
physical header, unit token, RecordEnd and positive/unit
RecordLeft, actual Work/virtual and clock tree. The stronger
recursive induction may require real extra frame metadata;
no I1-only global callback or alternate child is assumed. -/
theorem texActualSelectedFixedR6StrictFirstChildThenResetHeaderFirstRecordLeftFromReceiptMaterialAndSlices
    {q a rA p b h k g opening closing : Nat}{OA : Type}
    (W : TexActualR6CoreWidthsMaterial)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<rA) (b0 : 0<2*b)
    (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hB : 0<TexFixedArithRaw b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg : 0<h)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (enc : Fin p≃(Fin k → Fin g×Bool))
    (old : Table q (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (full : Table W.startupModes (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (allocatorStop : Fin W.startupModes)
    (H : Table 3 (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (rest suffix : Fin (texActualR6CoreExtraMaterial W) → Fin (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) →
      Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)) →
      Instruction (q+texActualR6CoreExtraMaterial W) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
        (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (next : Fin (texActualR6CoreRangeWidthMaterial W 6)) (movingEntry : Fin W.movingCopy)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (permanentA : Option (TexTwoTapeOriginalWord (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b))) → OA)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price parentS exponent parentRow arityChild SB : Nat) (strict : exponent<parentS)
    (Aj Bc B0 : Int) (pose : Bc=B0+Int.ofNat (2^exponent+1)) (kPos : 0<W.slotFactor)
    (ownsA ownsB writesA writesB navA : Int → Prop) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hrA
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hrA
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let D:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hrA hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let resetPut:=texActualFirstReturnRepaintPutMaterial (r:=rA) (a:=a) ha0 hN hw ha hA hrA
    let bBits:=texActualFirstReturnSelectedBShortBitsMaterial (p:=p) (b:=b) (g:=h) hb hp hB hd hr hg
    let loB:=fun w : Fin D=>rulerLowBit (bBits w)
    let hiB:=fun w : Fin D=>rulerHighBit (bBits w)
    let aBits:=texActualFirstReturnSelectedANavBitsMaterial (r:=rA) (a:=a) hN hw ha hA hrA
    let lowA:=fun w : Fin A=>rulerLowBit (aBits w)
    let highA:=fun w : Fin A=>rulerHighBit (aBits w)
    let originA:=fun w : Fin A=>texSelectedAllocatorRawOrigin ha0 (texActualFirstReturnSelectedANavWordMaterial (r:=rA) (a:=a) hN hw ha hA hrA w)
    let edgeA:=fun w : Fin A=>stationarySlotPayload (p:=2) (h:=TexSelectedAllocatorFullA rA a) (by decide) w
    let repaintStart:=texActualR6FirstResetEmbedIndexMaterial W 0
    let direct:=texActualR6FirstResetDirectMaterial W resetPut loB hiB lowA next rest
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let entry:=lift (texActualR6PreparedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let m:=2^exponent
    let K:=W.slotFactor
    let endB:=texActualFirstReturnBEndMaterial hd hh hr gr
    ∀ (child : Configuration Q A D) (logical : TexActualVirtualRecordMaterial k g)
      (ctrl : Fin 1) (ordinal coin cursor : Nat)
      (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
    ownsB (Bc-1) →
    code (child.tapeB (Bc-1))=1 →
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart (parentRow*arityChild) exponent K SB
      Aj Bc child logical ordinal cursor ownsA ownsB writesA writesB →
    (∀ i≤2,ownsB (Bc-Int.ofNat i)) →
    (∀ i<K*m,ownsA (Aj+Int.ofNat i) ∧ navA (Aj+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i)) →
    (∀ i<m,loB (child.tapeB (B0+Int.ofNat i))=decide (i=0) ∧
      hiB (child.tapeB (B0+Int.ofNat i))=decide (i+1=m)) →
    (∀ i≤4*m,endB (child.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=(if i=4*m then 1 else 0)) →
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price (parentRow*arityChild) exponent K SB Aj Bc child logical ctrl ordinal coin cursor latch ownsA ownsB →
    let start:=texActualNonrootPhysicalWrap (u:=10*D^5+1) child ctrl ordinal coin cursor latch
    ∃ (paid : Nat)(finish : Configuration Q A D)(virt : Fin 1)(ord co cur : Nat)
      (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)))
      (logicalOut : TexActualVirtualRecordMaterial k g)(tree : ClockTree),
      let R:=run S finish
      let resumed:=R 2
      let Reset:=run S resumed
      let offset:=if K%2=0 then m-1 else 0
      let resetPaid:=2+K*m+(K*m+(m-offset)+2)
      let out:=Reset resetPaid
      let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x virt ord co cur lat
      let reports:=rows++texTwoTapeOriginalQuietReports R cur ord 0 2++texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid
      0<paid ∧ finish.state=returned ∧ finish.headA=Aj ∧ finish.headB=Bc ∧
      TexActualRelativeChildEvidenceMaterial P source coins read marked epochStart price exponent
        parentRow arityChild 0 paid finish rows ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=paid ∧
      ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*arityChild) tree ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins ((paid+2)+resetPaid) start=some (wrap out,reports) ∧
      (∀ t≤(paid+2)+resetPaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      TexActualVirtualExitMaterial source m cursor (Bc+Int.ofNat exponent) read marked child out logical logicalOut reports ∧
      cur=cursor+m ∧ ord=ordinal+m ∧
      out.state=lift (texActualR6CoreModeMaterial q W 6 next) ∧ out.headA=Aj ∧ out.headB=Bc ∧
      resetPaid≤(2*K+5)*m ∧
      (∀ i<exponent,token (out.tapeB (Bc+Int.ofNat i))=true ∧
        first (out.tapeB (Bc+Int.ofNat i))=decide (i=0) ∧
        last (out.tapeB (Bc+Int.ofNat i))=decide (i+1=exponent)) ∧
      (exponent=0 → token (out.tapeB Bc)=false ∧ paid=13) ∧
      (∀ i<4*m+1,endB (out.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=(if i+1=4*m+1 then 1 else 0)) ∧
      (∀ i<K*m,let w:=out.tapeA (Aj+Int.ofNat i)
        lowA w=decide (i=0) ∧ highA w=decide (i+1=K*m) ∧
        originA w=decide (i=0) ∧ edgeA w=(if i+1=K*m then 1 else 0)) ∧
      (∀ z,z<Aj ∨ Aj+Int.ofNat (K*m)≤z → out.tapeA z=child.tapeA z) ∧
      (∀ z,z<Bc ∨ Bc+Int.ofNat (SB*m)≤z → out.tapeB z=child.tapeB z) ∧
      (0<exponent → ∀ i≤4*m,recordLeft (out.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=decide (i=0)) ∧
      (exponent=0 → ∀ i≤4*m,recordLeft (out.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=
        recordLeft (child.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))) ∧
      TexActualFirstStrictReturnSlicesMaterial S P source coins read marked permanentA Aj Bc exponent K SB paid resetPaid
        child finish ctrl virt ordinal coin cursor ord co cur latch lat logical logicalOut rows ownsA ownsB := by
  intro E A home low high D Q oldA gr raw base U V read marked token first last put stationaryB recordLeft unit launch
    resetPut bBits loB hiB aBits lowA highA originA edgeA repaintStart direct core lift returned zero entry code prod live done S P m K endB
    child logical ctrl ordinal coin cursor latch ownCode authored input approach leaseA leaseB short initialEnd chosen start
  have input0 : TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart
      (parentRow*arityChild+0) exponent K SB Aj Bc child logical ordinal cursor ownsA ownsB writesA writesB := by
    simpa only [Nat.add_zero] using input
  have chosen0 : TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price (parentRow*arityChild+0) exponent K SB Aj Bc child logical ctrl ordinal coin cursor latch ownsA ownsB :=by
    simpa only [Nat.add_zero] using chosen
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,logicalOut,tree,pos,ret,atA,atB,actual,savedB,firstRow,secondRow,
    _readback,joined,visits,exit,curAt,ordAt,evidence,treeBegin,treeStop,cert,station,positiveLeft,unitLeft,
    allFields,outsideA,outsideB,_permanent,header,unitToken,rectangle⟩:=
    texActualSelectedFixedR6StrictChildCallerExteriorHeaderTreeFromReceiptMaterial W ha0 hN hw ha hA hrA b0 hc hb hB hp hd hh hr hg
      hinner enc old full allocatorStop H B ingressEntry direct suffix repaintStart movingEntry T rootEntry blank blankWord permanentA source coins
      epochStart price parentS exponent parentRow arityChild 0 K SB strict Aj Bc 1 (by decide)
      ownsA ownsB writesA writesB child logical ctrl ordinal coin cursor latch ownCode authored input0 chosen0
  have oldEvidence:TexActualRelativeChildEvidenceMaterial P source coins read marked epochStart price exponent parentRow arityChild 0 paid finish rows:=by
    obtain ⟨c0,cCtrl,cVirt,cOrd,cCoin,cCur,outOrd,outCoin,outCur,cLat,outLat,lg,lgOut,date,work,childExit,curEq,ordEq,beg,stp,cert0⟩:=evidence
    exact ⟨c0,cCtrl,cVirt,cOrd,cCoin,cCur,outOrd,outCoin,outCur,cLat,outLat,lg,lgOut,tree,date,work,childExit,curEq,ordEq,beg,stp,cert0⟩

  let R:=run S finish
  let resumed:=R 2
  let Reset:=run S resumed
  let offset:=if K%2=0 then m-1 else 0
  let resetPaid:=2+K*m+(K*m+(m-offset)+2)
  let out:=Reset resetPaid
  let wrap (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x virt ord co cur lat
  let reports:=rows++texTwoTapeOriginalQuietReports R cur ord 0 2++texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid
  have resumedState : resumed.state=lift (texActualR6FirstResetModeMaterial q W 0) := by
    have h:=congrArg Configuration.state secondRow
    change resumed.state=lift (texActualThreeReturnResume (texActualR6CoreModeMaterial q W 5 repaintStart)
      (texActualR6CoreModeMaterial q W 10 movingEntry) (texActualR6CoreModeMaterial q W 3 repaintStart)
      (texActualR6RejectModeMaterial q W) 1) at h
    refine h.trans ?_
    unfold texActualThreeReturnResume
    rw [ite_eq_left rfl]
    rfl
  have resA : resumed.headA=Aj := by
    have h:=congrArg (fun x : Configuration Q A D=>x.headA) secondRow
    exact h
  have resB : resumed.headB=Bc := by
    have h:=congrArg (fun x : Configuration Q A D=>x.headB) secondRow
    exact h
  have resumedShort (i : Nat) (hi : i<m) : loB (resumed.tapeB (B0+Int.ofNat i))=decide (i=0) ∧
      hiB (resumed.tapeB (B0+Int.ofNat i))=decide (i+1=m) := by
    have below : B0+Int.ofNat i<Bc := by
      rw [pose]
      exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega : i<m+1)) _
    have same:=outsideB (B0+Int.ofNat i) (Or.inl below)
    change resumed.tapeB (B0+Int.ofNat i)=child.tapeB (B0+Int.ofNat i) at same
    rw [same]
    exact short i hi
  obtain ⟨_firstReset,doneReset,homeA,homeB,resetVisits,_resetFields,resetChart,resetOutside,resetBound,quiet⟩:=
    texActualSelectedFixedR6FirstResetFromActualResumeMaterial W ha0 hN hw ha hA hrA hb hB hp hd hh hr hg hinner
      enc old full allocatorStop H B ingressEntry rest suffix next movingEntry T rootEntry blank blankWord source coins
      virt ord co cur lat B0 m (Nat.two_pow_pos exponent) kPos ownsA ownsB navA resumed resumedState (resB.trans pose)
      (fun i hi=>by rw [resB]; exact approach i hi) (fun i hi=>by rw [resA]; exact leaseA i hi) leaseB resumedShort
  have postB : out.tapeB=resumed.tapeB := (resetVisits resetPaid (Nat.le_refl _)).1
  have childRun : texUnitOriginalRunWork (originalPaperPreDriver P) source coins (paid+2) start=
      some (wrap resumed,rows++texTwoTapeOriginalQuietReports R cur ord 0 2) := joined 2 (Nat.le_refl _)
  have resetRun : texUnitOriginalRunWork (originalPaperPreDriver P) source coins resetPaid (wrap resumed)=
      some (wrap out,texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid) := quiet resetPaid (Nat.le_refl _)
  have rightFence : ∀ t≤resetPaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap resumed)=some (z,rs) →
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1) := by
    intro t ht z rs run
    have same:=congrArg Prod.fst (Option.some.inj ((quiet t ht).symm.trans run))
    change wrap (Reset t)=z at same
    rw [←same]
    exact (resetVisits t ht).2
  have allRun:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins (paid+2) resetPaid
    start (wrap resumed) (wrap out) (rows++texTwoTapeOriginalQuietReports R cur ord 0 2)
    (texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid) (fun z=>ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1))
    childRun resetRun visits rightFence
  have noEvents:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) Reset cur ord 0 resetPaid
  have finalExit:=texActualVirtualExitAppendQuiet source m cursor (Bc+Int.ofNat exponent) read marked child resumed out logical logicalOut
    (rows++texTwoTapeOriginalQuietReports R cur ord 0 2) (texTwoTapeOriginalQuietReports Reset cur ord 0 resetPaid) exit postB noEvents
  have treeCert : ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*arityChild) tree := by
    simpa only [Nat.add_zero] using cert
  have callerWork:=texActualStrictCallerRecoverSameChildSlicesMaterial (originalPaperPreDriver P) source coins paid start (wrap finish) (wrap resumed)
    rows (texTwoTapeOriginalQuietReports R cur ord 0 2) actual childRun
  have rowOneExact:R 1=⟨lift (texActualR6PeekModeMaterial q W),finish.tapeA,finish.tapeB,Aj,Bc-1⟩:=firstRow
  have rowTwoExact:R 2=⟨lift (texActualThreeReturnResume (texActualR6CoreModeMaterial q W 5 repaintStart)
      (texActualR6CoreModeMaterial q W 10 movingEntry) (texActualR6CoreModeMaterial q W 3 repaintStart)
      (texActualR6RejectModeMaterial q W) 1),finish.tapeA,finish.tapeB,Aj,Bc⟩:=secondRow
  have callerEcho:resumed.tapeB=finish.tapeB:=by
    have physical:=congrArg (fun z:Configuration Q A D=>z.tapeB) rowTwoExact
    exact physical
  have callerNoEvents:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) R cur ord 0 2
  have childExit:=texActualStrictCallerRecoverChildVirtualExitMaterial source m cursor (Bc+Int.ofNat exponent)
    read marked child finish resumed logical logicalOut rows (texTwoTapeOriginalQuietReports R cur ord 0 2) exit callerEcho callerNoEvents
  have rowOne:R 1=⟨(R 1).state,finish.tapeA,finish.tapeB,Aj,Bc-1⟩:=by rw [rowOneExact]
  have rowTwo:R 2=⟨(R 2).state,finish.tapeA,finish.tapeB,Aj,Bc⟩:=by rw [rowTwoExact]
  have exactSlices:TexActualFirstStrictReturnSlicesMaterial S P source coins read marked permanentA Aj Bc exponent K SB paid resetPaid
      child finish ctrl virt ordinal coin cursor ord co cur latch lat logical logicalOut rows ownsA ownsB:=
    ⟨actual,callerWork,resetRun,childExit,exit,rowOne,rowTwo,joined,visits,rectangle,allFields⟩
  refine ⟨paid,finish,virt,ord,co,cur,lat,rows,logicalOut,tree,pos,ret,atA,atB,oldEvidence,treeBegin,treeStop,treeCert,
    allRun.1,allRun.2,finalExit,curAt,ordAt,doneReset,homeA.trans resA,homeB.trans resB,resetBound,?_,?_,?_,?_,?_,?_,?_,?_,exactSlices⟩
  · intro i hi
    rw [postB]
    have h:=header i hi
    have h0:=input.2.2.1 i hi
    change (token (resumed.tapeB (Bc+Int.ofNat i)),first (resumed.tapeB (Bc+Int.ofNat i)),last (resumed.tapeB (Bc+Int.ofNat i)))=
      (token (child.tapeB (Bc+Int.ofNat i)),first (child.tapeB (Bc+Int.ofNat i)),last (child.tapeB (Bc+Int.ofNat i))) at h
    exact ⟨(congrArg Prod.fst h).trans h0.1,(congrArg (fun z=>z.2.1) h).trans h0.2.1,
      (congrArg (fun z=>z.2.2) h).trans h0.2.2⟩
  · intro zeroScale
    rw [postB]
    exact unitToken zeroScale
  · intro i hi
    rw [postB]
    have il : i≤4*m := by omega
    have raw:=station i il
    change stationaryB (some (.inr (resumed.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))))=
      stationaryB (some (.inr (child.tapeB (Bc+Int.ofNat exponent+Int.ofNat i)))) at raw
    have held:=texActualFirstReturnBEndOfSelectedObserverMaterial (a:=A) hp b0 hc hb hB hd hh hr hg
      (resumed.tapeB (Bc+Int.ofNat exponent+Int.ofNat i)) (child.tapeB (Bc+Int.ofNat exponent+Int.ofNat i)) raw
    change endB (resumed.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=
      endB (child.tapeB (Bc+Int.ofNat exponent+Int.ofNat i)) at held
    rw [held,initialEnd i il]
    by_cases final:i=4*m
    · rw [ite_eq_left final,ite_eq_left (show i+1=4*m+1 by omega)]
    · rw [ite_eq_right final,ite_eq_right (show i+1≠4*m+1 by omega)]
  · intro i hi
    have h:=resetChart i hi
    change lowA (out.tapeA (resumed.headA+Int.ofNat i))=_ ∧ highA (out.tapeA (resumed.headA+Int.ofNat i))=_ ∧
      originA (out.tapeA (resumed.headA+Int.ofNat i))=_ ∧ edgeA (out.tapeA (resumed.headA+Int.ofNat i))=_ at h
    rw [resA] at h
    exact h
  · intro z outside
    have off (i : Nat) (hi : i<K*m) : z≠resumed.headA+Int.ofNat i := by
      rw [resA]
      intro bad
      rw [bad] at outside
      have small : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le i)
      have large : Int.ofNat i<Int.ofNat (K*m) := Int.ofNat_lt.mpr hi
      omega
    exact (resetOutside z off).trans (outsideA z outside)
  · intro z outside
    exact (congrFun postB z).trans (outsideB z outside)
  · intro positive i hi
    rw [postB]
    exact positiveLeft positive i hi
  · intro eZero i hi
    rw [postB]
    exact unitLeft eZero i hi

end TwoTapes.Physical.Preparation
