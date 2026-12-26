module
public import WindowTexActualMovingAttainedPreChildPacketMaterial
public import WindowTexActualMovingStrictCallerSlicesFromMeasuredReceiptMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Literal same already attained strict-child and its two caller
ticks, packaged at generic finite carrier sizes. This is the
small named cut shared by all selected-physical callers. -/
theorem texActualMovingEarnedCallerFromMeasuredSlicesWithCallerRowsMaterial {q A B k g pa pb:Nat}{OA OB C Vobs:Type}
    (S:Table q A B)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q (10*B^5+1) 1 k g) (TexTwoTapeOriginalWord A B) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (zero entry returned peek resume:Fin q) (high:Fin A→Bool) (token first last:Fin B→Bool) (code:Fin B→Fin 4)
    (U:UnaryCountCodec A B pa pb) (V:TexStationaryRecordView pb k g)
    (read:Fin B→Fin k→Fin g) (marked:Fin B→Fin k→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord A B)→OA) (stationaryB:Option (TexTwoTapeOriginalWord A B)→OB)
    (recordLeft:Fin B→Bool) (observer:Fin A→C) (returnObserver:Fin A→Vobs)
    (epochStart price parentRow s slots j e K SB:Nat)
    (Aj W0 Bc:Int) (x:Configuration q A B) (logical:TexActualVirtualRecordMaterial k g)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int→Prop)
    (pre:TexActualMovingAttainedPreChildPacketMaterial S P source coins zero entry returned high token first last U V
      read marked permanentA stationaryB recordLeft observer epochStart price parentRow s j e K SB Aj W0 Bc x logical ordinal coin cursor latch ownsA ownsB writesA writesB) :
    let child:=pre.child
    let ctrl:Fin 1:=0
    (let start:=texActualNonrootPhysicalWrap (u:=10*B^5+1) child ctrl ordinal coin cursor latch
    ∃ (paid : Nat)(finish : Configuration q A B)(virt : Fin 1)(ord co cur : Nat)
      (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (out : TexActualVirtualRecordMaterial k g)(tree : ClockTree),
      let R:=run S finish
      let W (x : Configuration q A B):=texActualNonrootPhysicalWrap (u:=10*B^5+1) x virt ord co cur lat
      0<paid ∧ finish.state=returned ∧ finish.headA=Aj ∧ finish.headB=Bc ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (W finish,rows) ∧
      finish.tapeB (Bc-1)=child.tapeB (Bc-1) ∧
      R 1=⟨peek,finish.tapeA,finish.tapeB,Aj,Bc-1⟩ ∧
      R 2=⟨resume,finish.tapeA,finish.tapeB,Aj,Bc⟩ ∧
      code ((R 1).tapeB (R 1).headB)=(2:Fin 4) ∧
      (∀ t≤2,texUnitOriginalRunWork (originalPaperPreDriver P) source coins (paid+t) start=
        some (W (R t),rows++texTwoTapeOriginalQuietReports R cur ord 0 t)) ∧
      (∀ t≤paid+2,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      TexActualVirtualExitMaterial source (2^e) cursor (Bc+Int.ofNat e) read marked
        child (R 2) logical out (rows++texTwoTapeOriginalQuietReports R cur ord 0 2) ∧
      cur=cursor+2^e ∧ ord=ordinal+2^e ∧
      TexActualRelativeChildTreeEvidenceMaterial P source coins read marked epochStart price e
        parentRow slots j paid tree finish rows ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=paid ∧
      ClockTree.TexActualExponentCertificate source epochStart price e (parentRow*slots+j) tree ∧
      (∀ i≤4*2^e,stationaryB ((W (R 2)).work.tape (1,Bc+Int.ofNat e+Int.ofNat i))=
        stationaryB (start.work.tape (1,Bc+Int.ofNat e+Int.ofNat i))) ∧
      (0<e→∀ i≤4*2^e,recordLeft ((R 2).tapeB (Bc+Int.ofNat e+Int.ofNat i))=decide (i=0)) ∧
      (e=0→∀ i≤4*2^e,recordLeft ((R 2).tapeB (Bc+Int.ofNat e+Int.ofNat i))=
        recordLeft (child.tapeB (Bc+Int.ofNat e+Int.ofNat i))) ∧
      (∀ t≤paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
        (∀ j,j<Aj ∨ Aj+Int.ofNat (K*2^e)≤j → z.work.tape (0,j)=start.work.tape (0,j)) ∧
        (∀ j,j<Bc ∨ Bc+Int.ofNat (SB*2^e)≤j → z.work.tape (1,j)=start.work.tape (1,j)) ∧
        (∀ j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j)))) ∧
      (∀ j,j<Aj ∨ Aj+Int.ofNat (K*2^e)≤j → (R 2).tapeA j=child.tapeA j) ∧
      (∀ j,j<Bc ∨ Bc+Int.ofNat (SB*2^e)≤j → (R 2).tapeB j=child.tapeB j) ∧
      (∀ j,permanentA ((W (R 2)).work.tape (0,j))=permanentA (start.work.tape (0,j))) ∧
      (∀ i<e,
        let y:=(R 2).tapeB (Bc+Int.ofNat i)
        let x:=child.tapeB (Bc+Int.ofNat i)
        (token y,first y,last y)=(token x,first x,last x)) ∧
      (e=0 → token ((R 2).tapeB Bc)=false ∧ paid=13) ∧
      (∀ t≤paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
        Aj≤z.work.header.heads 0 ∧ z.work.header.heads 0<Aj+Int.ofNat (K*2^e) ∧
        Bc≤z.work.header.heads 1 ∧ z.work.header.heads 1<Bc+Int.ofNat (SB*2^e))) →
    ∃ packet:TexActualMovingEarnedCallerPacketMaterial S P source coins epochStart price parentRow slots j e K SB Aj W0 Bc
      read marked permanentA observer returnObserver ownsA ownsB x (0:Fin 1) ordinal coin cursor latch logical,
      (packet.child=child ∧ packet.prePaid=pre.prePaid ∧ packet.resumed.state=resume ∧
      (∀ z,z<Aj∨Aj+Int.ofNat (K*2^e)≤z→packet.resumed.tapeA z=child.tapeA z) ∧
      (∀ z,z<Bc∨Bc+Int.ofNat (SB*2^e)≤z→packet.resumed.tapeB z=child.tapeB z) ∧
      (∀ i<e,let y:=packet.resumed.tapeB (Bc+Int.ofNat i);let x:=child.tapeB (Bc+Int.ofNat i)
        (token y,first y,last y)=(token x,first x,last x)) ∧
      (e=0→token (packet.resumed.tapeB Bc)=false)) ∧
    run S packet.finish 1=⟨peek,packet.finish.tapeA,packet.finish.tapeB,Aj,Bc-1⟩ :=by
  intro child ctrl measured
  obtain ⟨childPaid,finish,virt,ord,co,cur,lat,rows,logicalOut,tree,paidPos,_retState,_retA,_retB,strictWork,_callerCell,one,two,_codeRead,
    callerCombined,callerVisits,virtualExit,curEq,ordEq,treeEv,treeBegin,treeStop,cert,_station,_childLeftPos,_childLeftZero,prefixExterior,
    aExterior,bExterior,_permanent,headerHeld,zeroToken,rect⟩:=measured
  let resumed:=run S finish 2
  have resumeMode:resumed.state=resume:=congrArg Configuration.state two
  have resumeA:resumed.headA=Aj:=congrArg Configuration.headA two
  have resumeB:resumed.headB=Bc:=congrArg Configuration.headB two
  have echoA:resumed.tapeA=finish.tapeA:=by
    change (run S finish 2).tapeA=finish.tapeA
    rw [two]
  have echoB:resumed.tapeB=finish.tapeB:=by
    change (run S finish 2).tapeB=finish.tapeB
    rw [two]
  have callerSlices:=texActualMovingStrictCallerSlicesFromMeasuredReceiptMaterial S P source coins (2^e) cursor ordinal coin childPaid cur ord co
    (Bc+Int.ofNat e) read marked child finish (0:Fin 1) virt latch lat logical logicalOut rows strictWork (callerCombined 2 le_rfl) echoB virtualExit
  obtain ⟨semanticRows,actual,_events,_inlet,_outlet⟩:=callerSlices.2
  let packet:TexActualMovingEarnedCallerPacketMaterial S P source coins epochStart price parentRow slots j e K SB
      Aj W0 Bc read marked permanentA observer returnObserver ownsA ownsB x (0:Fin 1) ordinal coin cursor latch logical:={
    prePaid:=pre.prePaid,childPaid:=childPaid
    child:=child,finish:=finish,resumed:=resumed
    logicalOut:=logicalOut,tree:=tree,virt:=virt,ord:=ord,co:=co,cur:=cur,lat:=lat,rows:=rows,semanticRows:=semanticRows
    positive:=paidPos,childEq:=pre.childEq,childA:=pre.input.2.1.poseA,childB:=pre.input.2.1.poseB,resumedEq:=rfl
    preWork:=pre.work,strictWork:=strictWork,callerWork:=callerSlices.1,callerCombined:=callerCombined
    childExit:=callerSlices.2,strictExit:=virtualExit,actual:=actual,curEq:=curEq,ordEq:=ordEq
    treeEvidence:=treeEv,treeBegin:=treeBegin,treeStop:=treeStop,treeCert:=cert
    preVisits:=pre.visits,preLower:=pre.lower,preProtected:=pre.protectedRows,preExterior:=pre.exterior,strictVisits:=callerVisits
    strictRect:=rect,strictExterior:=prefixExterior,callerEchoA:=echoA,callerEchoB:=echoB,callerHomes:=⟨resumeA,resumeB⟩
  }
  exact ⟨packet,⟨rfl,rfl,resumeMode,aExterior,bExterior,headerHeld,fun h=>(zeroToken h).1⟩,one⟩

end TwoTapes.Physical.Preparation
