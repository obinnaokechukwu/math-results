module
public import WindowTexActualParentEndpointOfAttainedMovingAndLatePathsMaterial
public import WindowTexActualSelectedCompleteFixedDecodedProgramChoiceMaterial
public import WindowTexActualLateStationCausalInvariantMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected parent closure with first startup/ingress paid in datum zero.
A successful attained prefix has an empty late suffix; a measured failed
prefix is joined only to its attained late path, and the terminal packet
is the one represented by that path. No separate opening is charged. -/
theorem texActualSelectedCompleteFixedParentEndpointFromAttainedPathsMaterial {k g K:Nat}
    (X:TexActualFiniteSelectedRootPhysicalAlphabetChoiceMaterial k g) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (s epochStart row startupConstant:Nat) (positive:0<s) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB writesA writesB:Int→Prop) :
    let a:=TexActualEpochBaseAMaterial X.C.perm X.C.guides
    let b:=UnitRulerB X.base
    let A:=2*TexSelectedAllocatorFullA X.C.p a
    let BSize:=TexEpochRecordGuideSize X.C.h*TexFixedArithFullB X.C.p b
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let pos:=texActualRootSelectedEpochPositiveOpenBankMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.D X.C.E X.last
    let close:=texActualSelectedEpochPositiveCloseBankOnMasterMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive
       X.basePositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive X.C.EP X.C.EG X.C.E
    let Q:=0+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial pos.count close.count+1
    let _S:=texActualSelectedCompleteFixedDecodedSentinelChoiceMaterial X hk K
    let P:=texActualSelectedCompleteFixedDecodedProgramChoiceMaterial X hk K
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) X.A.ha X.B.hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec X.A.hA X.C.pPositive X.B.hB X.C.pPositive X.B.hd X.B.hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base X.C.hPositive)
    let V:=texNestedChildRecordView X.C.pPositive (⟨fun d l=>(X.C.E d l).1,fun d l=>(X.C.E d l).2⟩ : TexStationaryRecordView X.C.p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let recordLeft:=texEpochRecordLeftRead X.C.hPositive
    let lift:=@texActualEpochSentinelOldModeMaterial (0+texActualR6CoreExtraMaterial W) pos.count close.count
    let returned:=lift (texActualR6ReturnedModeMaterial 0 W)
    let zero:=lift (texActualR6ZeroModeMaterial 0 W)
    let entry:=lift (texActualR6PreparedModeMaterial 0 W)
    let high:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead X.A.ha X.A.hA X.C.pPositive (stationarySlotOld (by decide:0<2) w)))
    let _put:=texActualSharedUnitPutMaterial X.C.pPositive X.B.hd X.B.hh X.B.hr (texEpochRecordGuidePos X.C.hPositive) X.C.E
    let _unit:=texActualEpochFixedUnitBankMaterial (a:=A) X.blank read _put
    let _launch:=texActualEpochFixedUnitLaunchMaterial X.coldB
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inl z)=>some (texActualRootSelectedDeepAReadMaterial X.A.ha0 X.A.hN X.A.hw X.A.ha X.A.hA X.C.pPositive z)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) X.C.pPositive X.B.h0 X.B.hc X.B.hb X.B.hB X.B.hd X.B.hh X.B.hr X.C.hPositive
    let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q (10*BSize^5+1) 1 k g))
      (TexTwoTapeOriginalWord A BSize) (OriginalPaperParallelAction k (Fin g))
    let Packet:=TexActualLateFramePacketMaterial Q 1 A BSize k g
    let XState:=State×TexActualVirtualRecordMaterial k g
    let Datum:=TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) (Fin k→Fin g)
    let L:=2^s
    let e:=s-decrement s
    let m:=2^e
    let slots:=arity s
    let blocks:=k+10
    let SB:=blocks+15
    let price:=texOriginalActualFixedGlobalPrice k K blocks startupConstant
    let D0:=Bp+Int.ofNat s
    let firstBill:=7*K+8*blocks+166+48*k+k*(7*K+190+2*(blocks+2)+2*k)
    let movingBill:=8*blocks+3*K+122+k*(221+2*blocks+4*k)
    let endingBill:=5*blocks+4*K+86+k*(102+3*K+2*k)
    let lateBill:=5*K+150+6*(blocks+2)+56*k
    let bill:=fun (d:Datum)=>d.prePaid+2+d.postPaid
    ∀ (parent:Configuration Q A BSize) (cut:Nat) (failed:Bool)
      (before:Nat→XState) (firstData:Nat→Datum),
    let start:=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) parent (0:Fin 1) ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A BSize)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    let fence:=fun z:State=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L))∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (start.work.tape (1,Bp+Int.ofNat i)))∧
      (∀ j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j)))
    let edge:=fun (j:Nat) (x y:XState) (d:Datum)=>
      Work (d.prePaid+2+d.postPaid+d.childPaid) x.1=some (y.1,d.rows) ∧
      texActualVirtualRun source m x.1.cursor x.2=some (y.2,d.reports) ∧
      texActualExpectedEvents source x.1.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
      (∀ t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x.1=some (z,rs)→fence z) ∧
      TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price e row slots j x y d ∧
      (∀ t<d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t x.1=some (z,rs)→
        ¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
      (∀ i≤4*L,stationaryB (y.1.work.tape (1,D0+Int.ofNat i))=stationaryB (x.1.work.tape (1,D0+Int.ofNat i)))
    let wrap:=fun (x:Packet)=>texActualLateFramePacketWrapMaterial (u:=10*BSize^5+1) x
    let terminal:=fun (x:XState)=>∃ p:Packet,
      x=(wrap p,p.logical) ∧
      (p.cfg.state=returned ∧ p.cfg.headA=A1 ∧ p.cfg.headB=Bp) ∧
      TexActualVirtualStationaryColumns L read marked (fun i=>p.cfg.tapeB (D0+Int.ofNat i.val)) logical p.logical ∧
      (∀ i≤4*L,(match (wrap p).work.tape (1,D0+Int.ofNat i) with
        | some (.inr w)=>some (recordLeft w)
        | _=>none)=some (decide (i=0)))
    let remaining:=slots-cut
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row s K SB
      A1 Bp parent logical ordinal cursor ownsA ownsB writesA writesB →
    0<cut → cut≤slots → before 0=(start,logical) →
    (∀ j<cut,edge j (before j) (before (j+1)) (firstData j)) →
    bill (firstData 0)≤(startupConstant+firstBill)*L →
    (∀ j,0<j→j<cut→bill (firstData j)≤
      if failed then (movingBill+endingBill+lateBill)*L
      else movingBill*m+(if j+1=slots then endingBill*L else 0)) →
    ((failed=false ∧ cut=slots ∧ terminal (before cut)) ∨
      (failed=true ∧ TexOriginalPhysicalNodeGap source epochStart s row ∧
        ∃ (after:Nat→XState) (lastData:Nat→Datum),
          after 0=before cut ∧
          (∀ j<remaining,edge (cut+j) (after j) (after (j+1)) (lastData j)) ∧
          (∀ j<remaining,bill (lastData j)≤lateBill*L) ∧ terminal (after remaining))) →
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last
      permanentA stationaryB recordLeft epochStart price row s K SB A1 Bp parent logical
      (0:Fin 1) ordinal coin cursor latch ownsA ownsB := by
  intro a b A BSize W pos close Q S P raw base U V read marked token first last recordLeft lift returned zero entry high put unit launch
    permanentA stationaryB State Packet XState Datum L e m slots blocks SB price D0 firstBill movingBill endingBill lateBill bill
    parent cut failed before firstData start Work headerObserve fence edge wrap terminal remaining input cutPos cutLe originEq firstEdges firstBound prefixBill branch
  have completed : ∃ (after:Nat→XState) (lastData:Nat→Datum),
      after 0=before cut ∧ (cut<slots→failed=true) ∧
      (∀ j<remaining,edge (cut+j) (after j) (after (j+1)) (lastData j)) ∧
      (∀ j<remaining,bill (lastData j)≤lateBill*L) ∧
      (failed=true→TexOriginalPhysicalNodeGap source epochStart s row) ∧ terminal (after remaining) := by
    rcases branch with ⟨success,whole,done⟩ | ⟨observed,gap,after,lastData,seam,edges,paid,done⟩
    · let fill:Datum:=⟨0,0,0,[],[],.leaf 0 0⟩
      have empty:remaining=0:=by dsimp [remaining]; omega
      refine ⟨fun _=>before cut,fun _=>fill,rfl,?_,?_,?_,?_,done⟩
      · intro h
        omega
      · intro j hj
        omega
      · intro j hj
        omega
      · intro h
        rw [success] at h
        contradiction
    · exact ⟨after,lastData,seam,fun _=>observed,edges,paid,fun _=>gap,done⟩
  obtain ⟨after,lastData,seam,suffixFailed,lastEdges,suffixBill,failureGap,⟨out,outEq,returnedAt,outChart,outLeft⟩⟩:=completed
  have initialState:(before 0).1=start:=congrArg Prod.fst originEq
  have initialLogical:(before 0).2=logical:=congrArg Prod.snd originEq
  have opened:Work 0 start=some ((before 0).1,[]):=by rw [initialState]; rfl
  have atStart:fence start:=by
    have initialWork:Work 0 (before 0).1=some (start,[]):=by rw [initialState]; rfl
    exact (firstEdges 0 cutPos).2.2.2.1 0 (by omega) start [] initialWork
  have openingFence:∀ t≤0,∀ z rs,Work t start=some (z,rs)→fence z := by
    intro t ht z rs actual
    have t0:t=0:=by omega
    subst t
    change some (start,[])=some (z,rs) at actual
    have same:start=z:=congrArg Prod.fst (Option.some.inj actual)
    rw [←same]
    exact atStart
  have openingKeep:∀ i≤4*L,stationaryB ((before 0).1.work.tape (1,D0+Int.ofNat i))=
      stationaryB (start.work.tape (1,D0+Int.ofNat i)) := by
    rw [initialState]
    intro i _hi
    rfl
  have initialColumns:TexActualVirtualStationaryColumns L read marked (fun i=>parent.tapeB (D0+Int.ofNat i.val)) logical logical := by
    intro i j
    have column:=input.2.1.columns i.val i.isLt j
    have sameMark:texActualFixedRecordCoordinate logical L i.val j=logical.head j ↔ i.val=2*L := by
      rw [←texActualFixedRecordCoordinate_center logical L j]
      exact texActualFixedRecordCoordinate_eq_iff logical L i.val (2*L) j
    have markAt : marked (parent.tapeB (D0+Int.ofNat i.val)) j=decide (i.val=2*L):=column.2
    exact ⟨column.1,by simpa only [sameMark] using markAt⟩
  have inColumns:TexActualVirtualStationaryColumns L read marked (fun i=>parent.tapeB (D0+Int.ofNat i.val)) (before 0).2 (before 0).2 :=
    by rw [initialLogical]; exact initialColumns
  have finalAt:(after remaining).1=wrap out:=congrArg Prod.fst outEq
  have finalLogical:(after remaining).2=out.logical:=congrArg Prod.snd outEq
  have closingLeft:∀ i≤4*L,(match (after remaining).1.work.tape (1,D0+Int.ofNat i) with
        | some (.inr w)=>some (recordLeft w)
        | _=>none)=some (decide (i=0)) := by rw [finalAt]; exact outLeft
  have outColumns:TexActualVirtualStationaryColumns L read marked (fun i=>out.cfg.tapeB (D0+Int.ofNat i.val)) (before 0).2 (after remaining).2 :=
    by rw [initialLogical,finalLogical]; exact outChart
  have firstPrice:0+bill (firstData 0)≤(startupConstant+firstBill+(if failed then endingBill else 0))*L := by
    rw [Nat.zero_add]
    exact firstBound.trans (Nat.mul_le_mul_right L (Nat.le_add_right _ _))
  have actual:=texActualParentEndpointOfAttainedMovingAndLatePathsMaterial S zero returned launch high unit source coins read marked
    token first last permanentA stationaryB recordLeft epochStart price row s K SB 0 blocks startupConstant cut A1 Bp failed
    parent out.cfg (0:Fin 1) out.ctrl ordinal coin cursor out.ordinal out.coin out.cursor latch out.latch ownsA ownsB
    [] before after firstData lastData positive cutPos cutLe rfl suffixFailed seam finalAt returnedAt opened rfl openingFence
    (fun t ht=>False.elim (Nat.not_lt_zero t ht)) firstEdges lastEdges openingKeep closingLeft firstPrice prefixBill suffixBill failureGap inColumns outColumns
  rw [initialLogical] at actual
  exact actual

end TwoTapes.Physical.Preparation
