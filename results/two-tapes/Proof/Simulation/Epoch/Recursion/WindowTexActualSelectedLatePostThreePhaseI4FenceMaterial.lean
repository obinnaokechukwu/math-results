module
public import WindowTexActualSelectedLatePostQuietI4FenceMaterial
public import WindowTexActualLatePhysicalPostProperPrefixJoinMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- One actual reached repaint, actual selected code3 read/write,
and actual D-start branch19 on the same physical table. The
three true prefix receipts imply a single parent post Work, physical
I4 fence, strict proper-return, and original stationary tag/left
custody. The spatial leases are explicitly subsets of the real
parent rectangle. No full future Work is supplied. -/
theorem texActualSelectedLatePostThreePhaseI4FenceMaterial
    {Q a b p h k g u v:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h)
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (E:Fin p≃(Fin k→Fin g×Bool)) (kPos:0<k)
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (zero returned:Fin Q)
    (launch:Fin u) (high:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (fixed:Fin v) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor repaintPaid codePaid branchPaid K SB L s : Nat) (A1 Bp:Int)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (seed:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q u v k g))
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (OriginalPaperParallelAction k (Fin g)))
    (ownsA ownsB:Int→Prop)
    (insideA : ∀ z,ownsA z → A1≤z ∧ z<A1+Int.ofNat (K*L))
    (insideB : ∀ z,ownsB z → Bp≤z ∧ z<Bp+Int.ofNat (SB*L)) :
    let paid:=repaintPaid+codePaid+branchPaid
    let reset:=run S seed repaintPaid
    let branch:=run S reset codePaid
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let space:=fun c:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b) =>
      ownsA c.headA ∧ ownsB c.headB
    let avoid:=fun c:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b) =>
      c.state≠zero ∧ c.state≠returned
    let A:=TexActualSuccessShiftA p a
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let R:=run S seed
    let W:=fun x:Configuration Q A B=>texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hp hB hp hd hr raw) hg)
    let Aobs:=fun w:Fin A=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let CodeObs:=fun w:Fin B=>(stationarySlotPayload gr w,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr w))
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inr y)=>some (U.token (U.keepB y),U.first (U.keepB y),U.last (U.keepB y))
      | _=>none
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    (∀ t≤repaintPaid,space (run S seed t)) →
    (∀ t≤codePaid,space (run S reset t)) →
    (∀ t≤branchPaid,space (run S branch t)) →
    (∀ t<repaintPaid,avoid (run S seed t)) →
    (∀ t<codePaid,avoid (run S reset t)) →
    (∀ t<branchPaid,avoid (run S branch t)) →
    (∀ t≤repaintPaid,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧
      (run S seed t).tapeB=seed.tapeB) →
    (∀ t≤codePaid,(∀ z,Aobs ((run S reset t).tapeA z)=Aobs (reset.tapeA z)) ∧
      ∀ z,CodeObs ((run S reset t).tapeB z)=CodeObs (reset.tapeB z)) →
    (∀ t≤branchPaid,(run S branch t).tapeA=branch.tapeA ∧
      ∀ z,F.oldWord ((run S branch t).tapeB z)=F.oldWord (branch.tapeB z)) →
    (∀ i<s,headerObserve ((W seed).work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) →
    (∀ j,permanentA ((W seed).work.tape (0,j))=permanentA (origin.work.tape (0,j))) →
    Work paid (W seed)=some (W (R paid),texTwoTapeOriginalQuietReports R cursor ordinal 0 paid) ∧
    texActualPhysicalEventTrace (texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) R cursor ordinal 0 paid)=[] ∧
    (∀ t≤paid,∀ z rs,Work t (W seed)=some (z,rs)→
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀ j,permanentA (z.work.tape (0,j))=permanentA (origin.work.tape (0,j)))) ∧
    (∀ t<paid,∀ z rs,Work t (W seed)=some (z,rs)→¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
    (∀ i≤4*L,stationaryB ((W (R paid)).work.tape (1,Bp+Int.ofNat s+Int.ofNat i))=
      stationaryB ((W seed).work.tape (1,Bp+Int.ofNat s+Int.ofNat i))) ∧
    (∀ z,recordLeft ((R paid).tapeB z)=recordLeft (seed.tapeB z)) := by
  intro paid reset branch gr F space avoid A B P R W Work raw U Aobs CodeObs headerObserve permanentA stationaryB recordLeft
    repaintVisits codeVisits branchVisits repaintAvoid codeAvoid branchAvoid repaintFields codeFields branchFields enteredHeader enteredA
  obtain ⟨allVisits,away,proper⟩:=texActualLatePhysicalPostProperPrefixJoinMaterial S seed repaintPaid codePaid branchPaid
    space zero returned repaintVisits codeVisits branchVisits repaintAvoid codeAvoid branchAvoid
  have fields:=texActualSelectedLatePostParentFieldsJoinMaterial ha0 hN hw ha hA hp b0 hc hb hB hd hh hr hg
    S seed repaintPaid codePaid branchPaid repaintFields codeFields branchFields
  have visits (t:Nat)(ht:t≤paid):ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB ∧
      A1≤(run S seed t).headA ∧ (run S seed t).headA<A1+Int.ofNat (K*L) ∧
      Bp≤(run S seed t).headB ∧ (run S seed t).headB<Bp+Int.ofNat (SB*L) := by
    have own:=allVisits t ht
    have aRect:=insideA _ own.1
    have bRect:=insideB _ own.2
    exact ⟨own.1,own.2,aRect.1,aRect.2,bRect.1,bRect.2⟩
  exact texActualSelectedLatePostQuietI4FenceMaterial ha0 hN hw ha hA hp b0 hc hb hB hd hh hr hg hinner E kPos
    S zero returned launch high unit fixed source coins ordinal coin cursor paid K SB L s A1 Bp latch seed origin ownsA ownsB
    away proper visits fields enteredHeader enteredA

end TwoTapes.Physical.Preparation
