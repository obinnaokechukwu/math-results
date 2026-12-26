module
public import WindowTexActualSelectedLatePreQuietI4FenceMaterial
public import WindowTexActualLatePhysicalPostProperPrefixJoinMaterial
public import WindowTexActualLateProjectedRunJoinMaterial
public import WindowTexActualLateDirectBExteriorBelowWritesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Exact actual adjacent next-short and direct child preparation
(or any two such reached measured quiet physical phases). Genuine
fields, two visits and nozero/proper conditions imply the addressed
parent pre Work fence at the true summed clock. No new child. -/
theorem texActualSelectedLatePreTwoPhaseI4FenceMaterial
    {Q a b p h k g u v:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h)
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (zero returned:Fin Q)
    (launch:Fin u) (high:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (fixed:Fin v) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor firstPaid secondPaid K SB L s : Nat) (A1 Bp cutoff:Int)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (seed:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q u v k g))
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (OriginalPaperParallelAction k (Fin g)))
    (ownsA ownsB:Int→Prop)
    (headerBelow:∀ i<s,Bp+Int.ofNat i<cutoff)
    (insideA:∀ z,ownsA z→A1≤z ∧ z<A1+Int.ofNat (K*L))
    (insideB:∀ z,ownsB z→Bp≤z ∧ z<Bp+Int.ofNat (SB*L)) :
    let paid:=firstPaid+secondPaid
    let middle:=run S seed firstPaid
    let space:=fun c:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)=>ownsA c.headA∧ownsB c.headB
    let avoid:=fun c:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)=>c.state≠zero ∧ c.state≠returned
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
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inr y)=>some (U.token (U.keepB y),U.first (U.keepB y),U.last (U.keepB y))
      | _=>none
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    (∀ t≤firstPaid,space (run S seed t)) →
    (∀ t≤secondPaid,space (run S middle t)) →
    (∀ t<firstPaid,avoid (run S seed t)) →
    (∀ t<secondPaid,avoid (run S middle t)) →
    (∀ t≤firstPaid,(∀ z,Aobs ((run S seed t).tapeA z)=Aobs (seed.tapeA z)) ∧ ∀ z,z<cutoff → (run S seed t).tapeB z=seed.tapeB z) →
    (∀ t≤secondPaid,(∀ z,Aobs ((run S middle t).tapeA z)=Aobs (middle.tapeA z)) ∧ ∀ z,z<cutoff → (run S middle t).tapeB z=middle.tapeB z) →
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
    (∀ t<paid,∀ z rs,Work t (W seed)=some (z,rs)→¬TexActualWrappedFrameAtReturned returned A1 Bp z) := by
  intro paid middle space avoid A B P R W Work raw U Aobs headerObserve permanentA
    firstVisits secondVisits firstAvoid secondAvoid firstFields secondFields enteredHeader enteredA
  have noThird (t:Nat)(ht:t≤0):space (run S (run S middle secondPaid) t) := by
    have eq:t=0:=Nat.eq_zero_of_le_zero ht
    subst t
    exact secondVisits secondPaid le_rfl
  obtain ⟨allVisits,away,proper⟩:=texActualLatePhysicalPostProperPrefixJoinMaterial S seed firstPaid secondPaid 0
    space zero returned firstVisits secondVisits noThird firstAvoid secondAvoid (fun t ht=>False.elim (Nat.not_lt_zero t ht))
  have heldA:=texActualLateProjectedRunJoinMaterial S seed middle firstPaid secondPaid Aobs (fun _=>()) rfl
    (fun t ht=>⟨(firstFields t ht).1,fun _=>rfl⟩)
    (fun t ht=>⟨(secondFields t ht).1,fun _=>rfl⟩)
  have heldB:=texActualLateDirectBExteriorBelowJoinMaterial S seed middle firstPaid secondPaid cutoff rfl
    (fun t ht=>(firstFields t ht).2) (fun t ht=>(secondFields t ht).2)
  have awayExact : ∀ t<paid,(run S seed t).state≠zero := fun t ht=>away t (by simpa only [Nat.add_zero] using ht)
  have properExact : ∀ t<paid,(run S seed t).state≠returned := fun t ht=>proper t (by simpa only [Nat.add_zero] using ht)
  have visits : ∀ t≤paid,ownsA (run S seed t).headA∧ownsB (run S seed t).headB :=
    fun t ht=>allVisits t (by simpa only [Nat.add_zero] using ht)
  have actual:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit fixed seed source coins ordinal coin cursor paid latch awayExact
  exact texActualSelectedLatePreQuietI4FenceMaterial ha0 hN hw ha hA hp hB hd hr hg hinner
    S zero returned launch high unit fixed source coins ordinal coin cursor paid K SB L s A1 Bp cutoff latch seed origin ownsA ownsB
    headerBelow properExact visits insideA insideB actual (fun t ht=>⟨(heldA t ht).1,heldB t ht⟩) enteredHeader enteredA

end TwoTapes.Physical.Preparation
