module
public import WindowTexActualSelectedLatePostParentFieldsJoinMaterial
public import WindowTexActualSelectedPostHeaderReaderOfRawDigitsMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
public import WindowTexActualRootSelectedDeepAReplaceMaterial
public import WindowTexActualVirtualExitRelationMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual common post-field projection determines the exact
chosen recursive U's header, original stationary endpoint and
independent RecordLeft; the record tuple itself is not an observer. -/
theorem texActualSelectedLatePostParentFieldsToReaderMaterial {a b p r h k g:Nat}
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hrA:0<r)
    (hp:0<p) (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h)
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (E:Fin p≃(Fin k→Fin g×Bool)) (kPos:0<k)
    (x y:Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) :
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hrA hB hp hd hr raw) hg)
    let Bobs:=texActualSelectedLatePostParentBObserveMaterial (a:=2*TexPreparedChildA r (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) hp b0 hc hb hB hd hh hr hg
    Bobs x=Bobs y →
    (U.token (U.keepB x),U.first (U.keepB x),U.last (U.keepB x))=
      (U.token (U.keepB y),U.first (U.keepB y),U.last (U.keepB y)) ∧
    texActualSelectedStationaryEndpointObserveMaterial (a:=2*TexPreparedChildA r (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      hp b0 hc hb hB hd hh hr hg (some (.inr x))=
    texActualSelectedStationaryEndpointObserveMaterial (a:=2*TexPreparedChildA r (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      hp b0 hc hb hB hd hh hr hg (some (.inr y)) ∧
    texEpochRecordLeftRead hg x=texEpochRecordLeftRead hg y := by
  intro raw U Bobs held
  have token := congrArg Prod.fst held
  have flags := congrArg (fun w=>w.2.1) held
  have stationary := congrArg (fun w=>w.2.2.1) held
  have recordLeft := congrArg (fun w=>w.2.2.2) held
  exact ⟨texActualSelectedPostHeaderReaderOfRawDigitsMaterial hA hrA hB hp hd hr hg raw E kPos x y token flags,
    stationary,recordLeft⟩

/-- Actual quiet physical parent post bank on the very same chosen
program. Genuine measured physical visits/fields and real proper
return avoidance supply exact I4 parent fence and endpoint observer
custody for every paid Work prefix. Quiet Work is derived by the
native literal old-row lemma, not assumed as a future whole run. -/
theorem texActualSelectedLatePostQuietI4FenceMaterial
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
    (ordinal coin cursor paid K SB L s : Nat) (A1 Bp:Int)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (seed:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q u v k g))
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (OriginalPaperParallelAction k (Fin g)))
    (ownsA ownsB:Int→Prop)
    (away : ∀ t<paid,(run S seed t).state≠zero)
    (proper : ∀ t<paid,(run S seed t).state≠returned)
    (visits : ∀ t≤paid,ownsA (run S seed t).headA∧ownsB (run S seed t).headB ∧
      A1≤(run S seed t).headA∧(run S seed t).headA<A1+Int.ofNat (K*L)∧
      Bp≤(run S seed t).headB∧(run S seed t).headB<Bp+Int.ofNat (SB*L)) :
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
    let Bobs:=texActualSelectedLatePostParentBObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inr y)=>some (U.token (U.keepB y),U.first (U.keepB y),U.last (U.keepB y))
      | _=>none
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    (∀ t≤paid,(∀ z,Aobs ((R t).tapeA z)=Aobs (seed.tapeA z)) ∧ ∀ z,Bobs ((R t).tapeB z)=Bobs (seed.tapeB z)) →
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
  intro A B P R W Work raw U Aobs Bobs headerObserve permanentA stationaryB recordLeft fields enteredHeader enteredA
  have actual:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit fixed seed source coins ordinal coin cursor paid latch away
  have noEvents:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) R cursor ordinal 0 paid
  have readFields (t:Nat)(ht:t≤paid)(z:Int):
      (U.token (U.keepB ((R t).tapeB z)),U.first (U.keepB ((R t).tapeB z)),U.last (U.keepB ((R t).tapeB z)))=
        (U.token (U.keepB (seed.tapeB z)),U.first (U.keepB (seed.tapeB z)),U.last (U.keepB (seed.tapeB z))) ∧
      stationaryB (some (.inr ((R t).tapeB z)))=stationaryB (some (.inr (seed.tapeB z))) ∧
      recordLeft ((R t).tapeB z)=recordLeft (seed.tapeB z) :=
    texActualSelectedLatePostParentFieldsToReaderMaterial ha hA hp hp b0 hc hb hB hd hh hr hg hinner E kPos _ _ ((fields t ht).2 z)
  refine ⟨actual paid le_rfl,noEvents,?_,?_,?_,?_⟩
  · intro t ht z rs work
    have same:W (R t)=z:=congrArg Prod.fst (Option.some.inj ((actual t ht).symm.trans work))
    rw [←same]
    have seen := visits t ht
    refine ⟨⟨⟨seen.1,seen.2.1⟩,seen.2.2⟩,?_,?_⟩
    · intro i hi
      exact (congrArg some (readFields t ht (Bp+Int.ofNat i)).1).trans (enteredHeader i hi)
    · intro j
      exact (congrArg some ((fields t ht).1 j)).trans (enteredA j)
  · intro t ht z rs work bad
    have same:W (R t)=z:=congrArg Prod.fst (Option.some.inj ((actual t ht.le).symm.trans work))
    rw [←same] at bad
    exact proper t ht ((texActualWrappedFrameAtReturned_iff returned A1 Bp (R t) fixed ordinal coin cursor latch).mp bad).1
  · intro i _hi
    exact (readFields paid le_rfl (Bp+Int.ofNat s+Int.ofNat i)).2.1
  · intro z
    exact (readFields paid le_rfl z).2.2

end TwoTapes.Physical.Preparation
