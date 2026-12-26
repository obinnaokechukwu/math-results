module
public import WindowTexActualSelectedLatePostQuietI4FenceMaterial
public import WindowTexActualVirtualEventChronologyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The real preparatory quiet Work on the actual measured physical
prefix. True earlier-parent B bytes and deepest A custody supply
the exact original parent header/permanent observer; actual leases
are subsets of the I4 parent rectangle and the actual controller
avoids early addressed parent return. No alternative local trace. -/
theorem texActualSelectedLatePreQuietI4FenceMaterial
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
    (ordinal coin cursor paid K SB L s : Nat) (A1 Bp cutoff:Int)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (seed:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q u v k g))
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (OriginalPaperParallelAction k (Fin g)))
    (ownsA ownsB:Int→Prop)
    (headerBelow:∀ i<s,Bp+Int.ofNat i<cutoff)
    (proper : ∀ t<paid,(run S seed t).state≠returned)
    (visits : ∀ t≤paid,ownsA (run S seed t).headA∧ownsB (run S seed t).headB)
    (insideA:∀ z,ownsA z→A1≤z ∧ z<A1+Int.ofNat (K*L))
    (insideB:∀ z,ownsB z→Bp≤z ∧ z<Bp+Int.ofNat (SB*L)) :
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
    (∀ t≤paid,Work t (W seed)=some (W (R t),texTwoTapeOriginalQuietReports R cursor ordinal 0 t)) →
    (∀ t≤paid,(∀ z,Aobs ((R t).tapeA z)=Aobs (seed.tapeA z)) ∧ ∀ z,z<cutoff → (R t).tapeB z=seed.tapeB z) →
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
  intro A B P R W Work raw U Aobs headerObserve permanentA actual fields enteredHeader enteredA
  have noEvents:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) R cursor ordinal 0 paid
  refine ⟨actual paid le_rfl,noEvents,?_,?_⟩
  · intro t ht z rs work
    have same:W (R t)=z:=congrArg Prod.fst (Option.some.inj ((actual t ht).symm.trans work))
    rw [←same]
    have seen:=visits t ht
    have aRect:=insideA _ seen.1
    have bRect:=insideB _ seen.2
    refine ⟨⟨⟨seen.1,seen.2⟩,aRect.1,aRect.2,bRect.1,bRect.2⟩,?_,?_⟩
    · intro i hi
      have rawHeld: (R t).tapeB (Bp+Int.ofNat i)=seed.tapeB (Bp+Int.ofNat i):=(fields t ht).2 _ (headerBelow i hi)
      exact (congrArg (fun w=>headerObserve (some (.inr w))) rawHeld).trans (enteredHeader i hi)
    · intro j
      exact (congrArg some ((fields t ht).1 j)).trans (enteredA j)
  · intro t ht z rs work bad
    have same:W (R t)=z:=congrArg Prod.fst (Option.some.inj ((actual t ht.le).symm.trans work))
    rw [←same] at bad
    exact proper t ht ((texActualWrappedFrameAtReturned_iff returned A1 Bp (R t) fixed ordinal coin cursor latch).mp bad).1

end TwoTapes.Physical.Preparation
