module
public import WindowTexActualSelectedMovingCausalPacketCommonParentPrefixMaterial
public import WindowTexActualMovingCausalPhysicalEdgeFromPrefixAndQuietTailMaterial
public import WindowTexActualSelectedPostHeaderReaderOfRawDigitsMaterial
public import WindowTexActualHeaderDigitObserverFactorsMaterial
public import WindowTexActualSharedUnitSelectedEndpointObserverMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The one actual selected moving packet and its genuinely measured quiet
tail produce the original parent physical edge.  The tail may finish at
the parent returned address; every strictly earlier tail state must have
been proved non-returned by the actual physical bank.  The original
stationary endpoint observer, not equality of mutable data, is preserved
at the attained output. No second packet, child, or execution is selected. -/
theorem texActualSelectedMovingCausalPhysicalEdgeFromSamePacketParentHeaderMaterial
    {q u v a b p h k g:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hB:0<TexFixedArithRaw b) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (E:Fin p≃(Fin k → Fin g×Bool)) (hk:0<k)
    (S:Table q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price parentRow slots j K s:Nat) (A1 Bp:Int)
    (ownsA ownsB:Int → Prop)
    (x:Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (ctrl:Fin v) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical:TexActualVirtualRecordMaterial k g)
    (returned peek:Fin q)
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g))):
    let A:=TexActualSuccessShiftA p a
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let blocks:=k+10
    let SB:=blocks+15
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let D0:=Bp+Int.ofNat s
    let Aj:=A1+Int.ofNat (j*(K*m))
    let W:=D0+Int.ofNat (4*L+1)
    let Bc:=W+Int.ofNat ((blocks+2)*m)
    let gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(E d l).1,fun d l=>(E d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp x)
      | _=>none
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp h0 hc hb hB hd hh hr hg
    let preObserver:=texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp
    let returnObserver:=fun w:Fin A=>consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    let headerDigit:=texActualHeaderDigitObserveMaterial hd hr gr
    ∀ pack:TexActualMovingCausalPrefixPacketMaterial S P source coins epochStart price parentRow slots j e K SB Aj W Bc
      read marked permanentA preObserver returnObserver ownsA ownsB x ctrl ordinal coin cursor latch logical,
    ∀ tailPaid:Nat,
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let start:=texActualNonrootPhysicalWrap (u:=u) x ctrl ordinal coin cursor latch
    let prefixOut:=texActualNonrootPhysicalWrap (u:=u) pack.out pack.virt pack.ord pack.co pack.cur pack.lat
    let wrapTail (z:Configuration q A B):=texActualNonrootPhysicalWrap (u:=u) z pack.virt pack.ord pack.co pack.cur pack.lat
    let R:=run S pack.out
    let y:=wrapTail (R tailPaid)
    let _tailRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k → Fin g) R pack.cur pack.ord 0 tailPaid
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inr z)=>some (token z,first z,last z)
      | _=>none
    let fence:=fun z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g))=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*L)) ∧
      (∀ i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀ i,permanentA (z.work.tape (0,i))=permanentA (origin.work.tape (0,i)))
    let proper:=TexActualWrappedFrameAtReturned returned A1 Bp
    run S pack.finish 1=⟨peek,pack.finish.tapeA,pack.finish.tapeB,Aj,Bc-1⟩ →
    (∀ z,ownsA z → A1≤z∧z<A1+Int.ofNat (K*L)) →
    (∀ z,ownsB z → Bp≤z∧z<Bp+Int.ofNat (SB*L)) →
    (∀ i<s,headerObserve (start.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) →
    (∀ i,permanentA (start.work.tape (0,i))=permanentA (origin.work.tape (0,i))) →
    cursor=epochStart+(parentRow*slots+j)*2^e →
    (∀ t≤tailPaid,Work t prefixOut=some (wrapTail (R t),texTwoTapeOriginalQuietReports R pack.cur pack.ord 0 t)) →
    (∀ t≤tailPaid,(ownsA (R t).headA∧ownsB (R t).headB)∧
      (∀ z,returnObserver ((R t).tapeA z)=returnObserver (pack.out.tapeA z))∧
      (∀ i<s,headerDigit ((R t).tapeB (Bp+Int.ofNat i))=headerDigit (pack.out.tapeB (Bp+Int.ofNat i)))) →
    (∀ t<tailPaid,(R t).state≠returned) →
    (∀ i≤4*L,stationaryB (y.work.tape (1,D0+Int.ofNat i))=stationaryB (prefixOut.work.tape (1,D0+Int.ofNat i))) →
    ∃ d:TexActualCausalFrameSlotDatumMaterial
      (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k → Fin g)) (Fin k → Fin g),
      TexActualCausalParentPhysicalEdgeMaterial P source coins stationaryB D0 L fence proper read marked epochStart price e parentRow slots j
        (start,logical) (y,pack.logicalOut) d ∧
      d.prePaid=pack.prePaid ∧ d.childPaid=pack.childPaid ∧ d.postPaid=pack.returnPaid+tailPaid ∧
      d.tree=pack.tree ∧ d.reports=pack.semanticRows :=by
  intro A B blocks SB L e m D0 Aj W Bc gr raw base U V read marked token first last permanentA stationaryB preObserver returnObserver headerDigit
    pack tailPaid Work start prefixOut wrapTail R y tailRows headerObserve fence proper callerOne insideA insideB enteredHeader enteredA sourceAt
    tailWork tailFields tailProper tailStationary
  have common:=texActualSelectedMovingCausalPacketCommonParentPrefixMaterial ha0 hN hw ha hA hp S P source coins
    epochStart price parentRow slots j K s A1 Bp read marked token first last ownsA ownsB x ctrl ordinal coin cursor latch logical
    returned peek origin pack callerOne insideA insideB enteredHeader enteredA
  have endpoint:=common.2.2.2.1
  have atPrefixEnd:fence prefixOut:=
    (common.2.2.2.2.1 (pack.prePaid+(pack.childPaid+2)+pack.returnPaid) le_rfl prefixOut _ endpoint).1
  have tailFence (t:Nat)(ht:t≤tailPaid) (z rs)(actual:Work t prefixOut=some (z,rs)):fence z:=by
    have same:wrapTail (R t)=z:=congrArg Prod.fst (Option.some.inj ((tailWork t ht).symm.trans actual))
    rw [←same]
    have h:=tailFields t ht
    have haRect:=insideA _ h.1.1
    have hbRect:=insideB _ h.1.2
    refine ⟨⟨h.1,haRect.1,haRect.2,hbRect.1,hbRect.2⟩,?_,?_⟩
    · intro i hi
      let pos:=Bp+Int.ofNat i
      have held:=h.2.2 i hi
      have fields:=texActualSelectedPostHeaderReaderOfRawDigitsMaterial hA hp hB hp hd hr hg raw E hk
        ((R t).tapeB pos) (pack.out.tapeB pos) (congrArg Prod.fst held) (congrArg Prod.snd held)
      exact (congrArg some fields).trans (atPrefixEnd.2.1 i hi)
    · intro i
      exact (congrArg some (h.2.1 i)).trans (atPrefixEnd.2.2 i)
  have tailAvoid (t:Nat)(ht:t<tailPaid) (z rs)(actual:Work t prefixOut=some (z,rs)):¬proper z:=by
    have same:wrapTail (R t)=z:=congrArg Prod.fst (Option.some.inj ((tailWork t ht.le).symm.trans actual))
    rw [←same]
    intro bad
    exact tailProper t ht ((texActualWrappedFrameAtReturned_iff returned A1 Bp (R t) pack.virt pack.ord pack.co pack.cur pack.lat).mp bad).1
  have station (i:Nat)(hi:i≤4*L):
      stationaryB (y.work.tape (1,D0+Int.ofNat i))=stationaryB (start.work.tape (1,D0+Int.ofNat i)):=by
    have rawHeld:=common.2.2.2.2.2 i hi
    have one:stationaryB (prefixOut.work.tape (1,D0+Int.ofNat i))=stationaryB (start.work.tape (1,D0+Int.ofNat i)):=
      congrArg (fun w:Fin B=>stationaryB (some (Sum.inr w : TexTwoTapeOriginalWord A B))) rawHeld
    exact (tailStationary i hi).trans one
  have quiet:texActualPhysicalEventTrace tailRows=[]:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) R pack.cur pack.ord 0 tailPaid
  exact texActualMovingCausalPhysicalEdgeFromPrefixAndQuietTailMaterial S P source coins epochStart price parentRow slots j e K SB Aj W Bc
    read marked permanentA preObserver returnObserver ownsA ownsB x ctrl ordinal coin cursor latch logical pack
    (R tailPaid) tailPaid tailRows stationaryB D0 L fence proper sourceAt (tailWork tailPaid le_rfl) quiet
    (fun t ht z rs h=>(common.1 t ht z rs h).1)
    (fun t ht z rs h=>(common.2.1 t ht z rs h).1)
    (fun t ht z rs h=>(common.2.2.1 t ht z rs h).1) tailFence
    (fun t ht z rs h=>(common.1 t ht.le z rs h).2.1)
    (fun t ht z rs h=>(common.2.1 t ht.le z rs h).2.1)
    (fun t ht z rs h=>(common.2.2.1 t ht.le z rs h).2.1) tailAvoid station

end TwoTapes.Physical.Preparation
