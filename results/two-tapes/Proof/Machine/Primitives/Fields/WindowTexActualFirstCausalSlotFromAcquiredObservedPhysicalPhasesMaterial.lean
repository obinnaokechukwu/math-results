module
public import WindowTexActualFirstCausalSlotFromAcquiredSlicesMaterial
public import WindowTexActualFirstAcquiredStrictParentFenceMaterial
public import WindowTexActualSelectedQuietI4FenceFromObservedHeaderMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Full first causal slot from a single acquired actual first child and actual
pre/post physical observations. The true Work slices, parent rectangle, protected
header and permanent A, relative child tree and exact quiet post are combined
on that same run; the parent proper-return exclusion is not supplied as an axiom. -/
theorem texActualFirstCausalSlotFromAcquiredObservedPhysicalPhasesMaterial
    {Q a b p h k g u v:Nat}
    (kPos:0<k) (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg:0<h)
    (enc:Fin p≃TexOriginalLogicalRecord k g)
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (zero returned:Fin Q)
    (launch:Fin u) (high:Fin (TexActualSuccessShiftA p a)→ Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price row slots s exponent prePaid childPaid resetPaid postPaid K SB:Nat)
    (A1 Bp Bc:Int)
    (parent child finish:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (ctrl virt:Fin v) (ord co cur ord' co' cur':Nat)
    (lat lat':Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical out:TexActualVirtualRecordMaterial k g) (tree:ClockTree)
    (childRows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→ Fin g)))
    (ownsA ownsB:Int→ Prop)
    (insideA:∀z,ownsA z→ A1≤z∧z<A1+Int.ofNat (K*2^s))
    (insideB:∀z,ownsB z→ Bp≤z∧z<Bp+Int.ofNat (SB*2^s))
    (childInsideA:A1≤A1∧A1+Int.ofNat (K*2^exponent)≤A1+Int.ofNat (K*2^s))
    (childInsideB:Bp<Bc-1∧Bc+Int.ofNat (SB*2^exponent)≤Bp+Int.ofNat (SB*2^s))
    (headerBelow:∀i<s,Bp+Int.ofNat i<Bc) :
    let A:=TexActualSuccessShiftA p a
    let B:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec (texPreparedBankCountCodec hA hp hB hp hd hr raw) hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩:TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let Aobs:=texActualRootSelectedDeepAReadMaterial ha0 hN hw ha hA hp
    let Bobs:=texActualHeaderDigitObserveMaterial hd hr (texEpochRecordGuidePos hg)
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    let permanentA:=fun w:Option (TexTwoTapeOriginalWord A B)=>match w with
      | some (.inl x)=>some (Aobs x)
      | _=>none
    let origin:=texActualNonrootPhysicalWrap (u:=u) parent ctrl ord co cur lat
    let _entry:=texActualNonrootPhysicalWrap (u:=u) child ctrl ord co cur lat
    let resumed:=run S finish 2
    let wrap:=fun c:Configuration Q A B=>texActualNonrootPhysicalWrap (u:=u) c virt ord' co' cur' lat'
    let y:=wrap (run S resumed postPaid)
    let fence:=fun z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q u v k g))
      (TexTwoTapeOriginalWord A B) (OriginalPaperParallelAction k (Fin g))=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*2^s)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*2^s)) ∧
      (∀i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀j,permanentA (z.work.tape (0,j))=permanentA (origin.work.tape (0,j)))
    TexActualFirstAcquiredSlicesMaterial S P source coins read marked permanentA A1 Bc exponent K SB prePaid childPaid resetPaid
      parent child finish ctrl virt ord co cur ord' co' cur' lat lat' logical out childRows ownsA ownsB →
    child.headB=Bc →
    (∀t≤prePaid,(∀z,Aobs ((run S parent t).tapeA z)=Aobs (parent.tapeA z)) ∧
      ∀ i<s,Bobs ((run S parent t).tapeB (Bp+Int.ofNat i))=Bobs (parent.tapeB (Bp+Int.ofNat i))) →
    (∀t<prePaid,(run S parent t).state≠returned) →
    (∀t≤postPaid,Work t (wrap resumed)=some (wrap (run S resumed t),texTwoTapeOriginalQuietReports (run S resumed) cur' ord' 0 t)) →
    (∀t≤postPaid,(∀z,Aobs ((run S resumed t).tapeA z)=Aobs (resumed.tapeA z)) ∧
      ∀i<s,Bobs ((run S resumed t).tapeB (Bp+Int.ofNat i))=Bobs (resumed.tapeB (Bp+Int.ofNat i))) →
    (∀t<postPaid,(run S resumed t).state≠returned) →
    (∀t≤postPaid,ownsA (run S resumed t).headA∧ownsB (run S resumed t).headB) →
    cur=epochStart+(row*slots+0)*2^exponent → cur'=cur+2^exponent → ord'=ord+2^exponent →
    texActualTreeBegin tree=0 → texActualTreeStop tree=childPaid →
    ClockTree.TexActualExponentCertificate source epochStart price exponent (row*slots+0) tree →
    ∃ d:TexActualCausalFrameSlotDatumMaterial (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→ Fin g)) (Fin k→ Fin g),
      d.prePaid=prePaid∧d.childPaid=childPaid∧d.postPaid=postPaid∧d.tree=tree ∧
      Work (d.prePaid+2+d.postPaid+d.childPaid) origin=some (y,d.rows) ∧
      texActualVirtualRun source (2^exponent) origin.cursor logical=some (out,d.reports) ∧
      texActualExpectedEvents source origin.cursor d.reports=some (texActualPhysicalEventTrace d.rows) ∧
      (∀t≤d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t origin=some (z,rs)→ fence z) ∧
      TexActualCausalStrictSlotChildEvidenceMaterial P source coins read marked epochStart price exponent row slots 0
        (origin,logical) (y,out) d ∧
      (∀t<d.prePaid+2+d.postPaid+d.childPaid,∀ z rs,Work t origin=some (z,rs)→¬TexActualWrappedFrameAtReturned returned A1 Bp z) :=by
  intro A B P Work raw U V read marked token first last Aobs Bobs headerObserve permanentA origin entry resumed wrap y fence
    acquired pose preFields preProper postQuiet postFields postProper postVisits sourceAt cursorAt ordinalAt beginAt stopAt cert
  obtain ⟨childEq,preQuiet,preOwn,slices⟩:=acquired
  have preVisits (t:Nat)(ht:t≤prePaid):ownsA (run S parent t).headA∧ownsB (run S parent t).headB :=
    preOwn t ht _ _ (preQuiet t ht)
  have pre:=texActualSelectedQuietI4FenceFromObservedHeaderMaterial kPos ha0 hN hw ha hA hp hB hd hr hg enc hinner
    S zero returned launch high unit ctrl source coins ord co cur prePaid K SB (2^s) s A1 Bp lat parent origin ownsA ownsB
    preProper preVisits insideA insideB preQuiet preFields (fun _ _=>rfl) (fun _=>rfl)
  have preEnd : Work prePaid origin=some (entry,texTwoTapeOriginalQuietReports (run S parent) cur ord 0 prePaid) := by
    have h:=pre.1
    rw [←childEq] at h
    exact h
  have entered:=pre.2.2.1 prePaid le_rfl entry _ preEnd
  have strict:=texActualFirstAcquiredStrictParentFenceMaterial S zero returned launch high unit source coins token first last permanentA
    A1 Bp A1 Bc K SB (2^s) exponent s prePaid childPaid resetPaid read marked parent child finish ctrl virt ord co cur ord' co' cur'
    lat lat' childRows origin ownsA ownsB childInsideA childInsideB headerBelow logical out
    ⟨childEq,preQuiet,preOwn,slices⟩ entered.2.1 entered.2.2
  have strictWork := slices.2.2.2.2.2.2.2.1 2 le_rfl
  have atResumed := strict (childPaid+2) le_rfl (wrap resumed) _ strictWork
  have post:=texActualSelectedQuietI4FenceFromObservedHeaderMaterial kPos ha0 hN hw ha hA hp hB hd hr hg enc hinner
    S zero returned launch high unit virt source coins ord' co' cur' postPaid K SB (2^s) s A1 Bp lat' resumed origin ownsA ownsB
    postProper postVisits insideA insideB postQuiet postFields atResumed.2.1 atResumed.2.2.1
  have strictFence (t:Nat)(ht:t≤childPaid+2) z rs (actual:Work t entry=some (z,rs)):fence z∧¬TexActualWrappedFrameAtReturned returned A1 Bp z := by
    have h:=strict t ht z rs actual
    exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩
  exact texActualFirstCausalSlotFromAcquiredSlicesMaterial S zero returned launch high unit source coins read marked permanentA
    epochStart price exponent row slots prePaid childPaid resetPaid postPaid K SB A1 Bp Bc parent child finish ctrl virt ord co cur ord' co' cur'
    lat lat' logical out tree childRows (texTwoTapeOriginalQuietReports (run S resumed) cur' ord' 0 postPaid) ownsA ownsB y fence
    ⟨childEq,preQuiet,preOwn,slices⟩ pose post.1 post.2.1 pre.2.2.1 strictFence post.2.2.1 pre.2.2.2 post.2.2.2
    sourceAt cursorAt ordinalAt beginAt stopAt cert

end TwoTapes.Physical.Preparation
