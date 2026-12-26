module
public import WindowTexActualEndpointStrictReceiptNonrootExteriorHeaderTreeMaterial
public import WindowTexActualStrictCallerRecoverSameChildSlicesMaterial
public import WindowTexActualStrictChildThroughCallerParentFenceMaterial
public import WindowTexActualRecursiveI4EndpointReceiptMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- A measured actual nonfirst pre segment supplies its literal child,
not an elected future frame. At this one child apply only the enriched
strictly smaller induction hypothesis; the same physical receipt then
drives the two literal caller ticks and the whole parent fence. Retains
the exact child tree, child and caller Work slices and virtual exits. -/
theorem texActualAttainedPreStrictEnrichedIHThenCallerMaterial
    {q u v a b k g pa pb:Nat}{OA OB:Type}
    (S:Table q a b) (zero entry returned peek:Fin q)
    (retAway:returned≠zero) (peekAway:peek≠zero)
    (code:Fin b→Fin 4) (resumeFor:Fin 4→Fin q) (saved:Fin 4) (nonroot:saved≠0)
    (retRow:∀ x y,S returned x y=⟨peek,x,y,.stay,.left⟩)
    (peekRow:∀ x y,code y≠0→S peek x y=⟨resumeFor (code y),x,y,.stay,.right⟩)
    (launch:Fin u) (high:Fin a→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (read:Fin b→Fin k→Fin g) (marked:Fin b→Fin k→Bool) (token first last:Fin b→Bool)
    (U:UnaryCountCodec a b pa pb) (V:TexStationaryRecordView pb k g)
    (permanentA:Option (TexTwoTapeOriginalWord a b)→OA) (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB)
    (recordLeft:Fin b→Bool) (recordEnd:Fin b→Fin 2)
    (epochStart price parentS exponent parentRow slots j K SB prePaid:Nat)
    (strict:exponent<parentS) (A1 Bp Aj Bc:Int)
    (station:Configuration q a b) (logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin v) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (origin:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g)) (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (ownsA ownsB writesA writesB:Int→Prop)
    (insideA:A1≤Aj ∧ Aj+Int.ofNat (K*2^exponent)≤A1+Int.ofNat (K*2^parentS))
    (insideB:Bp<Bc-1 ∧ Bc+Int.ofNat (SB*2^exponent)≤Bp+Int.ofNat (SB*2^parentS))
    (headerBelow:∀ i<parentS,Bp+Int.ofNat i<Bc)
    (ownCode:ownsB (Bc-1)) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let wrap:=fun x:Configuration q a b=>texActualNonrootPhysicalWrap (u:=u) x ctrl ordinal coin cursor latch
    let x:=wrap station
    let child:=run S station prePaid
    let start:=wrap child
    let preRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) (run S station) cursor ordinal 0 prePaid
    let headerObserve:=fun w:Option (TexTwoTapeOriginalWord a b)=>match w with
      | some (.inr y)=>some (token y,first y,last y)
      | _=>none
    let fence:=fun z:TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g)) (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))=>
      ((ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
        A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*2^parentS)∧
        Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (SB*2^parentS)) ∧
      (∀ i<parentS,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (origin.work.tape (1,Bp+Int.ofNat i))) ∧
      (∀ z0,permanentA (z.work.tape (0,z0))=permanentA (origin.work.tape (0,z0)))
    (∀ t≤prePaid,Work t x=some (wrap (run S station t),texTwoTapeOriginalQuietReports (run S station) cursor ordinal 0 t)) →
    (∀ t≤prePaid,∀ z rs,Work t x=some (z,rs)→fence z) →
    (∀ t<prePaid,∀ z rs,Work t x=some (z,rs)→¬TexActualWrappedFrameAtReturned returned A1 Bp z) →
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart (parentRow*slots+j) exponent K SB
      Aj Bc child logical ordinal cursor ownsA ownsB writesA writesB →
    (∀ i≤4*2^exponent,recordEnd (child.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=(if i=4*2^exponent then (1:Fin 2) else 0)) →
    (∀ i≤4*2^exponent,recordLeft (child.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=decide (i=0)) →
    code (child.tapeB (Bc-1))=saved →
    (∀ e row,e<parentS→∀ (Ac Bchild:Int)(c:Configuration q a b)(lg:TexActualVirtualRecordMaterial k g)
      (virtual:Fin v)(o co cur:Nat)(lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row e K SB
        Ac Bchild c lg o cur ownsA ownsB writesA writesB →
      (∀ i≤4*2^e,recordEnd (c.tapeB (Bchild+Int.ofNat e+Int.ofNat i))=(if i=4*2^e then (1:Fin 2) else 0)) →
      (∀ i≤4*2^e,recordLeft (c.tapeB (Bchild+Int.ofNat e+Int.ofNat i))=decide (i=0)) →
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price row e K SB Ac Bchild c lg virtual o co cur lat ownsA ownsB) →
    ∃ (childPaid:Nat)(childFinish:Configuration q a b)(virt:Fin v)(ord co cur:Nat)
      (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (childRows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (out:TexActualVirtualRecordMaterial k g)(tree:ClockTree),
      let R:=run S childFinish
      let W:=fun z:Configuration q a b=>texActualNonrootPhysicalWrap (u:=u) z virt ord co cur lat
      let callerRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) R cur ord 0 2
      let resumed:=W (R 2)
      Work prePaid x=some (start,preRows) ∧
      Work childPaid start=some (W childFinish,childRows) ∧
      Work 2 (W childFinish)=some (resumed,callerRows) ∧
      texActualPhysicalEventTrace preRows=[] ∧
      (∀ t≤prePaid,∀ z rs,Work t x=some (z,rs)→fence z) ∧
      (∀ t≤childPaid+2,∀ z rs,Work t start=some (z,rs)→fence z ∧ ¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
      (∀ t<prePaid,∀ z rs,Work t x=some (z,rs)→¬TexActualWrappedFrameAtReturned returned A1 Bp z) ∧
      TexActualVirtualExitMaterial source (2^exponent) cursor (Bc+Int.ofNat exponent) read marked child childFinish logical out childRows ∧
      TexActualVirtualExitMaterial source (2^exponent) cursor (Bc+Int.ofNat exponent) read marked child (R 2) logical out (childRows++callerRows) ∧
      cursor=epochStart+(parentRow*slots+j)*2^exponent ∧ cur=cursor+2^exponent ∧ ord=ordinal+2^exponent ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=childPaid ∧
      ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*slots+j) tree ∧
      R 2=⟨resumeFor saved,childFinish.tapeA,childFinish.tapeB,Aj,Bc⟩ ∧
      (∀ z,z<Aj ∨ Aj+Int.ofNat (K*2^exponent)≤z → (R 2).tapeA z=child.tapeA z) ∧
      (∀ z,z<Bc ∨ Bc+Int.ofNat (SB*2^exponent)≤z → (R 2).tapeB z=child.tapeB z) ∧
      (∀ i<exponent,let y:=(R 2).tapeB (Bc+Int.ofNat i);let x:=child.tapeB (Bc+Int.ofNat i);
        (token y,first y,last y)=(token x,first x,last x)) ∧
      (∀ i≤4*2^exponent,stationaryB (resumed.work.tape (1,Bc+Int.ofNat exponent+Int.ofNat i))=
        stationaryB (start.work.tape (1,Bc+Int.ofNat exponent+Int.ofNat i))) ∧
      (0<exponent→∀ i≤4*2^exponent,recordLeft ((R 2).tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=decide (i=0)) := by
  intro P Work wrap x child start preRows headerObserve fence pre preFence preAvoid childInput childEnd childLeft authored ih
  have selected:=ih exponent (parentRow*slots+j) strict Aj Bc child logical ctrl ordinal coin cursor latch childInput childEnd childLeft
  have childHeadB:child.headB=Bc:=childInput.2.1.poseB
  have sourceCursor:cursor=epochStart+(parentRow*slots+j)*2^exponent:=childInput.2.2.2.2.1
  obtain ⟨childPaid,childFinish,virt,ord,co,cur,lat,childRows,out,tree,_paidPos,_retMode,_headA,_headB,
    childWork,_savedWhole,one,two,_readback,joined,allOwn,strictExit,cursorAt,ordinalAt,_treeEvidence,beginAt,stopAt,cert,
    stationHeld,positiveLeft,_unitLeft,rawPrefix,exteriorA,exteriorB,_Aheld,headerHeld,_unitCase,rectangle⟩:=
    texActualEndpointStrictReceiptNonrootExteriorHeaderTreeMaterial S zero returned peek retAway peekAway code resumeFor saved nonroot retRow peekRow
      launch high unit source coins read marked token first last permanentA stationaryB recordLeft epochStart price exponent parentRow slots j K SB Aj Bc
      child logical ctrl ordinal coin cursor latch ownsA ownsB ownCode childHeadB sourceCursor authored selected
  let R:=run S childFinish
  let W:=fun z:Configuration q a b=>texActualNonrootPhysicalWrap (u:=u) z virt ord co cur lat
  let callerRows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) R cur ord 0 2
  let resumed:=W (R 2)
  have preAt:Work prePaid x=some (start,preRows):=pre prePaid le_rfl
  have enter:=preFence prePaid le_rfl start preRows preAt
  have strictFence:=texActualStrictChildThroughCallerParentFenceMaterial S zero returned peek (resumeFor saved) launch high unit
    source coins token first last permanentA A1 Bp Aj Bc K SB (2^parentS) (2^exponent) parentS childPaid child childFinish
    ctrl virt ordinal coin cursor ord co cur latch lat childRows origin ownsA ownsB insideA insideB headerBelow childWork one two joined allOwn
    rectangle (fun t ht z rs actual=>⟨(rawPrefix t ht z rs actual).2.1,(rawPrefix t ht z rs actual).2.2⟩) enter.2.1 enter.2.2
  have strictWork:Work (childPaid+2) start=some (resumed,childRows++callerRows):=joined 2 le_rfl
  have caller:=texActualStrictCallerRecoverSameChildSlicesMaterial (originalPaperPreDriver P) source coins childPaid start (W childFinish)
    resumed childRows callerRows childWork strictWork
  have rowExact:R 2=⟨resumeFor saved,childFinish.tapeA,childFinish.tapeB,Aj,Bc⟩:=two
  have echo:(R 2).tapeB=childFinish.tapeB:=by rw [rowExact]

  have quiet:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) R cur ord 0 2
  have childExit:=texActualStrictCallerRecoverChildVirtualExitMaterial source (2^exponent) cursor (Bc+Int.ofNat exponent)
    read marked child childFinish (R 2) logical out childRows callerRows strictExit echo quiet
  have strictFenceExact (t:Nat)(ht:t≤childPaid+2) z rs (actual:Work t start=some (z,rs)):
      fence z ∧ ¬TexActualWrappedFrameAtReturned returned A1 Bp z := by
    have h:=strictFence t ht z rs actual
    exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩
  have preQuiet:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) (run S station) cursor ordinal 0 prePaid
  exact ⟨childPaid,childFinish,virt,ord,co,cur,lat,childRows,out,tree,preAt,childWork,caller,preQuiet,preFence,strictFenceExact,preAvoid,
    childExit,strictExit,sourceCursor,cursorAt,ordinalAt,beginAt,stopAt,cert,two,exteriorA,exteriorB,headerHeld,stationHeld,positiveLeft⟩

end TwoTapes.Physical.Preparation
