module
public import WindowTexActualEndpointStrictReceiptNonrootExteriorMaterial
public import WindowTexActualRelativeChildTreeEvidenceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Same actual strict callback exterior and original protected header
fields from a single selected recursive endpoint receipt. -/
theorem texActualEndpointStrictReceiptNonrootExteriorHeaderTreeMaterial
    {q u v a b k g : Nat}{OA OB : Type}
    (S : Table q a b) (zero returned peek : Fin q)
    (retAway : returned≠zero) (peekAway : peek≠zero)
    (code : Fin b→Fin 4) (resumeFor : Fin 4→Fin q)
    (saved : Fin 4) (nonroot : saved≠0)
    (retRow : ∀ x y,S returned x y=⟨peek,x,y,.stay,.left⟩)
    (peekRow : ∀ x y,code y≠0→S peek x y=⟨resumeFor (code y),x,y,.stay,.right⟩)
    (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (read : Fin b→Fin k→Fin g) (marked : Fin b→Fin k→Bool)
    (token first last : Fin b→Bool)
    (permanentA : Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB : Option (TexTwoTapeOriginalWord a b)→OB) (recordLeft : Fin b→Bool)
    (epochStart price exponent parentRow arityChild j K SB : Nat) (Aj Bc : Int)
    (child : Configuration q a b) (logical : TexActualVirtualRecordMaterial k g)
    (ctrl : Fin v) (ordinal coin cursor : Nat)
    (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB : Int→Prop) (ownCode : ownsB (Bc-1))
    (childHeadB : child.headB=Bc)
    (sourceCursor : cursor=epochStart+(parentRow*arityChild+j)*2^exponent)
    (authored : code (child.tapeB (Bc-1))=saved)
    (receipt : TexActualRecursiveI4EndpointReceiptMaterial
      (texUnitSplitOriginalProgram S zero returned launch high unit) source coins returned read marked token first last
      permanentA stationaryB recordLeft epochStart price (parentRow*arityChild+j) exponent K SB Aj Bc
      child logical ctrl ordinal coin cursor latch ownsA ownsB) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let start:=texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch
    ∃ (paid : Nat)(finish : Configuration q a b)(virt : Fin v)(ord co cur : Nat)
      (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (out : TexActualVirtualRecordMaterial k g)(tree : ClockTree),
      let R:=run S finish
      let W (x : Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) x virt ord co cur lat
      0<paid ∧ finish.state=returned ∧ finish.headA=Aj ∧ finish.headB=Bc ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (W finish,rows) ∧
      finish.tapeB (Bc-1)=child.tapeB (Bc-1) ∧
      R 1=⟨peek,finish.tapeA,finish.tapeB,Aj,Bc-1⟩ ∧
      R 2=⟨resumeFor saved,finish.tapeA,finish.tapeB,Aj,Bc⟩ ∧
      code ((R 1).tapeB (R 1).headB)=saved ∧
      (∀ t≤2,texUnitOriginalRunWork (originalPaperPreDriver P) source coins (paid+t) start=
        some (W (R t),rows++texTwoTapeOriginalQuietReports R cur ord 0 t)) ∧
      (∀ t≤paid+2,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      TexActualVirtualExitMaterial source (2^exponent) cursor (Bc+Int.ofNat exponent) read marked
        child (R 2) logical out (rows++texTwoTapeOriginalQuietReports R cur ord 0 2) ∧
      cur=cursor+2^exponent ∧ ord=ordinal+2^exponent ∧
      TexActualRelativeChildTreeEvidenceMaterial P source coins read marked epochStart price exponent
        parentRow arityChild j paid tree finish rows ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=paid ∧
      ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*arityChild+j) tree ∧
      (∀ i≤4*2^exponent,stationaryB ((W (R 2)).work.tape (1,Bc+Int.ofNat exponent+Int.ofNat i))=
        stationaryB (start.work.tape (1,Bc+Int.ofNat exponent+Int.ofNat i))) ∧
      (0<exponent→∀ i≤4*2^exponent,recordLeft ((R 2).tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=decide (i=0)) ∧
      (exponent=0→∀ i≤4*2^exponent,recordLeft ((R 2).tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=
        recordLeft (child.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))) ∧
      (∀ t≤paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
        (∀ j,j<Aj ∨ Aj+Int.ofNat (K*2^exponent)≤j → z.work.tape (0,j)=start.work.tape (0,j)) ∧
        (∀ j,j<Bc ∨ Bc+Int.ofNat (SB*2^exponent)≤j → z.work.tape (1,j)=start.work.tape (1,j)) ∧
        (∀ j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j)))) ∧
      (∀ j,j<Aj ∨ Aj+Int.ofNat (K*2^exponent)≤j → (R 2).tapeA j=child.tapeA j) ∧
      (∀ j,j<Bc ∨ Bc+Int.ofNat (SB*2^exponent)≤j → (R 2).tapeB j=child.tapeB j) ∧
      (∀ j,permanentA ((W (R 2)).work.tape (0,j))=permanentA (start.work.tape (0,j))) ∧
      (∀ i<exponent,
        let y:=(R 2).tapeB (Bc+Int.ofNat i)
        let x:=child.tapeB (Bc+Int.ofNat i)
        (token y,first y,last y)=(token x,first x,last x)) ∧
      (exponent=0 → token ((R 2).tapeB Bc)=false ∧ paid=13) ∧
      (∀ t≤paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
        Aj≤z.work.header.heads 0 ∧ z.work.header.heads 0<Aj+Int.ofNat (K*2^exponent) ∧
        Bc≤z.work.header.heads 1 ∧ z.work.header.heads 1<Bc+Int.ofNat (SB*2^exponent)) := by
  intro P start
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,hPaid,hReturn,hA,hB,hActual,hExit,
    hCursor,hOrdinal,visits,_early,hHeader,permanent,hStation,hPositiveLeft,hUnitLeft,hUnit,hBegin,hStop,hCert⟩:=receipt
  let R:=run S finish
  let W (x : Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) x virt ord co cur lat
  have actual : texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (W finish,rows) := hActual
  have shortVisits : ∀ t≤paid,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1) ∧ Bc≤z.work.header.heads 1 := by
    intro t ht z rs hrun
    have h:=visits t ht z rs hrun
    exact ⟨h.1.1,h.1.2,h.2.2.2.1⟩
  have joined:=texActualNonrootResumeOfPaidWrappedChild S zero returned peek retAway peekAway
    code resumeFor saved nonroot retRow peekRow launch high unit source coins child finish Bc paid
    ctrl virt ordinal coin cursor ord co cur latch lat rows hReturn hB authored ownsA ownsB ownCode
    actual shortVisits
  obtain ⟨savedWhole,firstRow,secondRow,readback,lease,_finalJoin⟩:=joined
  have firstAt : R 1=⟨peek,finish.tapeA,finish.tapeB,Aj,Bc-1⟩ := by
    simpa only [hA,hB] using firstRow
  have secondAt : R 2=⟨resumeFor saved,finish.tapeA,finish.tapeB,Aj,Bc⟩ := by
    simpa only [hA,hB] using secondRow
  have caller : code (finish.tapeB (finish.headB-1))=saved := by
    rw [hB,savedWhole]
    exact authored
  have owned:=shortVisits paid (Nat.le_refl _) (W finish) rows actual
  have ownA : ownsA finish.headA := owned.1
  have ownB : ownsB finish.headB := owned.2.1
  have ownCaller : ownsB (finish.headB-1) := by rw [hB]; exact ownCode
  have quiet:=texOriginalNonrootTwoQuietCallerRows S zero returned peek retAway peekAway
    code resumeFor saved nonroot retRow peekRow launch high unit virt finish
    hReturn caller ownsA ownsB ownA ownB ownCaller source coins ord co cur lat
  have joins : ∀ t≤2,texUnitOriginalRunWork (originalPaperPreDriver P) source coins (paid+t) start=
      some (W (R t),rows++texTwoTapeOriginalQuietReports R cur ord 0 t) := by
    intro t ht
    have quietWork : texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (W finish)=
        some (W (R t),texTwoTapeOriginalQuietReports R cur ord 0 t) := quiet.2.2.2.2 t ht
    exact texUnitOriginalRunWorkJoin (originalPaperPreDriver P) source coins paid t start (W finish) (W (R t))
      rows (texTwoTapeOriginalQuietReports R cur ord 0 t) actual quietWork
  have allOwn : ∀ t≤paid+2,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1) := by
    intro t ht z rs hrun
    by_cases inside : t≤paid
    · have h:=shortVisits t inside z rs hrun
      exact ⟨h.1,h.2.1⟩
    · let dt:=t-paid
      have small : dt≤2 := by dsimp [dt]; omega
      have date : paid+dt=t := by dsimp [dt]; omega
      have seen:=joins dt small
      rw [date] at seen
      have eq : W (R dt)=z := congrArg Prod.fst (Option.some.inj (seen.symm.trans hrun))
      rw [←eq]
      exact lease dt small
  have echo : (R 2).tapeB=finish.tapeB := by rw [secondAt]
  have noEvents:=texActualQuietWorkNoVirtualEvents (k:=k) (g:=g) R cur ord 0 2
  have expandedExit:=texActualVirtualExitAppendQuiet source (2^exponent) cursor (Bc+Int.ofNat exponent)
    read marked child finish (R 2) logical out rows (texTwoTapeOriginalQuietReports R cur ord 0 2) hExit echo noEvents
  have evidence : TexActualRelativeChildTreeEvidenceMaterial P source coins read marked epochStart price exponent
      parentRow arityChild j paid tree finish rows := by
    refine ⟨child,ctrl,virt,ordinal,coin,cursor,ord,co,cur,latch,lat,logical,out,
      sourceCursor,actual,?_,hCursor,hOrdinal,hBegin,hStop,hCert⟩
    rw [childHeadB]
    exact hExit
  have rectangle : ∀ t<paid,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      Aj≤z.work.header.heads 0 ∧ z.work.header.heads 0<Aj+Int.ofNat (K*2^exponent) ∧
      Bc≤z.work.header.heads 1 ∧ z.work.header.heads 1<Bc+Int.ofNat (SB*2^exponent) := by
    intro t ht z rs run
    exact (visits t ht.le z rs run).2
  have rawPrefix:=texConcreteActualRunRectangleEveryPrefixMaterial (originalPaperPreDriver P) source coins
    Aj (Aj+Int.ofNat (K*2^exponent)) Bc (Bc+Int.ofNat (SB*2^exponent)) paid start rectangle
  have allFields : ∀ t≤paid,∀ z rs,
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      (∀ j,j<Aj ∨ Aj+Int.ofNat (K*2^exponent)≤j → z.work.tape (0,j)=start.work.tape (0,j)) ∧
      (∀ j,j<Bc ∨ Bc+Int.ofNat (SB*2^exponent)≤j → z.work.tape (1,j)=start.work.tape (1,j)) ∧
      (∀ j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j))) := by
    intro t ht z rs run
    have raw:=rawPrefix t ht z rs run
    exact ⟨raw.1,raw.2,permanent t ht z rs run⟩
  have rawEnd:=allFields paid (Nat.le_refl _) (W finish) rows actual
  have echoA : (R 2).tapeA=finish.tapeA := by rw [secondAt]
  have finalExteriorA : ∀ j,j<Aj ∨ Aj+Int.ofNat (K*2^exponent)≤j → (R 2).tapeA j=child.tapeA j := by
    intro j outside
    have raw:=rawEnd.1 j outside
    have proj:=congrArg (fun w : Option (TexTwoTapeOriginalWord a b)=>
      match w with | some (.inl x)=>some x | _=>none) raw
    change some (finish.tapeA j)=some (child.tapeA j) at proj
    rw [echoA]
    exact Option.some.inj proj
  have finalExteriorB : ∀ j,j<Bc ∨ Bc+Int.ofNat (SB*2^exponent)≤j → (R 2).tapeB j=child.tapeB j := by
    intro j outside
    have raw:=rawEnd.2.1 j outside
    have proj:=congrArg (fun w : Option (TexTwoTapeOriginalWord a b)=>
      match w with | some (.inr x)=>some x | _=>none) raw
    change some (finish.tapeB j)=some (child.tapeB j) at proj
    rw [echo]
    exact Option.some.inj proj
  have finalPermanent : ∀ j,permanentA ((W (R 2)).work.tape (0,j))=permanentA (start.work.tape (0,j)) := by
    intro j
    have h:=rawEnd.2.2 j
    change permanentA (some (.inl ((R 2).tapeA j)))=permanentA (some (.inl (child.tapeA j)))
    rw [echoA]
    exact h
  refine ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,hPaid,hReturn,hA,hB,actual,savedWhole,
    firstAt,secondAt,readback,joins,allOwn,expandedExit,hCursor,hOrdinal,evidence,hBegin,hStop,hCert,?_,?_,?_,allFields,finalExteriorA,finalExteriorB,finalPermanent,?_,?_,?_⟩
  · intro i hi
    change stationaryB (some (.inr ((R 2).tapeB (Bc+Int.ofNat exponent+Int.ofNat i))))=
      stationaryB (some (.inr (child.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))))
    rw [echo]
    exact hStation i hi
  · intro positive i hi
    rw [echo]
    exact hPositiveLeft positive i hi
  · intro zeroScale i hi
    rw [echo]
    exact hUnitLeft zeroScale i hi

  · intro i hi
    rw [echo]
    have h:=hHeader paid (Nat.le_refl _) (W finish) rows actual i hi
    change some (token (finish.tapeB (Bc+Int.ofNat i)),first (finish.tapeB (Bc+Int.ofNat i)),
      last (finish.tapeB (Bc+Int.ofNat i)))=
      some (token (child.tapeB (Bc+Int.ofNat i)),first (child.tapeB (Bc+Int.ofNat i)),
        last (child.tapeB (Bc+Int.ofNat i))) at h
    exact Option.some.inj h
  · intro zeroScale
    rw [echo]
    exact hUnit zeroScale

  · intro t ht z rs actualPrefix
    exact (visits t ht z rs actualPrefix).2

end TwoTapes.Physical.Preparation
