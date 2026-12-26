module
public import WindowTexActualRecursiveI4ExplicitDataMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Literal original I4 endpoint contract, now with the actual
current explicit virtual exit/events and actual cursor/ordinal
clocks. Stationary B is required at the returned endpoint, not at
every transient tick of an active reauthor; recordLeft is canonical
for a positive parent and unchanged for a unit. All original
all-prefix active header/permanent A/rectangle/firstness fields
and relative actual tree are retained. This is the exact original
3fe6fc4e endpoint clauses on the current actual carrier, not a
weakened statement or a historical ABI alias. -/
def TexActualRecursiveI4EndpointReceiptMaterial
    {q u v a b k g:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (returned:Fin q)(read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (token first last:Fin b→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB)(recordLeft:Fin b→Bool)
    (epochStart price row s K S:Nat)(A1 Bp:Int)
    (c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin v)(ordinal coin cursor:Nat)(latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop):Prop:=
  let State:=TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
    (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g))
  let Report:=TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)
  let wrapAt:=fun (cfg:Configuration q a b)(virtual:Fin v)(ord co cur:Nat)
    (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))=>
    (⟨texTwoTapeOriginalConfig cfg (.working (.inl (cfg.state,virtual))) ord co,cur,lat⟩:State)
  let start:=wrapAt c ctrl ordinal coin cursor latch
  let D0:=Bp+Int.ofNat s
  let L:=2^s
  let headerObserve:=fun w:Option (TexTwoTapeOriginalWord a b)=>match w with
    | some (.inr y)=>some (token y,first y,last y)
    | _=>none
  ∃ (paid:Nat)(finish:Configuration q a b)(virt:Fin v)(ord co cur:Nat)
    (lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))(rows:List Report)(out:TexActualVirtualRecordMaterial k g)(tree:ClockTree),
    0<paid∧finish.state=returned∧finish.headA=A1∧finish.headB=Bp∧
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (wrapAt finish virt ord co cur lat,rows)∧
    TexActualVirtualExitMaterial source L cursor D0 read marked c finish logical out rows∧
    cur=cursor+L∧ord=ordinal+L∧
    (∀t≤paid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      (ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))∧
      A1≤z.work.header.heads 0∧z.work.header.heads 0<A1+Int.ofNat (K*L)∧
      Bp≤z.work.header.heads 1∧z.work.header.heads 1<Bp+Int.ofNat (S*L))∧
    (∀t<paid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      ¬TexActualWrappedFrameAtReturned returned A1 Bp z)∧
    (∀t≤paid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      ∀i<s,headerObserve (z.work.tape (1,Bp+Int.ofNat i))=headerObserve (start.work.tape (1,Bp+Int.ofNat i)))∧
    (∀t≤paid,∀z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
      ∀j,permanentA (z.work.tape (0,j))=permanentA (start.work.tape (0,j)))∧
    (∀i≤4*L,stationaryB ((wrapAt finish virt ord co cur lat).work.tape (1,D0+Int.ofNat i))=
      stationaryB (start.work.tape (1,D0+Int.ofNat i)))∧
    (0<s→∀i≤4*L,recordLeft (finish.tapeB (D0+Int.ofNat i))=decide (i=0))∧
    (s=0→∀i≤4*L,recordLeft (finish.tapeB (D0+Int.ofNat i))=recordLeft (c.tapeB (D0+Int.ofNat i)))∧
    (s=0→token (finish.tapeB Bp)=false∧paid=13)∧
    texActualTreeBegin tree=0∧texActualTreeStop tree=paid∧
    ClockTree.TexActualExponentCertificate source epochStart price s row tree

/-- Literal current strict caller adapter. The real endpoint fields
stay in the distinguished carrier; only the old stronger prefix
observer unused by strict callers is instantiated with constant
Unit. The selected finish, same Work, logical exit, all physical
visits and tree are passed unchanged. -/
theorem texActualEndpointReceiptForStrictCallerMaterial
    {q u v a b k g:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (returned:Fin q)(read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (token first last:Fin b→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB)(recordLeft:Fin b→Bool)
    (epochStart price row s K S:Nat)(A1 Bp:Int)
    (c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin v)(ordinal coin cursor:Nat)(latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop)
    (actual:TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price row s K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB):
    TexActualRecursiveI4ReceiptMaterial P source coins returned read marked token first last permanentA
      (fun (_:Option (TexTwoTapeOriginalWord a b))=>())
      epochStart price row s K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB := by
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,paidPos,mode,headA,headB,work,exit,curAt,ordAt,visits,firstness,header,Akeep,
    _stationaryEnd,_positiveLeft,_unitLeft,unit,beginAt,stopAt,cert⟩:=actual
  exact ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,paidPos,mode,headA,headB,work,exit,curAt,ordAt,visits,firstness,header,Akeep,
    (fun _ _ _ _ _ _ _=>rfl),unit,beginAt,stopAt,cert⟩

/-- The actual unit0 proof has stronger all-prefix joint B custody.
Project its chosen endpoint and recordLeft, not another execution.
This recovers precisely the original unit endpoint ABI from the
already constructed real 13-tick current unit receipt. -/
theorem texActualJointPrefixReceiptToUnitEndpointMaterial
    {q u v a b k g:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (returned:Fin q)(read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (token first last:Fin b→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB)(recordLeft:Fin b→Bool)
    (epochStart price row K S:Nat)(A1 Bp:Int)
    (c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin v)(ordinal coin cursor:Nat)(latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop)
    (actual:TexActualRecursiveI4ReceiptMaterial P source coins returned read marked token first last permanentA
      (fun w=>(stationaryB w,match w with | some (.inr y)=>some (recordLeft y) | _=>none))
      epochStart price row 0 K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB):
    TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price row 0 K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB := by
  obtain ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,paidPos,mode,headA,headB,work,exit,curAt,ordAt,visits,firstness,header,Akeep,
    Bkeep,unit,beginAt,stopAt,cert⟩:=actual
  refine ⟨paid,finish,virt,ord,co,cur,lat,rows,out,tree,paidPos,mode,headA,headB,work,exit,curAt,ordAt,visits,firstness,header,Akeep,
    ?_,?_,?_,unit,beginAt,stopAt,cert⟩
  · intro i hi
    have held:=Bkeep paid (Nat.le_refl _) _ _ work i hi
    exact congrArg Prod.fst held
  · intro impossible
    exact False.elim (Nat.lt_irrefl 0 impossible)
  · intro _ i hi
    have held:=Bkeep paid (Nat.le_refl _) _ _ work i hi
    have left:=congrArg Prod.snd held
    change (some (recordLeft (finish.tapeB (Bp+Int.ofNat 0+Int.ofNat i))) : Option Bool)=
      some (recordLeft (c.tapeB (Bp+Int.ofNat 0+Int.ofNat i))) at left
    exact Option.some.inj left

end TwoTapes.Physical.Preparation
