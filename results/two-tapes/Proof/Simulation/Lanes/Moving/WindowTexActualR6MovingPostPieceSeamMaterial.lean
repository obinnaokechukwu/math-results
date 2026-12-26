module
public import WindowTexActualR6MovingPostPieceChainMaterial
public import WindowTexActualR6MovingPostSeamModesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact conversion from actual local measured terminal exclusion
to the genuine installed bank's producing-row exclusion. -/
def texActualR6PostPieceOfFirstnessMaterial {q a b k : Nat}
    (W : TexActualR6CoreWidthsMaterial)
    (width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k)
    (C : TexActualR6MovingPostBanksMaterial k a b) (id : Fin 9)
    (seed : Configuration (texActualR6PostBankDescriptorMaterial (q:=q) W width C id).n a b)
    (paid : Nat)
    (early : let B:=texActualR6PostBankDescriptorMaterial (q:=q) W width C id
      ∀ t<paid,let i:=(run B.bank seed t).state
        match id.val with
        | 0=>i.val≠48
        | 1=>i.val≠5
        | 2=>i.val≠1
        | 3=>i.val≠15
        | 4=>i.val≠9
        | 5=>i.val+2≠B.n ∧ i.val+1≠B.n
        | 6=>i.val≠15 ∧ i.val≠19
        | 7=>i.val≠5
        | _=>i.val≠1) :
    TexActualR6PostMeasuredPieceMaterial (q:=q) W width C :=
  ⟨id,seed,paid,by
    intro bank t ht
    exact (texActualR6MovingPostExitNoneMaterial W width C id (run bank.bank seed t).state).2 (early t ht)⟩

/-- Physical equality at a concrete measured bank seam, with exact
producing-row finite mode equality and preserved physical fields.
The head/symbol data are those of the reached local run, not an
independently selected next chart. -/
theorem texActualR6PostPieceSeamMaterial {q a b k Q : Nat}
    {W : TexActualR6CoreWidthsMaterial}
    {width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C : TexActualR6MovingPostBanksMaterial k a b}
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (p next : TexActualR6PostMeasuredPieceMaterial (q:=q) W width C)
    (mode : let bank:=texActualR6PostBankDescriptorMaterial (q:=q) W width C p.id
      texActualR6PostOutputModeMaterial W width C p.id (run bank.bank p.seed p.paid).state=
      texActualR6PostOutputModeMaterial W width C next.id next.seed.state)
    (fields : let bank:=texActualR6PostBankDescriptorMaterial (q:=q) W width C p.id
      let out:=run bank.bank p.seed p.paid
      out.tapeA=next.seed.tapeA∧out.tapeB=next.seed.tapeB∧out.headA=next.seed.headA∧out.headB=next.seed.headB) :
    texActualR6PostPieceEndMaterial lift p=texActualR6PostPieceStartMaterial lift next := by
  let bank:=texActualR6PostBankDescriptorMaterial (q:=q) W width C p.id
  let out:=run bank.bank p.seed p.paid
  change (⟨lift (texActualR6PostOutputModeMaterial W width C p.id out.state),out.tapeA,out.tapeB,out.headA,out.headB⟩ : Configuration Q a b)=
    ⟨lift (texActualR6PostOutputModeMaterial W width C next.id next.seed.state),next.seed.tapeA,next.seed.tapeB,next.seed.headA,next.seed.headB⟩
  rw [mode,fields.1,fields.2.1,fields.2.2.1,fields.2.2.2]

/-- Prefix the actual chronological chain after a proven physical
producing-mode seam. No paid transition is added at the seam. -/
theorem texActualR6PostPieceChainConsSeamMaterial {q a b k Q : Nat}
    {W : TexActualR6CoreWidthsMaterial}
    {width : W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C : TexActualR6MovingPostBanksMaterial k a b}
    (lift : Fin (q+texActualR6CoreExtraMaterial W)→Fin Q)
    (p next : TexActualR6PostMeasuredPieceMaterial (q:=q) W width C)
    (ps : List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C))
    (finish : Configuration Q a b)
    (seam : texActualR6PostPieceEndMaterial lift p=texActualR6PostPieceStartMaterial lift next)
    (tail : TexActualR6PostPieceChainMaterial lift (next::ps) (texActualR6PostPieceStartMaterial lift next) finish) :
    TexActualR6PostPieceChainMaterial lift (p::next::ps) (texActualR6PostPieceStartMaterial lift p) finish := by
  rw [←seam] at tail
  exact TexActualR6PostPieceChainMaterial.cons p (next::ps) finish tail

end TwoTapes.Physical.Preparation
