module
public import WindowTexActualR6MovingPostPieceChainMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact same paid local pieces compose their raw observers and
the absence of an early original returned mode. Observer retention
is not inferred from the final tapes or logical values. -/
theorem texActualMovingPostChainObserverRunMaterial {q a b k Q:Nat}{U V:Type}
    {W:TexActualR6CoreWidthsMaterial}
    {width:W.movingWrite=112+texActualR6MovingPostWritebackCountMaterial k}
    {C:TexActualR6MovingPostBanksMaterial k a b}
    (lift:Fin (q+texActualR6CoreExtraMaterial W) → Fin Q)
    (S:Table Q a b) (returned:Fin Q)
    (Aobs:Fin a → U) (Bobs:Fin b → V)
    (localRun:∀ p:TexActualR6PostMeasuredPieceMaterial (q:=q) W width C,
      run S (texActualR6PostPieceStartMaterial lift p) p.paid=texActualR6PostPieceEndMaterial lift p ∧
      ∀ t<p.paid,(run S (texActualR6PostPieceStartMaterial lift p) t).state≠returned)
    (ps:List (TexActualR6PostMeasuredPieceMaterial (q:=q) W width C)) (c d:Configuration Q a b)
    (chain:TexActualR6PostPieceChainMaterial lift ps c d)
    (localFields:∀ p∈ps,∀ t≤p.paid,
      (∀ z,Aobs ((run S (texActualR6PostPieceStartMaterial lift p) t).tapeA z)=Aobs ((texActualR6PostPieceStartMaterial lift p).tapeA z))∧
      (∀ z,Bobs ((run S (texActualR6PostPieceStartMaterial lift p) t).tapeB z)=Bobs ((texActualR6PostPieceStartMaterial lift p).tapeB z))) :
    (∀ t<texActualR6PostPieceSumMaterial ps,(run S c t).state≠returned) ∧
    ∀ t≤texActualR6PostPieceSumMaterial ps,(∀ z,Aobs ((run S c t).tapeA z)=Aobs (c.tapeA z))∧
      (∀ z,Bobs ((run S c t).tapeB z)=Bobs (c.tapeB z)) := by
  induction chain with
  | nil c =>
    refine ⟨?_,?_⟩
    · intro t ht
      change t<0 at ht
      omega
    · intro t ht
      have eq:t=0:=Nat.eq_zero_of_le_zero ht
      subst t
      exact ⟨fun _=>rfl,fun _=>rfl⟩
  | cons p ps c tail ih =>
    have first:=localRun p
    have here:=localFields p (List.mem_cons_self)
    have next:=ih (fun x hx=>localFields x (List.mem_cons_of_mem p hx))
    constructor
    · intro t ht
      change t<p.paid+texActualR6PostPieceSumMaterial ps at ht
      by_cases before:t<p.paid
      · exact first.2 t before
      · have add:p.paid+(t-p.paid)=t:=by omega
        have cut:t-p.paid<texActualR6PostPieceSumMaterial ps:=by omega
        rw [←add,texActualMovingRunAddMaterial,first.1]
        exact next.1 _ cut
    · intro t ht
      by_cases before:t≤p.paid
      · exact here t before
      · change t≤p.paid+texActualR6PostPieceSumMaterial ps at ht
        have add:p.paid+(t-p.paid)=t:=by omega
        have cut:t-p.paid≤texActualR6PostPieceSumMaterial ps:=by omega
        have endFields:=here p.paid le_rfl
        rw [first.1] at endFields
        rw [←add,texActualMovingRunAddMaterial,first.1]
        exact ⟨fun z=>((next.2 _ cut).1 z).trans (endFields.1 z),
          fun z=>((next.2 _ cut).2 z).trans (endFields.2 z)⟩

end TwoTapes.Physical.Preparation
