module
public import WindowTexActualR6MovingFitShiftSeamMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact measured physical guarded retag, with no trailing Work
type in the context. These are the same verified physical induction
rows used by the native Work join. An existing local measured cut
supplies the actual live prefix; state/tapes/heads at t=0 are the
same attained configuration. -/
theorem texActualGuardedMeasuredRetagPhysicalReplayMaterial {n Q a b:Nat}
    (localTable:Table n a b) (S:Table Q a b) (mode output:Fin n→Fin Q)
    (live:Fin n→Prop) (c:Configuration n a b) (paid:Nat)
    (rows:∀i,live i→∀x y,let row:=localTable i x y
      S (mode i) x y=⟨output row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (before:∀t<paid,live (run localTable c t).state ∧ output (run localTable c t).state=mode (run localTable c t).state) :
    let seed:=texActualMovingRetagCfgMaterial output c
    ∀t≤paid,run S seed t=texActualMovingRetagCfgMaterial output (run localTable c t) :=by
  intro seed t
  induction t with
  | zero=>intro _; rfl
  | succ t ih=>
    intro ht
    have early:t<paid:=ht
    have previous:=ih early.le
    change step S (run S seed t)=texActualMovingRetagCfgMaterial output (step localTable (run localTable c t))
    rw [previous]
    let d:=run localTable c t
    change step S (texActualMovingRetagCfgMaterial output d)=texActualMovingRetagCfgMaterial output (step localTable d)
    obtain ⟨liveNow,stateEq⟩:=before t early
    have row:=rows d.state liveNow (d.tapeA d.headA) (d.tapeB d.headB)
    unfold texActualMovingRetagCfgMaterial step
    dsimp only
    rw [stateEq,row]

end TwoTapes.Physical.Preparation
