module
public import WindowTexActualEpochIncomingCohortTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texEpochActualCohortGenericReplayMaterial {a b : Nat}
    (T : Table 5 a b) (raw : Table 2 a b) (live done : Fin 5)
    (rows : ∀ x y,let u:=raw 0 x y
      T live x y=⟨if u.state=0 then live else done,u.writeA,u.writeB,u.moveA,u.moveB⟩)
    (c : Configuration 2 a b) (paid : Nat)
    (early : ∀ t<paid,(run raw c t).state=0) :
    ∀ t≤paid,run T (texEpochCohortEmbed c live done) t=
      texEpochCohortEmbed (run raw c t) live done := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have before : t<paid := by omega
    change step T (run T (texEpochCohortEmbed c live done) t)=_
    rw [ih before.le]
    let x:=run raw c t
    have mode : x.state=0 := early t before
    change step T (texEpochCohortEmbed x live done)=texEpochCohortEmbed (step raw x) live done
    unfold step texEpochCohortEmbed
    dsimp only
    rw [mode,ite_eq_left rfl,rows]

end TwoTapes.Physical.Preparation
