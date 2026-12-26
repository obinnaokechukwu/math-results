module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def TexRepaintRowCustody {a b q : Nat} {Obs : Type}
    (observe : Fin a→Obs) (T : Table q a b) : Prop :=
  ∀ q x y,observe (T q x y).writeA=observe x ∧ (T q x y).writeB=y

theorem texRepaintRunAllPrefixCustody {q a b : Nat} {Obs : Type}
    (observe : Fin a→Obs) (T : Table q a b)
    (safe : TexRepaintRowCustody observe T) (c : Configuration q a b) :
    ∀ t, (∀ z,observe ((run T c t).tapeA z)=observe (c.tapeA z)) ∧
      (run T c t).tapeB=c.tapeB := by
  intro t
  induction t with
  | zero => exact ⟨fun _=>rfl,rfl⟩
  | succ t ih =>
    let x := run T c t
    have row := safe x.state (x.tapeA x.headA) (x.tapeB x.headB)
    constructor
    · intro z
      change observe (overwrite x.tapeA x.headA (T x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeA z)=_
      by_cases hit : z=x.headA
      · rw [hit,overwrite,ite_eq_left rfl,row.1]
        exact ih.1 _
      · rw [overwrite,ite_eq_right hit]
        exact ih.1 _
    · change overwrite x.tapeB x.headB (T x.state (x.tapeA x.headA) (x.tapeB x.headB)).writeB=c.tapeB
      rw [row.2]
      funext z
      by_cases hit : z=x.headB
      · rw [hit,overwrite,ite_eq_left rfl]
        exact congrFun ih.2 _
      · rw [overwrite,ite_eq_right hit]
        exact congrFun ih.2 _

end TwoTapes.Physical.Preparation
