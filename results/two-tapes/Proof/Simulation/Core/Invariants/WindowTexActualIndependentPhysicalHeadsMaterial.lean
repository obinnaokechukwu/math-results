module
public import WindowTexRefinedActualExpandedPlacementBIndependent

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Same-state/A/head projection even when the actual B words change:
the original raw control is genuinely B-independent, and the supplied
per-row projection is a consequence of the concrete guided writer.
No equality of raw B contents is asserted. -/
theorem texActualIndependentPhysicalHeadsMaterial {q a b d : Nat}
    (raw : Table q a b) (actual : Table q a d) (read : Fin d→Fin b)
    (c : Configuration q a d)
    (rows : ∀ mode x y, let n:=actual mode x y; let o:=raw mode x (read y)
      n.state=o.state ∧ n.writeA=o.writeA ∧ n.moveA=o.moveA ∧ n.moveB=o.moveB)
    (independent : TexRefinedPlacementBIndependent raw) :
    let R:=run actual c
    let old:=run raw (⟨c.state,c.tapeA,fun z=>read (c.tapeB z),c.headA,c.headB⟩ : Configuration q a b)
    ∀ t,(R t).state=(old t).state ∧ (R t).tapeA=(old t).tapeA ∧
      (R t).headA=(old t).headA ∧ (R t).headB=(old t).headB := by
  intro R old t
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    let x:=R t
    let y:=old t
    obtain ⟨mode,tapeA,headA,headB⟩:=ih
    let nr:=actual x.state (x.tapeA x.headA) (x.tapeB x.headB)
    let old1:=raw x.state (x.tapeA x.headA) (read (x.tapeB x.headB))
    let old2:=raw y.state (y.tapeA y.headA) (y.tapeB y.headB)
    have a : nr.state=old1.state ∧ nr.writeA=old1.writeA ∧ nr.moveA=old1.moveA ∧ nr.moveB=old1.moveB :=
      rows x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have proj := independent x.state (x.tapeA x.headA) (read (x.tapeB x.headB)) (y.tapeB y.headB)
    have target : raw x.state (x.tapeA x.headA) (y.tapeB y.headB)=old2 := by
      change raw x.state (x.tapeA x.headA) (y.tapeB y.headB)=raw y.state (y.tapeA y.headA) (y.tapeB y.headB)
      rw [mode,tapeA,headA]
    rw [target] at proj
    have b : old1.state=old2.state ∧ old1.writeA=old2.writeA ∧ old1.moveA=old2.moveA ∧ old1.moveB=old2.moveB := proj
    have st := a.1.trans b.1
    have wr := a.2.1.trans b.2.1
    have ma := a.2.2.1.trans b.2.2.1
    have mb := a.2.2.2.trans b.2.2.2
    change nr.state=old2.state ∧
      overwrite x.tapeA x.headA nr.writeA=overwrite y.tapeA y.headA old2.writeA ∧
      x.headA+nr.moveA.delta=y.headA+old2.moveA.delta ∧
      x.headB+nr.moveB.delta=y.headB+old2.moveB.delta
    rw [st,wr,ma,mb,tapeA,headA,headB]
    exact ⟨rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
