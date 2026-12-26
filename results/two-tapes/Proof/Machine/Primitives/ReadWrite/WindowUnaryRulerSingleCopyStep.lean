module

public import WindowUnaryRulerSingleCopyCore
import WindowUnaryRulerSingleCopyRows

public section

namespace TwoTapes.Physical.Preparation

/-- The next actual copy write seen from an already measured prefix.
The unvisited destination cell is still its original word even
when its guide bits were arbitrarily dirty. -/
theorem rulerSingleCopyStepFrame {a b p : Nat} (D : RulerDoubleCodec a b p)
    (m t : Nat) (c x : Configuration 2 a b)
    (source : rulerSourceCertified D m c) (ht : t<m)
    (prior : RulerSingleCopyFrame D m t c x) :
    RulerSingleCopyFrame D m (t+1) c (step (rulerSingleCopyTable D) x) := by
  let A := c.headA+Int.ofNat t
  let B := c.headB+Int.ofNat t
  let mark := D.putB (c.tapeB B) (decide (t=0)) (decide (t+1=m))
  have cap : min t (m-1)=t := Nat.min_eq_left (by omega)
  have atA : x.headA=A := by
    have old := prior.atA
    rw [cap] at old
    exact old
  have atB : x.headB=B := by
    have old := prior.atB
    rw [cap] at old
    exact old
  have live : x.state=0 := by
    have old := prior.mode
    rw [ite_eq_right (Nat.ne_of_lt ht)] at old
    exact old
  have aLow : D.lowA (x.tapeA x.headA)=decide (t=0) := by
    rw [prior.heldA,atA]
    exact source.1 t ht
  have aHigh : D.highA (x.tapeA x.headA)=decide (t+1=m) := by
    rw [prior.heldA,atA]
    exact source.2 t ht
  have useful (i j : Nat) (same : c.headB+Int.ofNat i=c.headB+Int.ofNat j) : i=j :=
    Int.ofNat_inj.mp (Int.add_left_cancel same)
  have fresh : x.tapeB B=c.tapeB B := by
    apply prior.exterior B
    intro i hi bad
    have same : t=i := useful t i bad
    omega
  have writtenNow : x.tapeB x.headB=c.tapeB B := by rw [atB]; exact fresh
  have row := rulerSingleCopyReadRow D x.state (x.tapeA x.headA) (x.tapeB x.headB) t m live aLow aHigh
  rw [writtenNow] at row
  have hold {n : Nat} (w : Int → Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext k
    by_cases eq : k=z <;> simp [overwrite,eq]
  have atAfterA := rulerSingleCopyMove c.headA t m ht
  have atAfterB := rulerSingleCopyMove c.headB t m ht
  have image : step (rulerSingleCopyTable D) x=
      ⟨(if t+1=m then 1 else 0),x.tapeA,overwrite x.tapeB B mark,
        c.headA+Int.ofNat (min (t+1) (m-1)),c.headB+Int.ofNat (min (t+1) (m-1))⟩ := by
    unfold step
    dsimp only
    rw [writtenNow,row]
    change (⟨(if t+1=m then 1 else 0),overwrite x.tapeA x.headA (x.tapeA x.headA),
      overwrite x.tapeB x.headB mark,x.headA+(if t+1=m then Motion.stay else .right).delta,
      x.headB+(if t+1=m then Motion.stay else .right).delta⟩ : Configuration 2 a b)=_
    rw [hold,atA,atB]
    change (⟨(if t+1=m then 1 else 0),x.tapeA,overwrite x.tapeB B mark,
      c.headA+Int.ofNat t+(if t+1=m then Motion.stay else .right).delta,
      c.headB+Int.ofNat t+(if t+1=m then Motion.stay else .right).delta⟩ : Configuration 2 a b)=_
    rw [atAfterA,atAfterB]
  rw [image]
  refine ⟨rfl,rfl,rfl,prior.heldA,?_,?_⟩
  · intro i hi
    by_cases newest : i=t
    · subst i
      change overwrite x.tapeB B mark B=mark
      exact ite_eq_left rfl
    · have old : i<t := by omega
      have elsewhere : c.headB+Int.ofNat i≠B := fun eq => newest (useful i t eq)
      change overwrite x.tapeB B mark (c.headB+Int.ofNat i)=_
      rw [show overwrite x.tapeB B mark (c.headB+Int.ofNat i)=x.tapeB (c.headB+Int.ofNat i) from ite_eq_right elsewhere]
      exact prior.written i old
  · intro z avoided
    have elsewhere : z≠B := avoided t (Nat.lt_succ_self t)
    change overwrite x.tapeB B mark z=c.tapeB z
    rw [show overwrite x.tapeB B mark z=x.tapeB z from ite_eq_right elsewhere]
    exact prior.exterior z (fun i hi => avoided i (by omega))

end TwoTapes.Physical.Preparation
