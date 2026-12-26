module

public import WindowUnaryHalfCore
import WindowUnaryLiteralHalfRows

public section

namespace TwoTapes.Physical.Preparation

/-- Confirm the genuine first token after moving exactly s−1 cells.
The final one-tick control reads this already certified marker
instead of moving to a sentinel or erasing the source header. -/
theorem actualUnaryHalfBack {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (s : Nat) (saw : Bool) (B : Int)
    (x : Configuration 9 a b) (positive : 0<s)
    (mode : x.state=unaryHalfRewindMode saw)
    (start : x.headB=unaryCountAddress B (s-1))
    (head : unaryCountHeader U x.tapeB B s)
    (ownsA ownsB : Int → Prop)
    (anchor : ownsA x.headA)
    (read : ∀ i : Nat, i<s → ownsB (unaryCountAddress B i)) :
    ∀ t : Nat, t≤s →
      let y := run (unaryHalfTable U) x t
      y=⟨(if t=s then unaryHalfDoneMode saw else unaryHalfRewindMode saw),
         x.tapeA,x.tapeB,x.headA,unaryCountAddress B (s-1-t)⟩ ∧
      ownsA y.headA ∧ ownsB y.headB := by
  intro t cap y
  let T := unaryHalfTable U
  let r := run T x
  have zero : unaryCountAddress B 0=B := by
    change B+Int.ofNat 0=B
    rw [show Int.ofNat 0=0 from rfl,Int.add_zero]
  have offsetNext (i : Nat) : unaryCountAddress B (i+1)=unaryCountAddress B i+1 := by
    unfold unaryCountAddress
    rw [show Int.ofNat (i+1)=Int.ofNat i+1 from Int.natCast_add i 1]
    exact (Int.add_assoc _ _ _).symm
  have hold {n : Nat} (w : Int → Fin n) (p : Int) : overwrite w p (w p)=w := by
    funext z
    by_cases here : z=p
    · subst z; simp [overwrite]
    · simp [overwrite,here]
  have position (j : Nat) (within : j≤s) :
      r j=⟨(if j=s then unaryHalfDoneMode saw else unaryHalfRewindMode saw),
         x.tapeA,x.tapeB,x.headA,unaryCountAddress B (s-1-j)⟩ := by
    induction j with
    | zero =>
      change x=_
      rw [ite_eq_right (show (0:Nat)≠s by omega),Nat.sub_zero,← mode,← start]
    | succ i ih =>
      have can : i<s := by omega
      let index := s-1-i
      let p := unaryCountAddress B index
      let q : Configuration 9 a b := ⟨unaryHalfRewindMode saw,x.tapeA,x.tapeB,x.headA,p⟩
      have prior : r i=q := by
        have before := ih (by omega)
        rw [ite_eq_right (Nat.ne_of_lt can)] at before
        exact before
      have inRange : index<s := by dsimp only [index]; omega
      obtain ⟨token,first,_⟩ := head index inRange
      have same : (index=0) ↔ (i+1=s) := by dsimp only [index]; omega
      let newMode := if i+1=s then unaryHalfDoneMode saw else unaryHalfRewindMode saw
      let movement := if i+1=s then Motion.stay else Motion.left
      have row : T q.state (q.tapeA q.headA) (q.tapeB q.headB)=
          ⟨newMode,q.tapeA q.headA,q.tapeB q.headB,.stay,movement⟩ := by
        change unaryHalfTable U (unaryHalfRewindMode saw) (x.tapeA x.headA) (x.tapeB p)=_
        rw [literalHalfRewindRow U saw _ _ token]
        change (if U.first (U.keepB (x.tapeB p))=true then _ else _)=_
        have current : U.first (U.keepB (x.tapeB p))=decide (i+1=s) := by
          exact first.trans (by simp only [same])
        rw [current]
        by_cases done : i+1=s
        · simp [done,newMode,movement]; exact ⟨rfl,rfl⟩
        · simp [done,newMode,movement]; exact ⟨rfl,rfl⟩
      have land : q.headB+movement.delta=unaryCountAddress B (s-1-(i+1)) := by
        change unaryCountAddress B index+movement.delta=_
        by_cases done : i+1=s
        · have noMove : movement=Motion.stay := ite_eq_left done
          have remain0 : s-1-(i+1)=index := by dsimp only [index]; omega
          rw [noMove,show Motion.stay.delta=0 from rfl,Int.add_zero,remain0]
        · have backward : movement=Motion.left := ite_eq_right done
          have n : index=(s-1-(i+1))+1 := by dsimp only [index]; omega
          rw [backward,show Motion.left.delta=(-1) from rfl,n,offsetNext]
          omega
      change step T (r i)=_
      rw [prior]
      unfold step
      dsimp only
      rw [row]
      change (⟨newMode,overwrite q.tapeA q.headA (q.tapeA q.headA),
        overwrite q.tapeB q.headB (q.tapeB q.headB),
        q.headA+Motion.stay.delta,q.headB+movement.delta⟩ : Configuration 9 a b)=_
      rw [hold,hold,land,show Motion.stay.delta=0 from rfl,Int.add_zero]
  have trace : y=⟨(if t=s then unaryHalfDoneMode saw else unaryHalfRewindMode saw),
      x.tapeA,x.tapeB,x.headA,unaryCountAddress B (s-1-t)⟩ := position t cap
  refine ⟨trace,?_⟩
  rw [trace]
  exact ⟨anchor,read _ (by omega)⟩

end TwoTapes.Physical.Preparation
