module
public import WindowUnaryLiteralScaleCycle
public import WindowUnaryHalfPass
public import WindowUnaryHalfActive

public section
namespace TwoTapes.Physical.Preparation

theorem literalScaleHalfEndOnExistingShelf {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := k) U)
    (held : ∀ (w : Fin b) (v : Bool), S.live (U.putCount w v)=S.live w ∧
      S.first (U.putCount w v)=S.first w ∧ S.last (U.putCount w v)=S.last w) (bank : Fin 5) (s m : Nat) (c : Configuration 9 a b)
    (positive : 0<s) (within : m≤s) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s)
    (extent : literalShortExtent S c.headB c.tapeB m)
    (ownsA ownsB scratchB : Int → Prop) (anchor : ownsA c.headA)
    (read : ∀ i<s, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<s, scratchB (unaryCountAddress c.headB i)) :
    let x := run (literalScaleCycleTable S) (literalScaleHalfLift bank c) (2*s)
    let n := unaryLiveCount (unaryHalfOldLive U c.tapeB c.headB) s
    x.state=literalScaleAfterHalf bank (unaryHalfDoneMode (decide (2≤n))) ∧
    x.headA=c.headA ∧ x.headB=c.headB ∧ x.tapeA=c.tapeA ∧
    unaryCountHeader U x.tapeB c.headB s ∧ literalShortExtent S c.headB x.tapeB m ∧
    unaryLiveCount (unaryHalfOldLive U x.tapeB c.headB) s=n/2 := by
  intro x n
  let y := run (unaryHalfTable U) c (2*s)
  have active := unaryHalfActiveBeforeFinish U s c positive entry header ownsA ownsB scratchB anchor read write
  have lift : x=literalScaleHalfLift bank y :=
    literalScaleHalfCycleReplay S bank c (2*s) active (2*s) (Nat.le_refl _)
  obtain ⟨_,mode,atA,atB,sameA,newHeader,newCount,ink,_⟩ :=
    actualUnaryHalfPass U s c positive entry header ownsA ownsB scratchB anchor read write
  have small : literalShortExtent S c.headB y.tapeB m := by
    intro i hi
    let z := unaryCountAddress c.headB i
    let keep := unaryHalfKept (unaryHalfOldLive U c.tapeB c.headB) i
    have row : y.tapeB z=U.putCount (c.tapeB z) keep :=
      ink i (lt_of_lt_of_le hi within)
    have h := held (c.tapeB z) keep
    obtain ⟨live,first,last⟩ := extent i hi
    change S.live (y.tapeB z)=true ∧ S.first (y.tapeB z)=decide (i=0) ∧
      S.last (y.tapeB z)=decide (i+1=m)
    rw [row]
    exact ⟨h.1.trans live,h.2.1.trans first,h.2.2.trans last⟩
  rw [lift]
  exact ⟨congrArg (literalScaleAfterHalf bank) mode,atA,atB,sameA,newHeader,small,newCount⟩


end TwoTapes.Physical.Preparation
