module
public import WindowUnaryLiteralScaleCycle
public import WindowUnaryHalfPass
public import WindowUnaryHalfActive

public section
namespace TwoTapes.Physical.Preparation

/-- One paid original half inside the fixed scale controller.
Short endpoints are carried by real old count writes, not read
from an independently supplied destination. -/
theorem literalScaleHalfEnd {a b pa pb : Nat} (old : UnaryCountCodec a b pa pb)
    (word : 0<b) (bank : Fin 5) (s m : Nat) (c : Configuration 9 a (UnaryShortShelfB b))
    (positive : 0<s) (within : m≤s) (entry : c.state=0)
    (header : unaryCountHeader (unaryShortShelfCountCodecForCopy old word) c.tapeB c.headB s)
    (extent : literalShortExtent (unaryShortShelfLiteralFieldsForCopy old word) c.headB c.tapeB m)
    (ownsA ownsB scratchB : Int → Prop) (anchor : ownsA c.headA)
    (read : ∀ i<s, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<s, scratchB (unaryCountAddress c.headB i)) :
    let U := unaryShortShelfCountCodecForCopy old word
    let S := unaryShortShelfLiteralFieldsForCopy old word
    let x := run (literalScaleCycleTable S) (literalScaleHalfLift bank c) (2*s)
    let n := unaryLiveCount (unaryHalfOldLive U c.tapeB c.headB) s
    x.state=literalScaleAfterHalf bank (unaryHalfDoneMode (decide (2≤n))) ∧
    x.headA=c.headA ∧ x.headB=c.headB ∧ x.tapeA=c.tapeA ∧
    unaryCountHeader U x.tapeB c.headB s ∧ literalShortExtent S c.headB x.tapeB m ∧
    unaryLiveCount (unaryHalfOldLive U x.tapeB c.headB) s=n/2 := by
  intro U S x n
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
    have row : y.tapeB z=unaryShortShelfReplace word (c.tapeB z)
        (old.putCount (unaryShortShelfOld word (c.tapeB z)) keep) :=
      ink i (lt_of_lt_of_le hi within)
    have h := unaryShortShelfReplaceFields word (c.tapeB z)
      (old.putCount (unaryShortShelfOld word (c.tapeB z)) keep)
    obtain ⟨live,first,last⟩ := extent i hi
    change S.live (y.tapeB z)=true ∧ S.first (y.tapeB z)=decide (i=0) ∧
      S.last (y.tapeB z)=decide (i+1=m)
    rw [row]
    exact ⟨h.2.1.trans live,h.2.2.1.trans first,h.2.2.2.trans last⟩
  rw [lift]
  exact ⟨congrArg (literalScaleAfterHalf bank) mode,atA,atB,sameA,newHeader,small,newCount⟩

/-- One actual verified local trim embedded in the same fixed cycle.
Exact old header and every sparse count bit survive. The producing
return tick is already one of the 2m charged ticks. -/
theorem literalScaleTrimEnd {a b pa pb k : Nat} {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p := k) U) (s m : Nat) (c : Configuration 5 a b)
    (room : 2≤m) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s)
    (extent : literalShortExtent S c.headB c.tapeB m)
    (ownsA ownsB scratchB : Int → Prop) (anchor : ownsA c.headA)
    (read : ∀ i<m, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<m, scratchB (unaryCountAddress c.headB i)) :
    let x := run (literalScaleCycleTable S) (literalScaleTrimLift c) (2*m)
    x.state=literalScaleHalfMode 0 0 ∧ x.headA=c.headA ∧ x.headB=c.headB ∧ x.tapeA=c.tapeA ∧
    unaryCountHeader U x.tapeB c.headB s ∧ literalShortExtent S c.headB x.tapeB (m-1) ∧
    unaryLiveCount (unaryHalfOldLive U x.tapeB c.headB) s=
      unaryLiveCount (unaryHalfOldLive U c.tapeB c.headB) s := by
  intro x
  obtain ⟨early,_,terminal,small,protectedFields⟩ :=
    literalMeasuredShortTrim S m c room entry extent ownsA ownsB scratchB anchor read write
  have lift : x=literalScaleTrimLift (run (literalMeasuredShortTrimTable S) c (2*m)) :=
    literalScaleTrimCycleReplay S c (2*m) early (2*m) (Nat.le_refl _)
  rw [lift,terminal]
  refine ⟨rfl,rfl,rfl,rfl,?_,small,?_⟩
  · intro i hi
    have e := (protectedFields (unaryCountAddress c.headB i)).1
    exact ⟨(congrArg U.token e).trans (header i hi).1,
      (congrArg U.first e).trans (header i hi).2.1,
      (congrArg U.last e).trans (header i hi).2.2⟩
  · have countCongr (p q : Nat → Bool) (n : Nat) (same : ∀ i<n, p i=q i) :
        unaryLiveCount p n=unaryLiveCount q n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change unaryLiveCount p n+(if p n then 1 else 0)=
          unaryLiveCount q n+(if q n then 1 else 0)
        rw [ih (fun i hi => same i (by omega)),same n (by omega)]
    apply countCongr
    intro i _
    exact (protectedFields (unaryCountAddress c.headB i)).2.1

end TwoTapes.Physical.Preparation
