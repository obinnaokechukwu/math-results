module

public import WindowUnaryHalfPaint
import WindowUnaryHalfBack
import WindowUnaryHalfCount

public section

namespace TwoTapes.Physical.Preparation

/-- One real stable sparse half-pass and physical return to both
original anchors. The observed finite success bit is not guessed:
it is true iff at least two live tokens entered. The exact output
live count is floor(n/2); the original unary token/header is held. -/
theorem actualUnaryHalfPass {a b pa pb : Nat} (U : UnaryCountCodec a b pa pb)
    (s : Nat) (c : Configuration 9 a b) (positive : 0<s)
    (entry : c.state=0) (head : unaryCountHeader U c.tapeB c.headB s)
    (ownsA ownsB scratchB : Int → Prop)
    (anchor : ownsA c.headA)
    (read : ∀ i : Nat, i<s → ownsB (unaryCountAddress c.headB i))
    (write : ∀ i : Nat, i<s → scratchB (unaryCountAddress c.headB i)) :
    let r := run (unaryHalfTable U) c
    let x := r (2*s)
    let live := unaryHalfOldLive U c.tapeB c.headB
    (∀ t : Nat, t≤2*s → (r t).headA=c.headA ∧
      (∃ i : Nat, i<s ∧ (r t).headB=unaryCountAddress c.headB i) ∧
      ownsA (r t).headA ∧ ownsB (r t).headB ∧
      (r t).tapeA=c.tapeA ∧
      (∀ z : Int, U.keepB ((r t).tapeB z)=U.keepB (c.tapeB z))) ∧
    x.state=unaryHalfDoneMode (decide (2≤unaryLiveCount live s)) ∧
    x.headA=c.headA ∧ x.headB=c.headB ∧ x.tapeA=c.tapeA ∧
    unaryCountHeader U x.tapeB c.headB s ∧
    unaryLiveCount (unaryHalfOldLive U x.tapeB c.headB) s=unaryLiveCount live s/2 ∧
    (∀ i : Nat, i<s → x.tapeB (unaryCountAddress c.headB i)=
      U.putCount (c.tapeB (unaryCountAddress c.headB i)) (unaryHalfKept live i)) ∧
    (∀ z : Int, (∀ i : Nat, i<s → z≠unaryCountAddress c.headB i) → x.tapeB z=c.tapeB z) := by
  intro r x live
  let T := unaryHalfTable U
  let B := c.headB
  let after := r s
  let saw := literalHalfSaw live s
  have scans := actualUnaryHalfPaint U s c positive entry head ownsA ownsB scratchB anchor read write
  obtain ⟨image,afterA,afterB⟩ := scans s (Nat.le_refl _)
  have cutMode : after.state=unaryHalfRewindMode saw := by
    have q := image.state
    rw [ite_eq_left (Eq.refl s)] at q
    exact q
  have cutB : after.headB=unaryCountAddress B (s-1) := by
    have p := image.headB
    rw [Nat.min_eq_right (Nat.sub_le _ _)] at p
    exact p
  have headHeld : unaryCountHeader U after.tapeB B s := by
    intro i hi
    rw [image.keptB]
    exact head i hi
  have rewind := actualUnaryHalfBack U s saw B after positive cutMode cutB headHeld ownsA ownsB afterA read
  have append (d : Configuration 9 a b) (i j : Nat) : run T d (i+j)=run T (run T d i) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (run T d (i+j))=step T (run T (run T d i) j)
      rw [ih]
  have splice (t : Nat) : r (s+t)=run T after t := append c s t
  have success : saw=decide (2≤unaryLiveCount live s) := by
    change decide (0<unaryLiveCount (unaryHalfKept live) s)=_
    simp only [unaryHalfSuccessful]
  have pos : unaryCountAddress B 0=B := by
    change B+Int.ofNat 0=B
    rw [show Int.ofNat 0=0 from rfl,Int.add_zero]
  have finish : x=⟨unaryHalfDoneMode (decide (2≤unaryLiveCount live s)),
      c.tapeA,after.tapeB,c.headA,B⟩ := by
    have time : (2*s : Nat)=s+s := by omega
    change r (2*s)=_
    rw [time,splice]
    have result := (rewind s (Nat.le_refl _)).1
    change run T after s=
      ⟨(if s=s then unaryHalfDoneMode saw else unaryHalfRewindMode saw),after.tapeA,
        after.tapeB,after.headA,unaryCountAddress B (s-1-s)⟩ at result
    have off : s-1-s=0 := by omega
    rw [ite_eq_left (Eq.refl s),off,pos,success,
      show after.tapeA=c.tapeA from image.tapeA,show after.headA=c.headA from image.headA] at result
    exact result
  have counterEq : unaryLiveCount (unaryHalfOldLive U after.tapeB B) s=unaryLiveCount live s/2 := by
    have eq : unaryLiveCount (unaryHalfOldLive U after.tapeB B) s =
        unaryLiveCount (unaryHalfKept live) s := by
      apply unaryLiveCountCongr
      intro i hi
      change U.consumed (after.tapeB (unaryCountAddress B i))=unaryHalfKept live i
      have p : after.tapeB (unaryCountAddress B i)=U.putCount
          (c.tapeB (unaryCountAddress B i)) (unaryHalfKept live i) := image.painted i hi
      rw [p,U.countRead]
    exact eq.trans (unaryHalfCount live s)
  refine ⟨?_,?_⟩
  · intro t ht
    by_cases forward : t≤s
    · obtain ⟨frame,a,b⟩ := scans t forward
      have posB : (r t).headB=unaryCountAddress B (min t (s-1)) := frame.headB
      exact ⟨frame.headA,⟨min t (s-1),by omega,posB⟩,a,b,frame.tapeA,frame.keptB⟩
    · let i := t-s
      have time : t=s+i := by dsimp only [i]; omega
      have hi : i≤s := by dsimp only [i]; omega
      have eq := (congrArg r time).trans (splice i)
      obtain ⟨frame,a,b⟩ := rewind i hi
      rw [eq]
      have f : run T after i=⟨(if i=s then unaryHalfDoneMode saw else unaryHalfRewindMode saw),
          after.tapeA,after.tapeB,after.headA,unaryCountAddress B (s-1-i)⟩ := frame
      rw [f] at a b ⊢
      exact ⟨image.headA,⟨s-1-i,by omega,rfl⟩,a,b,image.tapeA,image.keptB⟩
  · rw [finish]
    exact ⟨rfl,rfl,rfl,rfl,headHeld,counterEq,image.painted,image.exterior⟩

end TwoTapes.Physical.Preparation
