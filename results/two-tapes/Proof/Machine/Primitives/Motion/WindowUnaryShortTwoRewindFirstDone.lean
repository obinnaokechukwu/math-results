module

public import WindowUnaryShortTwoRewind

public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real parked-head rewinds first enter their final state on
the second authentic low-marker confirmation. -/
theorem unaryShortTwoRewindFirstDone {a b : Nat} (stopA : Fin a → Bool) (stopB : Fin b → Bool)
    (c : Configuration 2 a b) (A B : Int) (m : Nat) (positive : 0<m) (entry : c.state=0)
    (atA : c.headA=A+Int.ofNat (m-1)) (atB : c.headB=B+Int.ofNat (m-1))
    (lowA : ∀ i : Nat, i<m → stopA (c.tapeA (A+Int.ofNat i))=decide (i=0))
    (lowB : ∀ i : Nat, i<m → stopB (c.tapeB (B+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int → Prop)
    (grantA : ∀ i : Nat, i<m → ownsA (A+Int.ofNat i))
    (grantB : ∀ i : Nat, i<m → ownsB (B+Int.ofNat i)) :
    let R := run (unaryShortTwoRewindTable stopA stopB) (phaseSpliceOldCfg 2 c)
    (R (m+m)).state=3 ∧ ∀ t : Nat, t<m+m → (R t).state≠3 := by
  intro R
  let left := taggedSeekTable .a .reverse stopA stopB
  let right := taggedSeekTable .b .reverse stopA stopB
  let ra := run left c
  let cut := ra m
  let view := phaseSpliceView (0 : Fin 2) cut
  let rb := run right view
  have high : m-1<m := by omega
  have reverseA (i : Nat) (hi : i<m) :
      SeekSide.a.aColumn .reverse c.headA i=A+Int.ofNat (m-1-i) := by
    change CopyDirection.reverse.column c.headA i=_
    rw [atA]
    exact unaryShortRewindAddress A m i hi
  have lastI (i : Nat) (hi : i<m) : (m-1-i=0) ↔ (i+1=m) := by omega
  have tagA (i : Nat) (hi : i<m) :
      seekSees .a stopA stopB
        (c.tapeA (SeekSide.a.aColumn .reverse c.headA i))
        (c.tapeB (SeekSide.a.bColumn .reverse c.headB i))=decide (i+1=m) := by
    change stopA (c.tapeA (SeekSide.a.aColumn .reverse c.headA i))=_
    rw [reverseA i hi,lowA (m-1-i) (by omega)]
    simp only [lastI i hi]
  have allowA (i : Nat) (hi : i<m) : ownsA (SeekSide.a.aColumn .reverse c.headA i) := by
    rw [reverseA i hi]
    exact grantA _ (by omega)
  have allowB (i : Nat) (_hi : i<m) : ownsB (SeekSide.a.bColumn .reverse c.headB i) := by
    change ownsB c.headB
    rw [atB]
    exact grantB _ high
  obtain ⟨traceA,earlier,doneA⟩ := runTaggedSeek .a .reverse stopA stopB c m positive entry tagA ownsA ownsB allowA allowB
  have atEndA := traceA m (Nat.le_refl _)
  have endA : view.headA=A := by
    have old : cut.headA=SeekSide.a.aColumn .reverse c.headA (min m (m-1)) := atEndA.2.1
    rw [Nat.min_eq_right (Nat.sub_le _ _),reverseA _ high,Nat.sub_self,show Int.ofNat 0=0 from rfl,Int.add_zero] at old
    exact old
  have endB : view.headB=c.headB := atEndA.2.2.1
  have keepA : view.tapeA=c.tapeA := atEndA.2.2.2.1
  have keepB : view.tapeB=c.tapeB := atEndA.2.2.2.2.1
  have reverseB (i : Nat) (hi : i<m) :
      SeekSide.b.bColumn .reverse view.headB i=B+Int.ofNat (m-1-i) := by
    change CopyDirection.reverse.column view.headB i=_
    rw [endB,atB]
    exact unaryShortRewindAddress B m i hi
  have tagB (i : Nat) (hi : i<m) :
      seekSees .b stopA stopB
        (view.tapeA (SeekSide.b.aColumn .reverse view.headA i))
        (view.tapeB (SeekSide.b.bColumn .reverse view.headB i))=decide (i+1=m) := by
    change stopB (view.tapeB (SeekSide.b.bColumn .reverse view.headB i))=_
    rw [keepB,reverseB i hi,lowB (m-1-i) (by omega)]
    simp only [lastI i hi]
  have allowPA (i : Nat) (_hi : i<m) : ownsA (SeekSide.b.aColumn .reverse view.headA i) := by
    change ownsA view.headA
    rw [endA,← show A+Int.ofNat 0=A by rw [show Int.ofNat 0=0 from rfl,Int.add_zero]]
    exact grantA 0 positive
  have allowRB (i : Nat) (hi : i<m) : ownsB (SeekSide.b.bColumn .reverse view.headB i) := by
    rw [reverseB i hi]
    exact grantB _ (by omega)
  obtain ⟨_,earlierB,doneB⟩ := runTaggedSeek .b .reverse stopA stopB view m positive rfl tagB ownsA ownsB allowPA allowRB
  have notDone (t : Nat) (ht : t<m) : (ra t).state≠1 := by
    intro bad
    have zero : (ra t).state=0 := earlier t ht
    exact (show (0 : Fin 2)≠1 from by decide) (zero.symm.trans bad)
  have splice := runPhaseSpliceAtFirst left right (1 : Fin 2) 0 c m doneA notDone
  have joined (t : Nat) (pos : 0<t) : R (m+t)=phaseSpliceNewCfg 2 (rb t) := by
    have eq := splice.2 (t-1)
    rw [show t-1+1=t by omega] at eq
    exact eq
  refine ⟨?_,?_⟩
  · rw [joined m positive]
    exact congrArg (phaseSpliceNewMode 2) doneB
  · intro t cap
    by_cases inA : t≤m
    · intro falseDone
      have prior : R t=phaseSpliceOldCfg 2 (ra t) := splice.1 t inA
      have v := congrArg (fun z : Configuration 4 a b => z.state.val) (prior.symm)
      have contrad := congrArg (fun q : Fin 4 => q.val) falseDone
      change (ra t).state.val=(R t).state.val at v
      change (R t).state.val=3 at contrad
      have lt := (ra t).state.isLt
      omega
    · let offset := t-m
      have positiveOffset : 0<offset := by dsimp only [offset]; omega
      have sameClock : t=m+offset := by dsimp only [offset]; omega
      have within : offset<m := by omega
      have zero : (rb offset).state=0 := earlierB offset within
      rw [sameClock,joined offset positiveOffset]
      change phaseSpliceNewMode 2 (rb offset).state≠3
      rw [zero]
      decide

end TwoTapes.Physical.Preparation
