module

public import WindowGeneralOrientedCopyStep

public section

namespace TwoTapes.Physical.Preparation

/-- n actual ticks for arbitrary nonempty width. Every scanned cell
is leased and every changed symbol is on a writable destination. -/
theorem runOrientedCopy {a b p h : Nat} (codec : CopyCodec a b p h)
    (dest source : CopyDirection) (n : Nat) (c : Configuration 3 a b)
    (nonempty : 0<n) (entry : c.state=0)
    (ends : OrientedCopyEndpoints codec dest source n c)
    (ownsA ownsB writableA : Int → Prop)
    (grantA : ∀ i : Nat, i<n → ownsA (dest.column c.headA i))
    (grantB : ∀ i : Nat, i<n → ownsB (source.column c.headB i))
    (writeGrant : ∀ i : Nat, i<n → writableA (dest.column c.headA i)) :
    let r := run (orientedCopyTable codec dest source) c
    (∀ t : Nat, t≤n →
      OrientedCopyFrame codec dest source n t c (r t) ∧
      ownsA (r t).headA ∧ ownsB (r t).headB ∧
      (∀ z : Int, (r t).tapeA z≠c.tapeA z → writableA z)) ∧
    (∀ t : Nat, t<n → (r t).state=0) ∧ (r n).state=1 := by
  intro r
  let T : Table 3 a b := orientedCopyTable codec dest source
  have orbit : ∀ t : Nat, t≤n →
      (r t).state=(if t=n then 1 else 0) ∧ OrientedCopyFrame codec dest source n t c (r t) := by
    intro t bound
    induction t with
    | zero =>
      have base : r 0=c := rfl
      rw [base]
      have notDone : (0 : Nat)≠n := Nat.ne_of_lt nonempty
      have q : c.state=(if (0 : Nat)=n then 1 else 0) := by
        rw [ite_eq_right notDone]
        exact entry
      have a0 : c.headA=dest.column c.headA (min 0 (n-1)) := by
        rw [Nat.zero_min,dest.columnZero]
      have b0 : c.headB=source.column c.headB (min 0 (n-1)) := by
        rw [Nat.zero_min,source.columnZero]
      exact ⟨q,⟨a0,b0,rfl,fun i hi => (Nat.not_lt_zero i hi).elim,
        fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩⟩
    | succ t ih =>
      have strict : t<n := by omega
      have prior := ih (Nat.le_of_lt strict)
      have live : (r t).state=0 := by
        have state := prior.1
        rw [ite_eq_right (Nat.ne_of_lt strict)] at state
        exact state
      exact orientedCopyExtend codec dest source n t c (r t) strict live ends prior.2
  refine ⟨?_,?_,?_⟩
  · intro t cap
    have frame := (orbit t cap).2
    have inside : min t (n-1)<n := by
      have small : min t (n-1)≤n-1 := Nat.min_le_right _ _
      omega
    refine ⟨frame,?_,?_,?_⟩
    · rw [frame.headA]
      exact grantA _ inside
    · rw [frame.headB]
      exact grantB _ inside
    · classical
      intro z changed
      by_cases met : ∃ i : Nat, i<t ∧ z=dest.column c.headA i
      · obtain ⟨i,lt,here⟩ := met
        rw [here]
        exact writeGrant i (by omega)
      · exact (changed (frame.exterior z (fun i hi atPos => met ⟨i,hi,atPos⟩))).elim
  · intro t ht
    have state := (orbit t (Nat.le_of_lt ht)).1
    rw [ite_eq_right (Nat.ne_of_lt ht)] at state
    exact state
  · have state := (orbit n (Nat.le_refl _)).1
    rw [ite_eq_left rfl] at state
    exact state

/-- Empty width is supplied with an already-done entry by its
caller. No new scan or guessed endpoint is executed. -/
theorem runOrientedCopyEmpty {a b p h : Nat} (codec : CopyCodec a b p h)
    (dest source : CopyDirection) (c : Configuration 3 a b) (alreadyDone : c.state=1) :
    ∀ t : Nat, run (orientedCopyTable codec dest source) c t=c := by
  let T : Table 3 a b := orientedCopyTable codec dest source
  have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=
      ⟨1,c.tapeA c.headA,c.tapeB c.headB,.stay,.stay⟩ := by
    change orientedCopyTable codec dest source c.state (c.tapeA c.headA) (c.tapeB c.headB)=_
    unfold orientedCopyTable
    rw [alreadyDone,ite_eq_right (show (1 : Fin 3)≠0 by decide)]
  have hold {d : Nat} (tape : Int → Fin d) (z : Int) :
      overwrite tape z (tape z)=tape := by
    funext p
    by_cases here : p=z
    · subst p; simp [overwrite]
    · simp [overwrite,here]
  have stays : step T c=c := by
    unfold step
    dsimp only
    rw [row]
    change (⟨1,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+Motion.stay.delta,
      c.headB+Motion.stay.delta⟩ : Configuration 3 a b)=c
    simp only [hold,show Motion.stay.delta=0 from rfl,Int.add_zero]
    rw [← alreadyDone]
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    change step T (run T c t)=c
    rw [ih]
    exact stays

end TwoTapes.Physical.Preparation
