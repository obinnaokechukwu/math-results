module

public import WindowGeneralOrientedCopyCore

public section

namespace TwoTapes.Physical.Preparation

/-- Arithmetic on arbitrary integer origins, shared by both tapes. -/
theorem CopyDirection.columnZero (direction : CopyDirection) (root : Int) :
    direction.column root 0=root := by
  cases direction <;> simp [CopyDirection.column]

theorem CopyDirection.nextColumn (direction : CopyDirection) (root : Int) (i : Nat) :
    direction.column root i+direction.motion.delta=direction.column root (i+1) := by
  have next : Int.ofNat (i+1)=Int.ofNat i+1 := Int.natCast_add i 1
  cases direction with
  | forward =>
    change root+Int.ofNat i+1=root+Int.ofNat (i+1)
    rw [next]
    omega
  | reverse =>
    change root-Int.ofNat i+(-1)=root-Int.ofNat (i+1)
    rw [next]
    omega

theorem CopyDirection.columnInjective (direction : CopyDirection) (root : Int) :
    Function.Injective (direction.column root) := by
  intro i j h
  have eq : Int.ofNat i=Int.ofNat j := by
    cases direction with
    | forward =>
      change root+Int.ofNat i=root+Int.ofNat j at h
      exact Int.add_left_cancel h
    | reverse =>
      change root-Int.ofNat i=root-Int.ofNat j at h
      omega
  exact Int.ofNat_inj.mp eq

/-- An observed mismatch is fail-closed in one physical tick. -/
theorem orientedCopyMismatch {a b p h : Nat} (codec : CopyCodec a b p h)
    (dest source : CopyDirection) (x : Configuration 3 a b)
    (entry : x.state=0)
    (wrong : codec.lastA (x.tapeA x.headA)≠codec.lastB (x.tapeB x.headB)) :
    step (orientedCopyTable codec dest source) x=⟨2,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by
  have zA : overwrite x.tapeA x.headA (x.tapeA x.headA)=x.tapeA := by
    funext z
    by_cases here : z=x.headA
    · subst z; simp [overwrite]
    · simp [overwrite,here]
  have zB : overwrite x.tapeB x.headB (x.tapeB x.headB)=x.tapeB := by
    funext z
    by_cases here : z=x.headB
    · subst z; simp [overwrite]
    · simp [overwrite,here]
  have row : orientedCopyTable codec dest source x.state (x.tapeA x.headA) (x.tapeB x.headB)=
      (⟨2,x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ : Instruction 3 a b) := by
    unfold orientedCopyTable
    rw [ite_eq_left entry,ite_eq_right wrong]
  unfold step
  dsimp only
  rw [row]
  change (⟨2,overwrite x.tapeA x.headA (x.tapeA x.headA),
    overwrite x.tapeB x.headB (x.tapeB x.headB), x.headA+Motion.stay.delta,
    x.headB+Motion.stay.delta⟩ : Configuration 3 a b)=_
  simp only [zA,zB,show Motion.stay.delta=0 from rfl,Int.add_zero]

end TwoTapes.Physical.Preparation
