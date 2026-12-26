module

public import WindowUnaryBReturnCore
public import WindowUnaryConsumedCore

public section

namespace TwoTapes.Physical.Preparation

/-- Real leftward return over the existing stripe only. Exactly L
ticks: L−1 physical left moves and one confirmation on actual low. -/
theorem unaryBReturnLocal {a b : Nat} (old : Table 28 a b) (isLow : Fin b → Bool)
    (L : Nat) (B : Int) (c : Configuration 29 a b)
    (positive : 0<L) (entry : c.state=27) (initial : c.headB=unaryCountAddress B (L-1))
    (guide : ∀ i : Nat, i<L → isLow (c.tapeB (unaryCountAddress B i))=decide (i=0))
    (ownsA ownsB : Int → Prop) (aLease : ownsA c.headA)
    (bLease : ∀ i : Nat, i<L → ownsB (unaryCountAddress B i)) :
    ∀ t : Nat, t≤L →
      let x := run (unaryBReturnTable old isLow) c t
      x=⟨(if t=L then 28 else 27),c.tapeA,c.tapeB,c.headA,unaryCountAddress B (L-1-t)⟩ ∧
      ownsA x.headA ∧ ownsB x.headB := by
  intro t ht x
  let T := unaryBReturnTable old isLow
  let r := run T c
  have zero : unaryCountAddress B 0=B := by
    change B+Int.ofNat 0=B
    rw [show Int.ofNat 0=0 from rfl,Int.add_zero]
  have succAt (i : Nat) : unaryCountAddress B (i+1)=unaryCountAddress B i+1 := by
    unfold unaryCountAddress
    rw [show Int.ofNat (i+1)=Int.ofNat i+1 from Int.natCast_add _ _]
    exact (Int.add_assoc _ _ _).symm
  have held {n : Nat} (tape : Int → Fin n) (z : Int) : overwrite tape z (tape z)=tape := by
    funext p
    by_cases inside : p=z
    · subst p; simp [overwrite]
    · simp [overwrite,inside]
  have shape (i : Nat) (cap : i≤L) :
      r i=⟨(if i=L then 28 else 27),c.tapeA,c.tapeB,c.headA,unaryCountAddress B (L-1-i)⟩ := by
    induction i with
    | zero =>
      change c=_
      rw [ite_eq_right (show (0:Nat)≠L by omega),Nat.sub_zero,← entry,← initial]
    | succ i ih =>
      have walk : i<L := by omega
      let j := L-1-i
      let p := unaryCountAddress B j
      let y : Configuration 29 a b := ⟨27,c.tapeA,c.tapeB,c.headA,p⟩
      have before : r i=y := by
        have near := ih (by omega)
        rw [ite_eq_right (Nat.ne_of_lt walk)] at near
        exact near
      have inside : j<L := by dsimp only [j]; omega
      have endpoint : (j=0) ↔ (i+1=L) := by dsimp only [j]; omega
      have low : isLow (c.tapeB p)=decide (i+1=L) := (guide j inside).trans (by simp only [endpoint])
      let mode : Fin 29 := if i+1=L then 28 else 27
      let motion := if i+1=L then Motion.stay else Motion.left
      have row : T y.state (y.tapeA y.headA) (y.tapeB y.headB)=
          ⟨mode,y.tapeA y.headA,y.tapeB y.headB,.stay,motion⟩ := by
        change unaryBReturnTable old isLow 27 (c.tapeA c.headA) (c.tapeB p)=
          ⟨mode,c.tapeA c.headA,c.tapeB p,.stay,motion⟩
        unfold unaryBReturnTable
        dsimp only
        rw [ite_eq_left (show (27 : Fin 29)=27 from rfl),low]
        by_cases done : i+1=L <;> simp [done,mode,motion]
      have land : y.headB+motion.delta=unaryCountAddress B (L-1-(i+1)) := by
        change unaryCountAddress B j + motion.delta=_
        by_cases done : i+1=L
        · have same : L-1-(i+1)=j := by dsimp only [j]; omega
          rw [show motion=Motion.stay from ite_eq_left done,show Motion.stay.delta=0 from rfl,
            Int.add_zero,same]
        · have prior : j=(L-1-(i+1))+1 := by dsimp only [j]; omega
          rw [show motion=Motion.left from ite_eq_right done,show Motion.left.delta=(-1) from rfl,
            prior,succAt]
          omega
      change step T (r i)=_
      rw [before]
      unfold step
      dsimp only
      rw [row]
      change (⟨mode,overwrite y.tapeA y.headA (y.tapeA y.headA),
        overwrite y.tapeB y.headB (y.tapeB y.headB),y.headA+Motion.stay.delta,y.headB+motion.delta⟩ :
          Configuration 29 a b)=_
      rw [held,held,land,show Motion.stay.delta=0 from rfl,Int.add_zero]
  have atTime : x=⟨(if t=L then 28 else 27),c.tapeA,c.tapeB,c.headA,unaryCountAddress B (L-1-t)⟩ :=
    shape t ht
  refine ⟨atTime,?_⟩
  rw [atTime]
  exact ⟨aLease,bLease _ (by omega)⟩

end TwoTapes.Physical.Preparation
