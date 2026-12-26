module

public import WindowUnaryPainterContCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

private theorem unaryPainterOffsetZero (R : Int) : unaryPainterOffset R 0=R := by
  change R+Int.ofNat 0=R
  rw [show Int.ofNat 0=0 from rfl,Int.add_zero]

private theorem unaryPainterOffsetNext (R : Int) (i : Nat) :
    unaryPainterOffset R (i+1)=unaryPainterOffset R i+1 := by
  unfold unaryPainterOffset
  rw [show Int.ofNat (i+1)=Int.ofNat i+1 from Int.natCast_add i 1]
  exact (Int.add_assoc _ _ _).symm

private theorem unaryPainterHoldPut {n : Nat} (tape : Int → Fin n) (z : Int) :
    overwrite tape z (tape z)=tape := by
  funext p
  by_cases atCell : p=z
  · subst p; simp [overwrite]
  · simp [overwrite,atCell]

private theorem unaryPainterMotion {a b : Nat} (T : Table 24 a b)
    (c : Configuration 24 a b) (q : Fin 24) (m : Motion)
    (row : T c.state (c.tapeA c.headA) (c.tapeB c.headB) =
      ⟨q,c.tapeA c.headA,c.tapeB c.headB,.stay,m⟩) :
    step T c=⟨q,c.tapeA,c.tapeB,c.headA,c.headB+m.delta⟩ := by
  unfold step
  dsimp only
  rw [row]
  simp only [unaryPainterHoldPut,show Motion.stay.delta=0 from rfl,Int.add_zero]

/-- Presence of a genuinely authored high mark is decisive at every
safe actual byte, independent of whether a padded legacy phase follows. -/
theorem unaryPainterHighPhase {a b : Nat}
    (old : Table 21 a b) (isHigh : Fin b → Bool) (pad : Bool)
    (d : Nat) (c : Configuration 24 a b) (positive : 0<d) (start : c.state=9)
    (fresh : ∀ i : Nat, i<d →
      isHigh (c.tapeB (unaryPainterOffset c.headB i))=decide (i+1=d))
    (ownsA ownsB : Int → Prop) (heldA : ownsA c.headA)
    (readB : ∀ i : Nat, i<d → ownsB (unaryPainterOffset c.headB i)) :
    ∀ t : Nat, t≤d →
      let x := run (unaryPainterContTable old isHigh pad) c t
      x=⟨(if t=d then 21 else 9),c.tapeA,c.tapeB,c.headA,
          unaryPainterOffset c.headB (min t (d-1))⟩ ∧
      ownsA x.headA ∧ ownsB x.headB := by
  intro t ht x
  let T := unaryPainterContTable old isHigh pad
  let r := run T c
  have track (k : Nat) (cap : k≤d) :
      r k=⟨(if k=d then 21 else 9),c.tapeA,c.tapeB,c.headA,
        unaryPainterOffset c.headB (min k (d-1))⟩ := by
    induction k with
    | zero =>
      have nonzero : (0 : Nat)≠d := by omega
      change c=_
      rw [ite_eq_right nonzero,Nat.zero_min,unaryPainterOffsetZero,← start]
    | succ k ih =>
      have inside : k<d := by omega
      have ij : k≤d-1 := by omega
      let y : Configuration 24 a b :=
        ⟨9,c.tapeA,c.tapeB,c.headA,unaryPainterOffset c.headB k⟩
      have previous : r k=y := by
        have observed := ih (by omega)
        rw [ite_eq_right (Nat.ne_of_lt inside),Nat.min_eq_left ij] at observed
        exact observed
      let q : Fin 24 := if k+1=d then 21 else 9
      let move : Motion := if k+1=d then .stay else .right
      have known : isHigh (y.tapeB y.headB)=decide (k+1=d) := fresh k inside
      have row : T y.state (y.tapeA y.headA) (y.tapeB y.headB)=
          ⟨q,y.tapeA y.headA,y.tapeB y.headB,.stay,move⟩ := by
        change unaryPainterContTable old isHigh pad 9 (y.tapeA y.headA) (y.tapeB y.headB)=_
        unfold unaryPainterContTable
        dsimp only
        rw [ite_eq_left (show (9:Fin 24)=9 from rfl),known]
        by_cases last : k+1=d <;> simp [q,move,last]
      have endAt : y.headB+move.delta=unaryPainterOffset c.headB (min (k+1) (d-1)) := by
        change unaryPainterOffset c.headB k + move.delta=_
        by_cases atHigh : k+1=d
        · have stop : min (k+1) (d-1)=k := by omega
          rw [show move=Motion.stay from ite_eq_left atHigh,show Motion.stay.delta=0 from rfl,
            Int.add_zero,stop]
        · have next : min (k+1) (d-1)=k+1 := Nat.min_eq_left (by omega)
          rw [show move=Motion.right from ite_eq_right atHigh,show Motion.right.delta=1 from rfl,
            next,unaryPainterOffsetNext]
      change step T (r k)=_
      rw [previous,unaryPainterMotion T y q move row,endAt]
  have atTime : x=⟨(if t=d then 21 else 9),c.tapeA,c.tapeB,c.headA,
      unaryPainterOffset c.headB (min t (d-1))⟩ := track t ht
  refine ⟨atTime,?_⟩
  have small : min t (d-1)<d := by omega
  rw [atTime]
  exact ⟨heldA,readB _ small⟩

/-- Each optional legacy offset cell is a named, separately leased
physical landing, not a zero-time arithmetic reposition. -/
theorem unaryPainterPadPhase {a b : Nat}
    (old : Table 21 a b) (isHigh : Fin b → Bool) (c : Configuration 24 a b)
    (start : c.state=21) (ownsA ownsB : Int → Prop)
    (heldA : ownsA c.headA) (endOwned : ownsB c.headB)
    (padOne : ownsB (c.headB+1)) (padTwo : ownsB (c.headB+2)) :
    let r := run (unaryPainterContTable old isHigh true) c
    r 1=⟨22,c.tapeA,c.tapeB,c.headA,c.headB+1⟩ ∧
    r 2=⟨23,c.tapeA,c.tapeB,c.headA,c.headB+2⟩ ∧
    (∀ t : Nat, t≤2 → ownsA (r t).headA ∧ ownsB (r t).headB) := by
  intro r
  let T := unaryPainterContTable old isHigh true
  let p : Configuration 24 a b := ⟨22,c.tapeA,c.tapeB,c.headA,c.headB+1⟩
  have first : r 1=p := by
    have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=
        ⟨22,c.tapeA c.headA,c.tapeB c.headB,.stay,.right⟩ := by
      rw [start]
      rfl
    change step T c=p
    exact unaryPainterMotion T c 22 .right row
  have second : r 2=⟨23,c.tapeA,c.tapeB,c.headA,c.headB+2⟩ := by
    change step T (r 1)=_
    rw [first]
    have row : T p.state (p.tapeA p.headA) (p.tapeB p.headB)=
        ⟨23,p.tapeA p.headA,p.tapeB p.headB,.stay,.right⟩ := rfl
    rw [unaryPainterMotion T p 23 .right row]
    change (⟨23,c.tapeA,c.tapeB,c.headA,c.headB+1+1⟩ : Configuration 24 a b)=_
    rw [Int.add_assoc]; rfl
  refine ⟨first,second,?_⟩
  intro t ht
  have casesT : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases casesT with rfl | rfl | rfl
  · exact ⟨heldA,endOwned⟩
  · rw [first]; exact ⟨heldA,padOne⟩
  · rw [second]; exact ⟨heldA,padTwo⟩

end TwoTapes.Physical.Preparation
