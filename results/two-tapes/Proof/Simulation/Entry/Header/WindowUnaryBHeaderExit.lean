module

public import TwoTapes.Physical

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Read the protected original B header's actual last bit and
leave the header in the same physical row. A remains parked.
No non-header symbol is consulted to decide the boundary. -/
def unaryBHeaderExitTable {a b : Nat} (lastB : Fin b → Bool) : Table 2 a b :=
  fun q x y =>
    if q=0 then ⟨(if lastB y=true then 1 else 0),x,y,.stay,.right⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- The m-tick measured walk exits after the actual last token.
Ownership is required for the landing position as well as every
scanned token; the next cell is not used as a terminator. -/
theorem unaryBHeaderExitMeasured {a b : Nat} (lastB : Fin b → Bool)
    (c : Configuration 2 a b) (m : Nat) (positive : 0<m) (entry : c.state=0)
    (chart : ∀ i : Nat, i<m → lastB (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB : Int → Prop) (readA : ownsA c.headA)
    (readB : ∀ i : Nat, i≤m → ownsB (c.headB+Int.ofNat i)) :
    let R := run (unaryBHeaderExitTable lastB) c
    (∀ t : Nat, t≤m →
      let x := R t
      x.state=(if t=m then 1 else 0) ∧ x.headA=c.headA ∧ x.headB=c.headB+Int.ofNat t ∧
      x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB) ∧
    (∀ t : Nat, t<m → (R t).state=0) ∧ (R m).state=1 := by
  intro R
  let T : Table 2 a b := unaryBHeaderExitTable lastB
  have hold {n : Nat} (w : Int → Fin n) (i : Int) : overwrite w i (w i)=w := by
    funext z
    by_cases eq : z=i <;> simp [overwrite,eq]
  let framed (t : Nat) : Prop :=
    let x := R t
    x.state=(if t=m then 1 else 0) ∧ x.headA=c.headA ∧ x.headB=c.headB+Int.ofNat t ∧
      x.tapeA=c.tapeA ∧ x.tapeB=c.tapeB ∧ ownsA x.headA ∧ ownsB x.headB
  have trace (t : Nat) (ht : t≤m) : framed t := by
    induction t with
    | zero =>
      have before : (0 : Nat)≠m := Nat.ne_of_lt positive
      have start : R 0=c := rfl
      have atStart : c.headB+Int.ofNat 0=c.headB := by
        rw [show Int.ofNat 0=0 from rfl,Int.add_zero]
      dsimp only [framed]
      rw [start,ite_eq_right before,atStart]
      have ownsStart := readB 0 (Nat.zero_le _)
      rw [atStart] at ownsStart
      exact ⟨entry,rfl,rfl,rfl,rfl,readA,ownsStart⟩
    | succ t ih =>
      have inside : t<m := by omega
      let x := R t
      obtain ⟨mode,atA,atB,rawA,rawB,_,_⟩ := ih (Nat.le_of_lt inside)
      have live : x.state=0 := by
        have current : x.state=(if t=m then 1 else 0) := mode
        rw [ite_eq_right (Nat.ne_of_lt inside)] at current
        exact current
      have mark : lastB (x.tapeB x.headB)=decide (t+1=m) := by
        rw [rawB,atB]
        exact chart t inside
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          ⟨(if t+1=m then 1 else 0),x.tapeA x.headA,x.tapeB x.headB,.stay,.right⟩ := by
        change unaryBHeaderExitTable lastB x.state (x.tapeA x.headA) (x.tapeB x.headB)=_
        by_cases last : t+1=m
        · have actual : lastB (x.tapeB x.headB)=true := mark.trans (by simp [last])
          simp only [unaryBHeaderExitTable,live,ite_true,actual,ite_eq_left last]
        · have actual : lastB (x.tapeB x.headB)=false := mark.trans (by simp [last])
          simp only [unaryBHeaderExitTable,live,ite_true,actual,Bool.false_eq_true,ite_false,ite_eq_right last]
      have cast : Int.ofNat (t+1)=Int.ofNat t+1 := Int.natCast_add t 1
      have next : R (t+1)=⟨(if t+1=m then 1 else 0),c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (t+1)⟩ := by
        change step T x=_
        unfold step
        dsimp only
        rw [row]
        change (⟨(if t+1=m then 1 else 0),overwrite x.tapeA x.headA (x.tapeA x.headA),
          overwrite x.tapeB x.headB (x.tapeB x.headB),x.headA+0,x.headB+1⟩ : Configuration 2 a b)=_
        rw [hold,hold,Int.add_zero,atA,atB,rawA,rawB,cast,Int.add_assoc]
      dsimp only [framed]
      rw [next]
      exact ⟨rfl,rfl,rfl,rfl,rfl,readA,readB _ ht⟩
  refine ⟨trace,?_,?_⟩
  · intro t ht
    have q := (trace t (Nat.le_of_lt ht)).1
    rw [ite_eq_right (Nat.ne_of_lt ht)] at q
    exact q
  · have q := (trace m (Nat.le_refl _)).1
    rw [ite_eq_left rfl] at q
    exact q

end TwoTapes.Physical.Preparation
