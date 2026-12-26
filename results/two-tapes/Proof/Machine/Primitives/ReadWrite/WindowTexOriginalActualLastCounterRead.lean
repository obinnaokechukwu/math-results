module
public import WindowTexOriginalOwnedSlotCounterMeasured
public import WindowTexOriginalActualFitStickySplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Read the genuine local counter without modifying its
ordinal. Carry starts true and survives exactly all-one
digits. Two physical terminal modes distinguish last from
ordinary child; the saved slot index remains intact. -/
def texOriginalActualLastCounterReadRows {a b raw : Nat} (F : TexSlotCounterLens b raw) : Table 4 a b :=
  fun q x y=>if q=0∨q=1 then
    let carry:=texSlotCounterCarry (decide (q=0)) (F.digit y)
    ⟨if F.hi y then (if carry then 3 else 2) else (if carry then 0 else 1),x,y,.stay,
      if F.hi y then .stay else .right⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualLastCounterRead {a b raw : Nat} (F : TexSlotCounterLens b raw)
    (c : Configuration 4 a b) (entry : c.state=0)
    (u j : Nat) (up : 0<u)
    (index : texSlotCounterValue u (fun i=>F.digit (c.tapeB (c.headB+Int.ofNat i)))=j)
    (high : ∀ i<u,F.hi (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=u))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA) (lease : ∀ i<u,ownsB (c.headB+Int.ofNat i)) :
    let T:=texOriginalActualLastCounterReadRows F
    let R:=run T c
    let y:=R u
    let _word:=fun i=>F.digit (c.tapeB (c.headB+Int.ofNat i))
    (∀ t<u,(R t).state≠(2:Fin 4)∧(R t).state≠(3:Fin 4)) ∧
    y.state=(if j+1=2^u then (3:Fin 4) else 2) ∧
    y.headA=c.headA ∧ y.headB=c.headB+Int.ofNat (u-1) ∧
    (∀ t≤u,(R t).tapeA=c.tapeA∧(R t).tapeB=c.tapeB∧ownsA (R t).headA∧ownsB (R t).headB) ∧
    j<2^u := by
  intro T R y word
  have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext i; by_cases eq:i=z <;> simp [overwrite,eq]
  have frame (t : Nat)(ht:t≤u):
      R t=⟨if t=u then (if texSlotCounterRipple word true t then 3 else 2)
        else (if texSlotCounterRipple word true t then 0 else 1),
        c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (min t (u-1))⟩ := by
    induction t with
    | zero =>
      rw [ite_eq_right (Nat.ne_of_lt up),texSlotCounterRipple,Nat.zero_min]
      change R 0=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+0⟩
      rw [Int.add_zero]
      change c=_
      cases c with
      | mk st ta tb ha hb =>
        change st=0 at entry
        subst st
        rfl
    | succ t ih =>
      have lt:t<u:=by omega
      have old:=ih lt.le
      rw [ite_eq_right (Nat.ne_of_lt lt),Nat.min_eq_left (by omega : t≤u-1)] at old
      have carry:texSlotCounterRipple word true (t+1)=texSlotCounterCarry (texSlotCounterRipple word true t) (word t):=rfl
      let q : Fin 4 := if texSlotCounterRipple word true t then 0 else 1
      let z := c.tapeB (c.headB+Int.ofNat t)
      have digit : F.digit z=word t := rfl
      have row : T q (c.tapeA c.headA) z=
          ⟨if F.hi z then (if texSlotCounterRipple word true (t+1) then 3 else 2)
            else (if texSlotCounterRipple word true (t+1) then 0 else 1),
            c.tapeA c.headA,z,.stay,if F.hi z then .stay else .right⟩ := by
        rw [carry]
        unfold T texOriginalActualLastCounterReadRows q
        rw [digit]
        cases texSlotCounterRipple word true t <;> cases F.hi z <;> cases word t <;> rfl
      change step T (R t)=_
      rw [old]
      change step T (⟨q,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat t⟩ : Configuration 4 a b)=_
      unfold step
      dsimp only
      rw [row,echo,echo]
      have mark : F.hi z=decide (t+1=u) := high t lt
      rw [mark]
      by_cases last:t+1=u
      · have eq:min (t+1) (u-1)=t:=by omega
        rw [eq]
        simp only [last,decide_true,ite_true,Motion.delta,Int.add_zero]
      · have eq:min (t+1) (u-1)=t+1:=by omega
        have cast : Int.ofNat (t+1)=Int.ofNat t+1 := (Int.ofNat_add_ofNat t 1).symm
        rw [eq]
        simp only [last,decide_false,ite_false,Motion.delta,Int.add_zero,cast,Int.add_assoc]
        rfl
  have final:=frame u le_rfl
  rw [ite_eq_left rfl,Nat.min_eq_right (Nat.sub_le _ _)] at final
  change y=_ at final
  have last : texSlotCounterRipple word true u=true ↔ j+1=2^u:=by
    rw [←index]; exact texSlotCounterOverflowIffLastValue u word
  have mode:y.state=(if j+1=2^u then (3:Fin 4) else 2):=by
    rw [final]
    by_cases isLast:j+1=2^u
    · rw [ite_eq_left isLast,last.mpr isLast]; rfl
    · have no:texSlotCounterRipple word true u=false:=Bool.eq_false_iff.mpr (fun h=>isLast (last.mp h))
      rw [ite_eq_right isLast,no]; rfl
  have endA : y.headA=c.headA := by rw [final]
  have endB : y.headB=c.headB+Int.ofNat (u-1) := congrArg (fun v : Configuration 4 a b=>v.headB) final
  refine ⟨?_,mode,endA,endB,?_,?_⟩
  · intro t ht
    rw [frame t ht.le,ite_eq_right (Nat.ne_of_lt ht)]
    cases h : texSlotCounterRipple word true t
    · change (1:Fin 4)≠2 ∧ (1:Fin 4)≠3
      decide
    · change (0:Fin 4)≠2 ∧ (0:Fin 4)≠3
      decide
  · intro t ht; rw [frame t ht]
    exact ⟨rfl,rfl,park,lease _ ((Nat.min_le_right _ _).trans_lt (Nat.sub_lt up (by decide)))⟩
  · rw [←index]; exact texSlotCounterValueBound u word

end TwoTapes.Physical.Preparation
