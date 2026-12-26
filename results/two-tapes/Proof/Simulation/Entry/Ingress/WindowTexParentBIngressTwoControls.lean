module

public import WindowUnaryEpochRootBArena

@[expose] public section

namespace TwoTapes.Physical.Preparation

/-- Parent positioning only. The two paid rows advance B over the
return instruction to the child entrance while A is held fixed.
The row does not use the contents of the instruction or child data. -/
def texParentTwoStepBIngress {a b : Nat} : Table 3 a b :=
  fun q x y =>
    if q=0 then ⟨1,x,y,.stay,.right⟩ else
    if q=1 then ⟨2,x,y,.stay,.right⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texParentTwoStepBIngressMeasured {a b : Nat}
    (c : Configuration 3 a b) (Bc : Int) (entry : c.state=0) (base : c.headB=Bc-2)
    (ownsA ownsB : Int → Prop) (aRead : ownsA c.headA)
    (bRead : ∀ t≤2, ownsB (Bc-2+Int.ofNat t)) :
    let R := run texParentTwoStepBIngress c
    (∀ t (ht : t≤2), R t=⟨⟨t,by omega⟩,c.tapeA,c.tapeB,c.headA,Bc-2+Int.ofNat t⟩ ∧
      ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<2, (R t).state≠2) ∧ (R 2).state=2 ∧ (R 2).headB=Bc := by
  intro R
  let T : Table 3 a b := texParentTwoStepBIngress
  have hold {n : Nat} (w : Int → Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases here : i=z <;> simp [overwrite,here]
  have pose (t : Nat) (h : t≤2) :
      R t=⟨⟨t,by omega⟩,c.tapeA,c.tapeB,c.headA,Bc-2+Int.ofNat t⟩ := by
    induction t with
    | zero =>
      cases c with
      | mk state tapeA tapeB headA headB =>
        change state=0 at entry
        change headB=Bc-2 at base
        simp [R,run,entry,base]
    | succ t ih =>
      let x : Configuration 3 a b :=
        ⟨⟨t,by omega⟩,c.tapeA,c.tapeB,c.headA,Bc-2+Int.ofNat t⟩
      have prior : R t=x := ih (by omega)
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          ⟨⟨t+1,by omega⟩,x.tapeA x.headA,x.tapeB x.headB,.stay,.right⟩ := by
        have small : t=0 ∨ t=1 := by omega
        rcases small with eq|eq <;> subst t <;> rfl
      change step T (R t)=_
      rw [prior]
      unfold step
      dsimp only
      rw [row]
      change (⟨⟨t+1,by omega⟩,overwrite c.tapeA c.headA (c.tapeA c.headA),
        overwrite c.tapeB x.headB (c.tapeB x.headB),c.headA+0,
        Bc-2+Int.ofNat t+1⟩ : Configuration 3 a b)=_
      have cast : Int.ofNat (t+1)=Int.ofNat t+1 := Int.natCast_add t 1
      rw [hold,hold,Int.add_zero,cast,Int.add_assoc]
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    refine ⟨pose t ht,?_,?_⟩
    · rw [pose t ht]
      exact aRead
    · rw [pose t ht]
      exact bRead t ht
  · intro t ht bad
    have val := congrArg (fun q : Fin 3 => q.val) bad
    rw [pose t (by omega)] at val
    change t=2 at val
    omega
  · rw [pose 2 (by decide)]
    rfl
  · rw [pose 2 (by decide)]
    change Bc-2+2=Bc
    omega

end TwoTapes.Physical.Preparation
