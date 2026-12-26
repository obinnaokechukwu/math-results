module
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- From the actual protected short ruler high Bc−2, two paid B-right
rows reach the original caller position Bc. The intermediate caller
cell Bc−1 is read-only; both complete tapes and A are echoed. -/
def texActualFirstReturnTwoRightTableMaterial {a b : Nat} : Table 3 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.stay,.right⟩
    else if q=1 then ⟨2,x,y,.stay,.right⟩ else ⟨q,x,y,.stay,.stay⟩

private theorem texActualFirstReturnRightEchoMaterial {a : Nat} (w : Int→Fin a) (z : Int) :
    overwrite w z (w z)=w := by
  funext i
  by_cases eq : i=z
  · subst i
    simp [overwrite]
  · simp [overwrite,eq]

theorem texActualFirstReturnTwoRightMeasuredMaterial {a b : Nat}
    (c : Configuration 3 a b) (entry : c.state=0)
    (ownsA ownsB : Int→Prop)
    (aLease : ownsA c.headA) (bLease : ∀ i≤2,ownsB (c.headB+Int.ofNat i)) :
    ReadOnlyBankRun texActualFirstReturnTwoRightTableMaterial c 2 2 c.headA (c.headB+2) ownsA ownsB := by
  let T:=texActualFirstReturnTwoRightTableMaterial (a:=a) (b:=b)
  let R:=run T c
  let mid : Configuration 3 a b:=⟨1,c.tapeA,c.tapeB,c.headA,c.headB+1⟩
  have one : R 1=mid := by
    change step T c=mid
    unfold step T texActualFirstReturnTwoRightTableMaterial
    dsimp only
    rw [ite_eq_left entry,texActualFirstReturnRightEchoMaterial,texActualFirstReturnRightEchoMaterial]
    change (⟨1,c.tapeA,c.tapeB,c.headA+0,c.headB+1⟩ : Configuration 3 a b)=mid
    rw [Int.add_zero]
  have two : R 2=⟨2,c.tapeA,c.tapeB,c.headA,c.headB+2⟩ := by
    change step T (R 1)=_
    rw [one]
    unfold step T texActualFirstReturnTwoRightTableMaterial
    dsimp only [mid]
    rw [ite_eq_right (by decide : (1:Fin 3)≠0),ite_eq_left (rfl : (1:Fin 3)=1),
      texActualFirstReturnRightEchoMaterial,texActualFirstReturnRightEchoMaterial]
    change (⟨2,c.tapeA,c.tapeB,c.headA+0,c.headB+1+1⟩ : Configuration 3 a b)=_
    rw [Int.add_zero]
    have pos : c.headB+1+1=c.headB+2 := by omega
    rw [pos]
  refine ⟨?_,two,?_⟩
  · intro t ht
    have casesT : t=0 ∨ t=1 := by omega
    rcases casesT with h|h
    · subst t
      change c.state≠2
      rw [entry]
      decide
    · change (R t).state≠2
      rw [h,one]
      change (1:Fin 3)≠2
      decide
  · intro t ht
    have casesT : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases casesT with h|h|h
    · subst t
      refine ⟨aLease,?_⟩
      have z:=bLease 0 (by omega)
      change ownsB (c.headB+0) at z
      rw [Int.add_zero] at z
      exact z
    · change ownsA (R t).headA ∧ ownsB (R t).headB
      rw [h,one]
      exact ⟨aLease,bLease 1 (by omega)⟩
    · change ownsA (R t).headA ∧ ownsB (R t).headB
      rw [h,two]
      exact ⟨aLease,bLease 2 (by omega)⟩

end TwoTapes.Physical.Preparation
