module
public import WindowTexActualSelectedArithmeticClassMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texRecoveredSmallEcho {a : Nat} (t : Int→Fin a) (z : Int) :
    overwrite t z (t z)=t := by
  funext i
  by_cases h : i=z
  · subst i
    simp [overwrite]
  · simp [overwrite,h]

/-- Actual one-cell singleton writer on the selected physical bank. -/
theorem texActualSelectedArithmeticOneCell {a b : Nat}
    (shortHi longHi widthLo widthHi : Fin a→Bool)
    (putWord : Fin b→Bool→Bool→Fin b)
    (c : Configuration 8 a b) (start : c.state=4)
    (ownsA ownsB arithB : Int→Prop)
    (homeA : ownsA c.headA) (homeB : ownsB c.headB ∧ arithB c.headB) :
    let T:=texActualSelectedPhysicalArithmeticTable shortHi longHi widthLo widthHi putWord
    let R:=run T c
    R 1=⟨7,c.tapeA,overwrite c.tapeB c.headB (putWord (c.tapeB c.headB) true true),c.headA,c.headB⟩ ∧
    (∀ t≤1,ownsA (R t).headA ∧ ownsB (R t).headB ∧ arithB (R t).headB) ∧
    (∀ t≤1,(R t).tapeA=c.tapeA) := by
  intro T R
  have one : R 1=⟨7,c.tapeA,overwrite c.tapeB c.headB (putWord (c.tapeB c.headB) true true),c.headA,c.headB⟩ := by
    change step T c=_
    unfold step T texActualSelectedPhysicalArithmeticTable
    dsimp only
    rw [start]
    simp only [show (4:Fin 8)≠0 by decide,show (4:Fin 8)≠1 by decide,
      show (4:Fin 8)≠2 by decide,show (4:Fin 8)≠3 by decide,ite_false,ite_true,
      texRecoveredSmallEcho,Motion.delta,Int.add_zero]
  refine ⟨one,?_,?_⟩
  · intro t ht
    have h : t=0 ∨ t=1 := by omega
    rcases h with h|h
    · subst t
      exact ⟨homeA,homeB⟩
    · rw [h,one]
      exact ⟨homeA,homeB⟩
  · intro t ht
    have h : t=0 ∨ t=1 := by omega
    rcases h with h|h
    · subst t
      rfl
    · rw [h,one]

/-- Actual two-cell writer at mode 5, with the intermediate and terminal
paid configurations and the two distinct authorized physical addresses. -/
theorem texActualSelectedArithmeticTwoCells {a b : Nat}
    (shortHi longHi widthLo widthHi : Fin a→Bool)
    (putWord : Fin b→Bool→Bool→Fin b)
    (c : Configuration 8 a b) (start : c.state=5)
    (ownsA ownsB arithB : Int→Prop)
    (homeA : ownsA c.headA) (homeB : ownsB c.headB ∧ arithB c.headB)
    (lowB : ownsB (c.headB-1) ∧ arithB (c.headB-1)) :
    let T:=texActualSelectedPhysicalArithmeticTable shortHi longHi widthLo widthHi putWord
    let R:=run T c
    R 1=⟨6,c.tapeA,overwrite c.tapeB c.headB (putWord (c.tapeB c.headB) false true),c.headA,c.headB-1⟩ ∧
    R 2=⟨7,c.tapeA,overwrite (overwrite c.tapeB c.headB (putWord (c.tapeB c.headB) false true))
      (c.headB-1) (putWord (c.tapeB (c.headB-1)) true false),c.headA,c.headB-1⟩ ∧
    (∀ t≤2,ownsA (R t).headA ∧ ownsB (R t).headB ∧ arithB (R t).headB) ∧
    (∀ t≤2,(R t).tapeA=c.tapeA) ∧
    (∀ t≤2,∀ z,z≠c.headB→z≠c.headB-1→(R t).tapeB z=c.tapeB z) := by
  intro T R
  let hi:=c.headB
  let lo:=c.headB-1
  let y:=overwrite c.tapeB hi (putWord (c.tapeB hi) false true)
  let mid : Configuration 8 a b:=⟨6,c.tapeA,y,c.headA,lo⟩
  have sep : lo≠hi := by dsimp [lo,hi]; omega
  have one : R 1=mid := by
    change step T c=mid
    unfold step T texActualSelectedPhysicalArithmeticTable
    dsimp only
    rw [start]
    simp only [show (5:Fin 8)≠0 by decide,show (5:Fin 8)≠1 by decide,
      show (5:Fin 8)≠2 by decide,show (5:Fin 8)≠3 by decide,show (5:Fin 8)≠4 by decide,
      ite_false,ite_true,texRecoveredSmallEcho,Motion.delta,Int.add_zero,mid,y,hi,lo]
    rw [Int.sub_eq_add_neg]
  have two : R 2=⟨7,c.tapeA,overwrite y lo (putWord (c.tapeB lo) true false),c.headA,lo⟩ := by
    change step T (R 1)=_
    rw [one]
    unfold step T texActualSelectedPhysicalArithmeticTable
    dsimp only [mid]
    simp only [show (6:Fin 8)≠0 by decide,show (6:Fin 8)≠1 by decide,show (6:Fin 8)≠2 by decide,
      show (6:Fin 8)≠3 by decide,show (6:Fin 8)≠4 by decide,show (6:Fin 8)≠5 by decide,ite_false,ite_true]
    have lowRead : y lo=c.tapeB lo := ite_eq_right sep
    rw [lowRead,texRecoveredSmallEcho]
    simp only [Motion.delta,Int.add_zero]
  refine ⟨one,two,?_,?_,?_⟩
  · intro t ht
    have h : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases h with h|h|h
    · subst t
      exact ⟨homeA,homeB⟩
    · rw [h,one]
      exact ⟨homeA,lowB⟩
    · rw [h,two]
      exact ⟨homeA,lowB⟩
  · intro t ht
    have h : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases h with h|h|h
    · subst t
      rfl
    · rw [h,one]
    · rw [h,two]
  · intro t ht z offHi offLo
    have h : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases h with h|h|h
    · subst t
      rfl
    · rw [h,one]
      exact ite_eq_right offHi
    · rw [h,two]
      change overwrite (overwrite c.tapeB hi (putWord (c.tapeB hi) false true)) lo
        (putWord (c.tapeB lo) true false) z=c.tapeB z
      have hhi : z≠hi := offHi
      have hlo : z≠lo := offLo
      change (if z=lo then putWord (c.tapeB lo) true false
        else if z=hi then putWord (c.tapeB hi) false true else c.tapeB z)=c.tapeB z
      rw [ite_eq_right hlo,ite_eq_right hhi]

end TwoTapes.Physical.Preparation
