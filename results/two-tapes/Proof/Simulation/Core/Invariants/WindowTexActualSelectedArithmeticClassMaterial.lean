module
public import WindowTexActualSelectedWidthArithmeticRowsMaterial
public import WindowGeneralTaggedSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Distinct eight-state physical arithmetic micro-bank. At actual A1
low, the second ruler's high bit detects singleton. Ordinary branch
pays its first existing seek tick immediately. Singleton branch reads
the original long high at A1+1, returns A to A1, then pays the one- or
two-cell original writer. No numerical width is supplied to the rows.
The singleton's extra two read-only ticks are charged explicitly. -/
def texActualSelectedPhysicalArithmeticTable {a b : Nat}
    (shortHi longHi widthLo widthHi : Fin a → Bool)
    (putWord : Fin b → Bool → Bool → Fin b) : Table 8 a b := fun q x y =>
  if q=0 then
    if shortHi x then ⟨1,x,y,.right,.stay⟩
    else if widthHi x then ⟨3,x,y,.stay,.stay⟩
    else ⟨2,x,y,.right,.stay⟩
  else if q=1 then ⟨if longHi x then 4 else 5,x,y,.left,.stay⟩
  else if q=2 then
    if widthHi x then ⟨3,x,y,.stay,.stay⟩
    else ⟨2,x,y,.right,.stay⟩
  else if q=3 then
    let lo:=widthLo x
    let hi:=widthHi x
    let motion:=if lo then Motion.stay else .left
    ⟨if lo then 7 else 3,x,putWord y lo hi,motion,motion⟩
  else if q=4 then ⟨7,x,putWord y true true,.stay,.stay⟩
  else if q=5 then ⟨6,x,putWord y false true,.stay,.left⟩
  else if q=6 then ⟨7,x,putWord y true false,.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

private theorem texSelectedArithEcho {a : Nat} (t : Int→Fin a) (z : Int) :
    overwrite t z (t z)=t := by
  funext i
  by_cases h : i=z
  · subst i
    simp [overwrite]
  · simp [overwrite,h]

/-- Exactly two paid singleton classification reads, no tape writes,
with both physical heads restored to their original boundary pose.
The class is the measured long ruler's second mark, not a numeric
parameter in the controller. -/
theorem texActualSelectedArithmeticSingletonClass {a b : Nat}
    (shortHi longHi widthLo widthHi : Fin a→Bool)
    (putWord : Fin b→Bool→Bool→Fin b)
    (c : Configuration 8 a b) (start : c.state=0)
    (singleton : shortHi (c.tapeA c.headA)=true)
    (ownsA ownsB : Int→Prop)
    (homeA : ownsA c.headA) (nextA : ownsA (c.headA+1)) (homeB : ownsB c.headB) :
    let T:=texActualSelectedPhysicalArithmeticTable shortHi longHi widthLo widthHi putWord
    let R:=run T c
    let nextClass := if longHi (c.tapeA (c.headA+1)) then (4:Fin 8) else 5
    R 1=⟨1,c.tapeA,c.tapeB,c.headA+1,c.headB⟩ ∧
    R 2=⟨nextClass,c.tapeA,c.tapeB,c.headA,c.headB⟩ ∧
    (∀ i≤2,ownsA (R i).headA ∧ ownsB (R i).headB) ∧
    (∀ i≤2,(R i).tapeA=c.tapeA ∧ (R i).tapeB=c.tapeB) := by
  intro T R nextClass
  have one : R 1=⟨1,c.tapeA,c.tapeB,c.headA+1,c.headB⟩ := by
    change step T c=_
    unfold step T texActualSelectedPhysicalArithmeticTable
    dsimp only
    rw [ite_eq_left start,ite_eq_left singleton]
    rw [texSelectedArithEcho,texSelectedArithEcho]
    change (⟨1,c.tapeA,c.tapeB,c.headA+1,c.headB+0⟩ : Configuration 8 a b)=_
    rw [Int.add_zero]
  let mid : Configuration 8 a b := ⟨1,c.tapeA,c.tapeB,c.headA+1,c.headB⟩
  have two : R 2=⟨nextClass,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
    change step T (R 1)=_
    rw [one]
    change step T mid=_
    unfold step T texActualSelectedPhysicalArithmeticTable
    dsimp only
    rw [ite_eq_right (show mid.state≠0 by change (1:Fin 8)≠0; decide),ite_eq_left (show mid.state=1 from rfl)]
    change (⟨nextClass,overwrite c.tapeA (c.headA+1) (c.tapeA (c.headA+1)),
      overwrite c.tapeB c.headB (c.tapeB c.headB),(c.headA+1)-1,c.headB+0⟩ : Configuration 8 a b)=_
    rw [texSelectedArithEcho,texSelectedArithEcho,Int.add_zero]
    have cancel : c.headA+1-1=c.headA := by omega
    rw [cancel]
  refine ⟨one,two,?_,?_⟩
  · intro i hi
    have casesI : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases casesI with h|h|h
    · subst i
      exact ⟨homeA,homeB⟩
    · subst i
      rw [one]
      exact ⟨nextA,homeB⟩
    · subst i
      rw [two]
      exact ⟨homeA,homeB⟩
  · intro i hi
    have casesI : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases casesI with h|h|h
    · subst i
      exact ⟨rfl,rfl⟩
    · subst i
      rw [one]
      exact ⟨rfl,rfl⟩
    · subst i
      rw [two]
      exact ⟨rfl,rfl⟩

/-- The extra class reads are paid exactly as a branch-dependent
constant and fit an additional one-unit coefficient of L=2^s.
The actual unit e=s=0 frame does not enter this positive startup. -/
theorem texActualSelectedArithmeticClassExtraBound (s e : Nat) (positive : 0<s) :
    (if e=0 then 2 else 0)≤2^s := by
  have h : s=1+(s-1) := by omega
  calc
    (if e=0 then 2 else 0)≤2 := by
      by_cases zero : e=0
      · simp [zero]
      · simp [zero]
    _≤2^s := by
      rw [h,Nat.pow_add]
      have pos : 0<2^(s-1) := Nat.two_pow_pos _
      omega

end TwoTapes.Physical.Preparation
