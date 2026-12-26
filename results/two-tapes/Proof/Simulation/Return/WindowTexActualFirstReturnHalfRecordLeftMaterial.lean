module
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Traverse the freshly staged odd record, moving B left once per
pair of A advances. This controller tests the actual inner end
and has only a parity bit, not a supplied length. It does not read
an old child-overwritten short A ruler. -/
def texActualFirstReturnHalfRecordLeftTableMaterial {a b : Nat}
    (edge : Fin a→Fin 2) : Table 3 a b :=
  fun q x y=>if q=2 then ⟨q,x,y,.stay,.stay⟩
    else if edge x=1 then ⟨2,x,y,.stay,.stay⟩
    else if q=0 then ⟨1,x,y,.right,.stay⟩
    else ⟨0,x,y,.right,.left⟩

theorem texActualFirstReturnHalfRecordLeftTraceMaterial {a b : Nat}
    (edge : Fin a→Fin 2) (c : Configuration 3 a b) (entry : c.state=0)
    (d : Nat)
    (chart : ∀ i≤2*d,edge (c.tapeA (c.headA+Int.ofNat i))=(if i=2*d then 1 else 0)) :
    let R:=run (texActualFirstReturnHalfRecordLeftTableMaterial edge) c
    ∀ t≤2*d+1,R t=
      ⟨if t=2*d+1 then 2 else if t%2=0 then 0 else 1,c.tapeA,c.tapeB,
        c.headA+Int.ofNat (min t (2*d)),c.headB-Int.ofNat (min t (2*d)/2)⟩ := by
  intro R t ht
  let T:=texActualFirstReturnHalfRecordLeftTableMaterial (b:=b) edge
  have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z
    · subst i
      simp [overwrite]
    · simp [overwrite,eq]
  induction t with
  | zero =>
    have early : (0:Nat)≠2*d+1 := by omega
    rw [ite_eq_right early,Nat.zero_min]
    change c=⟨0,c.tapeA,c.tapeB,c.headA+0,c.headB-0⟩
    rw [Int.add_zero,Int.sub_zero]
    cases c with
    | mk state tapeA tapeB headA headB =>
      change state=0 at entry
      subst state
      rfl
  | succ t ih =>
    have within : t≤2*d := by omega
    have early : t≠2*d+1 := by omega
    let q : Fin 3:=if t%2=0 then 0 else 1
    let x : Configuration 3 a b:=⟨q,c.tapeA,c.tapeB,c.headA+Int.ofNat t,c.headB-Int.ofNat (t/2)⟩
    have atT : R t=x := by
      rw [ih (by omega),ite_eq_right early,Nat.min_eq_left within]
    have edgeHere : edge (x.tapeA x.headA)=(if t=2*d then 1 else 0) := chart t within
    have qLive : q≠2 := by
      dsimp [q]
      split <;> decide
    change step T (R t)=_
    rw [atT]
    have terminal : t+1=2*d+1 ↔ t=2*d := by omega
    by_cases stop : t=2*d
    · have endBit : edge (x.tapeA x.headA)=1 := by rw [edgeHere,ite_eq_left stop]
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          ⟨2,x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ := by
        change T q (x.tapeA x.headA) (x.tapeB x.headB)=_
        simp only [T,texActualFirstReturnHalfRecordLeftTableMaterial,ite_eq_right qLive,ite_eq_left endBit]
      unfold step
      dsimp only
      rw [row,echo,echo]
      have full : t+1=2*d+1 := terminal.mpr stop
      have idx : min (t+1) (2*d)=t := by omega
      rw [ite_eq_left full,idx]
      change (⟨2,c.tapeA,c.tapeB,c.headA+Int.ofNat t+0,c.headB-Int.ofNat (t/2)+0⟩ : Configuration 3 a b)=_
      rw [Int.add_zero,Int.add_zero]
    · have noEnd : edge (x.tapeA x.headA)≠1 := by
        rw [edgeHere,ite_eq_right stop]
        decide
      have more : t+1≤2*d := by omega
      have notDone : t+1≠2*d+1 := by omega
      have aNext : x.headA+1=c.headA+Int.ofNat (t+1) := by
        change c.headA+Int.ofNat t+1=c.headA+Int.ofNat (t+1)
        exact (Int.add_assoc _ _ _).trans (congrArg (fun z : Int=>c.headA+z) (Int.natCast_add_one t).symm)
      by_cases parity : t%2=0
      · have q0 : q=0 := ite_eq_left parity
        have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
            ⟨1,x.tapeA x.headA,x.tapeB x.headB,.right,.stay⟩ := by
          change T q (x.tapeA x.headA) (x.tapeB x.headB)=_
          simp only [T,texActualFirstReturnHalfRecordLeftTableMaterial,ite_eq_right qLive,ite_eq_right noEnd,ite_eq_left q0]
        unfold step
        dsimp only
        rw [row,echo,echo]
        have odd : (t+1)%2≠0 := by omega
        have half : (t+1)/2=t/2 := by omega
        rw [ite_eq_right notDone,ite_eq_right odd,Nat.min_eq_left more,half]
        change (⟨1,c.tapeA,c.tapeB,x.headA+1,x.headB+0⟩ : Configuration 3 a b)=_
        rw [aNext,Int.add_zero]
      · have q1 : q=1 := ite_eq_right parity
        have qNot0 : q≠0 := by rw [q1]; decide
        have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
            ⟨0,x.tapeA x.headA,x.tapeB x.headB,.right,.left⟩ := by
          change T q (x.tapeA x.headA) (x.tapeB x.headB)=_
          simp only [T,texActualFirstReturnHalfRecordLeftTableMaterial,ite_eq_right qLive,ite_eq_right noEnd,ite_eq_right qNot0]
        unfold step
        dsimp only
        rw [row,echo,echo]
        have even : (t+1)%2=0 := by omega
        have half : (t+1)/2=t/2+1 := by omega
        rw [ite_eq_right notDone,ite_eq_left even,Nat.min_eq_left more,half]
        change (⟨0,c.tapeA,c.tapeB,x.headA+1,x.headB+(-1)⟩ : Configuration 3 a b)=_
        rw [aNext]
        have bNext : x.headB+(-1)=c.headB-Int.ofNat (t/2+1) := by
          change c.headB-Int.ofNat (t/2)+(-1)=c.headB-Int.ofNat (t/2+1)
          simp only [Int.ofNat_eq_natCast,Int.natCast_add_one]
          omega
        rw [bNext]

end TwoTapes.Physical.Preparation
