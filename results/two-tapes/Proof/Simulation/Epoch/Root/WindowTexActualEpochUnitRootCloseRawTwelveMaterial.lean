module
public import TwoTapes.Physical
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The fixed twelve-state reverse unit epoch bank. Two actual
left approach ticks, five actual B-to-A stationary writes, and
four physical return ticks restore the two roots. Tape B is
read-only, including the independently reserved epoch master. -/
def texActualEpochUnitRootCloseRawTwelveTableMaterial {a b : Nat}
    (put : Fin a → Fin b → Fin a) : Table 12 a b :=
  fun q x y=>
    if q=0 then ⟨1,x,y,.left,.stay⟩
    else if q=1 then ⟨2,x,y,.left,.stay⟩
    else if q=2 then ⟨3,put x y,y,.right,.right⟩
    else if q=3 then ⟨4,put x y,y,.right,.right⟩
    else if q=4 then ⟨5,put x y,y,.right,.right⟩
    else if q=5 then ⟨6,put x y,y,.right,.right⟩
    else if q=6 then ⟨7,put x y,y,.stay,.stay⟩
    else if q=7 then ⟨8,x,y,.left,.left⟩
    else if q=8 then ⟨9,x,y,.left,.left⟩
    else if q=9 then ⟨10,x,y,.stay,.left⟩
    else if q=10 then ⟨11,x,y,.stay,.left⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Literal actual eleven-tick trajectory, raw original B never
changes even at intermediate prefixes. All five physical A
updates and owned heads are derived from these same real rows. -/
theorem texActualEpochUnitRootCloseRawTwelveMeasuredMaterial {a b : Nat}
    (put : Fin a → Fin b → Fin a) (c : Configuration 12 a b) (entry : c.state=0)
    (ownsA ownsB writesA : Int → Prop)
    (leaseA : ∀ z,c.headA-2≤z → z≤c.headA+2 → ownsA z∧writesA z)
    (leaseB : ∀ i≤4,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualEpochUnitRootCloseRawTwelveTableMaterial put
    let R:=run T c
    let out:=R 11
    (∀ t≤11,(R t).state.val=t ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    out.state=11 ∧ out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ i<5,out.tapeA (c.headA-2+Int.ofNat i)=put (c.tapeA (c.headA-2+Int.ofNat i)) (c.tapeB (c.headB+Int.ofNat i))) ∧
    (∀ t≤11,(R t).tapeB=c.tapeB) ∧
    (∀ z,z<c.headA-2 ∨ c.headA+2<z → out.tapeA z=c.tapeA z) ∧
    ∀ z,¬writesA z → out.tapeA z=c.tapeA z :=by
  intro T R out
  let A0:=c.headA
  let B0:=c.headB
  let A1:=overwrite c.tapeA (A0-2) (put (c.tapeA (A0-2)) (c.tapeB (B0)))
  let A2:=overwrite A1 (A0-1) (put (A1 (A0-1)) (c.tapeB (B0+1)))
  let A3:=overwrite A2 (A0) (put (A2 (A0)) (c.tapeB (B0+2)))
  let A4:=overwrite A3 (A0+1) (put (A3 (A0+1)) (c.tapeB (B0+3)))
  let A5:=overwrite A4 (A0+2) (put (A4 (A0+2)) (c.tapeB (B0+4)))
  have echo {n : Nat} (w : Int → Fin n) (z : Int) : overwrite w z (w z)=w :=by
    funext i
    by_cases eq:i=z <;> simp [overwrite,eq]
  have r1 : R 1=⟨1,c.tapeA,c.tapeB,A0-1,B0⟩ :=by
    change step T c=_
    have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=⟨1,c.tapeA c.headA,c.tapeB c.headB,.left,.stay⟩ :=by rw [entry]; rfl
    unfold step
    rw [row]
    change (⟨1,overwrite c.tapeA A0 (c.tapeA A0),overwrite c.tapeB B0 (c.tapeB B0),A0+Motion.left.delta,B0+Motion.stay.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0)+Motion.left.delta=A0-1 :=by
      change (A0)+(-1:Int)=A0-1
      omega
    have moveB : (B0)+Motion.stay.delta=B0 :=by
      change (B0)+(0:Int)=B0
      omega
    rw [echo c.tapeA (A0),echo c.tapeB (B0),moveA,moveB]
  have r2 : R 2=⟨2,c.tapeA,c.tapeB,A0-2,B0⟩ :=by
    change step T (R 1)=_
    rw [r1]
    have row : T (1:Fin 12) (c.tapeA (A0-1)) (c.tapeB (B0))=⟨2,c.tapeA (A0-1),c.tapeB (B0),.left,.stay⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨2,overwrite c.tapeA (A0-1) (c.tapeA (A0-1)),overwrite c.tapeB (B0) (c.tapeB (B0)),(A0-1)+Motion.left.delta,(B0)+Motion.stay.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0-1)+Motion.left.delta=A0-2 :=by
      change (A0-1)+(-1:Int)=A0-2
      omega
    have moveB : (B0)+Motion.stay.delta=B0 :=by
      change (B0)+(0:Int)=B0
      omega
    rw [echo c.tapeA (A0-1),echo c.tapeB (B0),moveA,moveB]
  have r3 : R 3=⟨3,A1,c.tapeB,A0-1,B0+1⟩ :=by
    change step T (R 2)=_
    rw [r2]
    have row : T (2:Fin 12) (c.tapeA (A0-2)) (c.tapeB (B0))=⟨3,put (c.tapeA (A0-2)) (c.tapeB (B0)),c.tapeB (B0),.right,.right⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨3,overwrite c.tapeA (A0-2) (put (c.tapeA (A0-2)) (c.tapeB (B0))),overwrite c.tapeB (B0) (c.tapeB (B0)),(A0-2)+Motion.right.delta,(B0)+Motion.right.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0-2)+Motion.right.delta=A0-1 :=by
      change (A0-2)+(1:Int)=A0-1
      omega
    have moveB : (B0)+Motion.right.delta=B0+1 :=by
      change (B0)+(1:Int)=B0+1
      omega
    rw [echo c.tapeB (B0),moveA,moveB]
  have r4 : R 4=⟨4,A2,c.tapeB,A0,B0+2⟩ :=by
    change step T (R 3)=_
    rw [r3]
    have row : T (3:Fin 12) (A1 (A0-1)) (c.tapeB (B0+1))=⟨4,put (A1 (A0-1)) (c.tapeB (B0+1)),c.tapeB (B0+1),.right,.right⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨4,overwrite A1 (A0-1) (put (A1 (A0-1)) (c.tapeB (B0+1))),overwrite c.tapeB (B0+1) (c.tapeB (B0+1)),(A0-1)+Motion.right.delta,(B0+1)+Motion.right.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0-1)+Motion.right.delta=A0 :=by
      change (A0-1)+(1:Int)=A0
      omega
    have moveB : (B0+1)+Motion.right.delta=B0+2 :=by
      change (B0+1)+(1:Int)=B0+2
      omega
    rw [echo c.tapeB (B0+1),moveA,moveB]
  have r5 : R 5=⟨5,A3,c.tapeB,A0+1,B0+3⟩ :=by
    change step T (R 4)=_
    rw [r4]
    have row : T (4:Fin 12) (A2 (A0)) (c.tapeB (B0+2))=⟨5,put (A2 (A0)) (c.tapeB (B0+2)),c.tapeB (B0+2),.right,.right⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨5,overwrite A2 (A0) (put (A2 (A0)) (c.tapeB (B0+2))),overwrite c.tapeB (B0+2) (c.tapeB (B0+2)),(A0)+Motion.right.delta,(B0+2)+Motion.right.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0)+Motion.right.delta=A0+1 :=by
      change (A0)+(1:Int)=A0+1
      omega
    have moveB : (B0+2)+Motion.right.delta=B0+3 :=by
      change (B0+2)+(1:Int)=B0+3
      omega
    rw [echo c.tapeB (B0+2),moveA,moveB]
  have r6 : R 6=⟨6,A4,c.tapeB,A0+2,B0+4⟩ :=by
    change step T (R 5)=_
    rw [r5]
    have row : T (5:Fin 12) (A3 (A0+1)) (c.tapeB (B0+3))=⟨6,put (A3 (A0+1)) (c.tapeB (B0+3)),c.tapeB (B0+3),.right,.right⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨6,overwrite A3 (A0+1) (put (A3 (A0+1)) (c.tapeB (B0+3))),overwrite c.tapeB (B0+3) (c.tapeB (B0+3)),(A0+1)+Motion.right.delta,(B0+3)+Motion.right.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0+1)+Motion.right.delta=A0+2 :=by
      change (A0+1)+(1:Int)=A0+2
      omega
    have moveB : (B0+3)+Motion.right.delta=B0+4 :=by
      change (B0+3)+(1:Int)=B0+4
      omega
    rw [echo c.tapeB (B0+3),moveA,moveB]
  have r7 : R 7=⟨7,A5,c.tapeB,A0+2,B0+4⟩ :=by
    change step T (R 6)=_
    rw [r6]
    have row : T (6:Fin 12) (A4 (A0+2)) (c.tapeB (B0+4))=⟨7,put (A4 (A0+2)) (c.tapeB (B0+4)),c.tapeB (B0+4),.stay,.stay⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨7,overwrite A4 (A0+2) (put (A4 (A0+2)) (c.tapeB (B0+4))),overwrite c.tapeB (B0+4) (c.tapeB (B0+4)),(A0+2)+Motion.stay.delta,(B0+4)+Motion.stay.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0+2)+Motion.stay.delta=A0+2 :=by
      change (A0+2)+(0:Int)=A0+2
      omega
    have moveB : (B0+4)+Motion.stay.delta=B0+4 :=by
      change (B0+4)+(0:Int)=B0+4
      omega
    rw [echo c.tapeB (B0+4),moveA,moveB]
  have r8 : R 8=⟨8,A5,c.tapeB,A0+1,B0+3⟩ :=by
    change step T (R 7)=_
    rw [r7]
    have row : T (7:Fin 12) (A5 (A0+2)) (c.tapeB (B0+4))=⟨8,A5 (A0+2),c.tapeB (B0+4),.left,.left⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨8,overwrite A5 (A0+2) (A5 (A0+2)),overwrite c.tapeB (B0+4) (c.tapeB (B0+4)),(A0+2)+Motion.left.delta,(B0+4)+Motion.left.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0+2)+Motion.left.delta=A0+1 :=by
      change (A0+2)+(-1:Int)=A0+1
      omega
    have moveB : (B0+4)+Motion.left.delta=B0+3 :=by
      change (B0+4)+(-1:Int)=B0+3
      omega
    rw [echo A5 (A0+2),echo c.tapeB (B0+4),moveA,moveB]
  have r9 : R 9=⟨9,A5,c.tapeB,A0,B0+2⟩ :=by
    change step T (R 8)=_
    rw [r8]
    have row : T (8:Fin 12) (A5 (A0+1)) (c.tapeB (B0+3))=⟨9,A5 (A0+1),c.tapeB (B0+3),.left,.left⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨9,overwrite A5 (A0+1) (A5 (A0+1)),overwrite c.tapeB (B0+3) (c.tapeB (B0+3)),(A0+1)+Motion.left.delta,(B0+3)+Motion.left.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0+1)+Motion.left.delta=A0 :=by
      change (A0+1)+(-1:Int)=A0
      omega
    have moveB : (B0+3)+Motion.left.delta=B0+2 :=by
      change (B0+3)+(-1:Int)=B0+2
      omega
    rw [echo A5 (A0+1),echo c.tapeB (B0+3),moveA,moveB]
  have r10 : R 10=⟨10,A5,c.tapeB,A0,B0+1⟩ :=by
    change step T (R 9)=_
    rw [r9]
    have row : T (9:Fin 12) (A5 (A0)) (c.tapeB (B0+2))=⟨10,A5 (A0),c.tapeB (B0+2),.stay,.left⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨10,overwrite A5 (A0) (A5 (A0)),overwrite c.tapeB (B0+2) (c.tapeB (B0+2)),(A0)+Motion.stay.delta,(B0+2)+Motion.left.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0)+Motion.stay.delta=A0 :=by
      change (A0)+(0:Int)=A0
      omega
    have moveB : (B0+2)+Motion.left.delta=B0+1 :=by
      change (B0+2)+(-1:Int)=B0+1
      omega
    rw [echo A5 (A0),echo c.tapeB (B0+2),moveA,moveB]
  have r11 : R 11=⟨11,A5,c.tapeB,A0,B0⟩ :=by
    change step T (R 10)=_
    rw [r10]
    have row : T (10:Fin 12) (A5 (A0)) (c.tapeB (B0+1))=⟨11,A5 (A0),c.tapeB (B0+1),.stay,.left⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨11,overwrite A5 (A0) (A5 (A0)),overwrite c.tapeB (B0+1) (c.tapeB (B0+1)),(A0)+Motion.stay.delta,(B0+1)+Motion.left.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0)+Motion.stay.delta=A0 :=by
      change (A0)+(0:Int)=A0
      omega
    have moveB : (B0+1)+Motion.left.delta=B0 :=by
      change (B0+1)+(-1:Int)=B0
      omega
    rw [echo A5 (A0),echo c.tapeB (B0+1),moveA,moveB]
  have zeroLease : ownsB B0 :=by
    have h:=leaseB 0 (by decide)
    change ownsB (B0+0) at h
    rwa [Int.add_zero] at h
  have every (t : Nat) (ht : t≤11) : (R t).state.val=t ∧ ownsA (R t).headA ∧ ownsB (R t).headB :=by
    have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 :=by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h|h|h <;> subst t
    · change c.state.val=0 ∧ ownsA c.headA ∧ ownsB c.headB; rw [entry]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0; omega
      · change A0≤A0+2; omega
      · exact zeroLease
    · rw [r1]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0-1; omega
      · change A0-1≤A0+2; omega
      · exact zeroLease
    · rw [r2]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0-2; omega
      · change A0-2≤A0+2; omega
      · exact zeroLease
    · rw [r3]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0-1; omega
      · change A0-1≤A0+2; omega
      · exact leaseB 1 (by decide)
    · rw [r4]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0; omega
      · change A0≤A0+2; omega
      · exact leaseB 2 (by decide)
    · rw [r5]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0+1; omega
      · change A0+1≤A0+2; omega
      · exact leaseB 3 (by decide)
    · rw [r6]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0+2; omega
      · change A0+2≤A0+2; omega
      · exact leaseB 4 (by decide)
    · rw [r7]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0+2; omega
      · change A0+2≤A0+2; omega
      · exact leaseB 4 (by decide)
    · rw [r8]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0+1; omega
      · change A0+1≤A0+2; omega
      · exact leaseB 3 (by decide)
    · rw [r9]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0; omega
      · change A0≤A0+2; omega
      · exact leaseB 2 (by decide)
    · rw [r10]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0; omega
      · change A0≤A0+2; omega
      · exact leaseB 1 (by decide)
    · rw [r11]
      refine ⟨rfl,(leaseA _ ?_ ?_).1,?_⟩
      · change A0-2≤A0; omega
      · change A0≤A0+2; omega
      · exact zeroLease
  have noA (z : Int) (off : z<A0-2 ∨ A0+2<z) : A5 z=c.tapeA z :=by
    have e0 : z≠A0-2 :=by omega
    have e1 : z≠A0-1 :=by omega
    have e2 : z≠A0 :=by omega
    have e3 : z≠A0+1 :=by omega
    have e4 : z≠A0+2 :=by omega
    simp only [A5,A4,A3,A2,A1,overwrite,ite_eq_right e0,ite_eq_right e1,ite_eq_right e2,ite_eq_right e3,ite_eq_right e4]
  have result : out=⟨11,A5,c.tapeB,A0,B0⟩ :=r11
  refine ⟨every,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [result]
  · rw [result]
  · rw [result]
  · intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 :=by omega
    rcases cases with h|h|h|h|h <;> subst i
    · rw [result]
      change A5 (A0-2+Int.ofNat 0)=put (c.tapeA (A0-2+Int.ofNat 0)) (c.tapeB (B0+Int.ofNat 0))
      have addr : A0-2+Int.ofNat 0=A0-2 :=by
        change A0-2+(0:Int)=A0-2
        omega
      have dest : B0+Int.ofNat 0=B0 :=by
        change B0+(0:Int)=B0
        omega
      rw [addr,dest]
      have written : A1 (A0-2)=put (c.tapeA (A0-2)) (c.tapeB (B0)) :=ite_eq_left rfl
      have hold2 : A2 (A0-2)=A1 (A0-2) :=ite_eq_right (by omega : (A0-2)≠(A0-1))
      have hold3 : A3 (A0-2)=A2 (A0-2) :=ite_eq_right (by omega : (A0-2)≠(A0))
      have hold4 : A4 (A0-2)=A3 (A0-2) :=ite_eq_right (by omega : (A0-2)≠(A0+1))
      have hold5 : A5 (A0-2)=A4 (A0-2) :=ite_eq_right (by omega : (A0-2)≠(A0+2))
      rw [hold5,hold4,hold3,hold2,written]
    · rw [result]
      change A5 (A0-2+Int.ofNat 1)=put (c.tapeA (A0-2+Int.ofNat 1)) (c.tapeB (B0+Int.ofNat 1))
      have addr : A0-2+Int.ofNat 1=A0-1 :=by
        change A0-2+(1:Int)=A0-1
        omega
      have dest : B0+Int.ofNat 1=B0+1 :=by
        change B0+(1:Int)=B0+1
        omega
      rw [addr,dest]
      have hold1 : A1 (A0-1)=c.tapeA (A0-1) :=ite_eq_right (by omega : (A0-1)≠(A0-2))
      have written : A2 (A0-1)=put (A1 (A0-1)) (c.tapeB (B0+1)) :=ite_eq_left rfl
      have hold3 : A3 (A0-1)=A2 (A0-1) :=ite_eq_right (by omega : (A0-1)≠(A0))
      have hold4 : A4 (A0-1)=A3 (A0-1) :=ite_eq_right (by omega : (A0-1)≠(A0+1))
      have hold5 : A5 (A0-1)=A4 (A0-1) :=ite_eq_right (by omega : (A0-1)≠(A0+2))
      rw [hold5,hold4,hold3,written,hold1]
    · rw [result]
      change A5 (A0-2+Int.ofNat 2)=put (c.tapeA (A0-2+Int.ofNat 2)) (c.tapeB (B0+Int.ofNat 2))
      have addr : A0-2+Int.ofNat 2=A0 :=by
        change A0-2+(2:Int)=A0
        omega
      have dest : B0+Int.ofNat 2=B0+2 :=by
        change B0+(2:Int)=B0+2
        omega
      rw [addr,dest]
      have hold1 : A1 (A0)=c.tapeA (A0) :=ite_eq_right (by omega : (A0)≠(A0-2))
      have hold2 : A2 (A0)=A1 (A0) :=ite_eq_right (by omega : (A0)≠(A0-1))
      have written : A3 (A0)=put (A2 (A0)) (c.tapeB (B0+2)) :=ite_eq_left rfl
      have hold4 : A4 (A0)=A3 (A0) :=ite_eq_right (by omega : (A0)≠(A0+1))
      have hold5 : A5 (A0)=A4 (A0) :=ite_eq_right (by omega : (A0)≠(A0+2))
      rw [hold5,hold4,written,hold2,hold1]
    · rw [result]
      change A5 (A0-2+Int.ofNat 3)=put (c.tapeA (A0-2+Int.ofNat 3)) (c.tapeB (B0+Int.ofNat 3))
      have addr : A0-2+Int.ofNat 3=A0+1 :=by
        change A0-2+(3:Int)=A0+1
        omega
      have dest : B0+Int.ofNat 3=B0+3 :=by
        change B0+(3:Int)=B0+3
        omega
      rw [addr,dest]
      have hold1 : A1 (A0+1)=c.tapeA (A0+1) :=ite_eq_right (by omega : (A0+1)≠(A0-2))
      have hold2 : A2 (A0+1)=A1 (A0+1) :=ite_eq_right (by omega : (A0+1)≠(A0-1))
      have hold3 : A3 (A0+1)=A2 (A0+1) :=ite_eq_right (by omega : (A0+1)≠(A0))
      have written : A4 (A0+1)=put (A3 (A0+1)) (c.tapeB (B0+3)) :=ite_eq_left rfl
      have hold5 : A5 (A0+1)=A4 (A0+1) :=ite_eq_right (by omega : (A0+1)≠(A0+2))
      rw [hold5,written,hold3,hold2,hold1]
    · rw [result]
      change A5 (A0-2+Int.ofNat 4)=put (c.tapeA (A0-2+Int.ofNat 4)) (c.tapeB (B0+Int.ofNat 4))
      have addr : A0-2+Int.ofNat 4=A0+2 :=by
        change A0-2+(4:Int)=A0+2
        omega
      have dest : B0+Int.ofNat 4=B0+4 :=by
        change B0+(4:Int)=B0+4
        omega
      rw [addr,dest]
      have hold1 : A1 (A0+2)=c.tapeA (A0+2) :=ite_eq_right (by omega : (A0+2)≠(A0-2))
      have hold2 : A2 (A0+2)=A1 (A0+2) :=ite_eq_right (by omega : (A0+2)≠(A0-1))
      have hold3 : A3 (A0+2)=A2 (A0+2) :=ite_eq_right (by omega : (A0+2)≠(A0))
      have hold4 : A4 (A0+2)=A3 (A0+2) :=ite_eq_right (by omega : (A0+2)≠(A0+1))
      have written : A5 (A0+2)=put (A4 (A0+2)) (c.tapeB (B0+4)) :=ite_eq_left rfl
      rw [written,hold4,hold3,hold2,hold1]
  · intro t ht
    have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 :=by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h|h|h <;> subst t
    · rfl
    · rw [r1]
    · rw [r2]
    · rw [r3]
    · rw [r4]
    · rw [r5]
    · rw [r6]
    · rw [r7]
    · rw [r8]
    · rw [r9]
    · rw [r10]
    · rw [r11]
  · intro z off
    rw [result]
    exact noA z off
  · intro z no
    rw [result]
    apply noA z
    by_contra inside
    apply no
    exact (leaseA z (by omega) (by omega)).2

end TwoTapes.Physical.Preparation
