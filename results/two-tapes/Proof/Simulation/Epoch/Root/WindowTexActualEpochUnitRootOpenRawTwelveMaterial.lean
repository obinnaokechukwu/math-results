module
public import TwoTapes.Physical
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Cold unit epoch, fixed twelve modes and eleven paid ticks.
The origin mark starts the two-cell left approach. Five real
synchronous writes author their first/last flags by finite
control. Four return ticks restore the two root homes. No stale
record bit or numerical address is read by a row. -/
def texActualEpochUnitRootOpenRawTwelveTableMaterial {a b : Nat}
    (mark : Fin a→Fin a) (put : Fin a→Fin b→Bool→Fin 2→Fin b) : Table 12 a b :=
  fun q x y=>
    if q=0 then ⟨1,mark x,y,.left,.stay⟩
    else if q=1 then ⟨2,x,y,.left,.stay⟩
    else if q=2 then ⟨3,x,put x y true 0,.right,.right⟩
    else if q=3 then ⟨4,x,put x y false 0,.right,.right⟩
    else if q=4 then ⟨5,x,put x y false 0,.right,.right⟩
    else if q=5 then ⟨6,x,put x y false 0,.right,.right⟩
    else if q=6 then ⟨7,x,put x y false 1,.stay,.stay⟩
    else if q=7 then ⟨8,x,y,.left,.left⟩
    else if q=8 then ⟨9,x,y,.left,.left⟩
    else if q=9 then ⟨10,x,y,.stay,.left⟩
    else if q=10 then ⟨11,x,y,.stay,.left⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Explicit paid finite trajectory of the actual twelve-mode
opening. The raw symbolic local writers are instantiated with
the native selected A and B setters. The result is proved from
the physical table rather than a supplied run. -/
theorem texActualEpochUnitRootOpenRawTwelveMeasuredMaterial {a b : Nat}
    (mark : Fin a→Fin a) (put : Fin a→Fin b→Bool→Fin 2→Fin b)
    (c : Configuration 12 a b) (entry : c.state=0)
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ z,c.headA-2≤z → z≤c.headA+2 → ownsA z)
    (leaseB : ∀ i≤4,ownsB (c.headB+Int.ofNat i)∧writesB (c.headB+Int.ofNat i))
    (writeMark : writesA c.headA) :
    let T:=texActualEpochUnitRootOpenRawTwelveTableMaterial mark put
    let R:=run T c
    let A:=overwrite c.tapeA c.headA (mark (c.tapeA c.headA))
    let out:=R 11
    (∀ t≤11,(R t).state.val=t ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    out.state=11 ∧ out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeA=A ∧
    (∀ i<5,out.tapeB (c.headB+Int.ofNat i)=
      put (A (c.headA-2+Int.ofNat i)) (c.tapeB (c.headB+Int.ofNat i))
        (decide (i=0)) (if i=4 then (1:Fin 2) else 0)) ∧
    (∀ z,z≠c.headA → out.tapeA z=c.tapeA z) ∧
    (∀ z,z<c.headB ∨ c.headB+4<z → out.tapeB z=c.tapeB z) ∧
    (∀ z,¬writesA z → out.tapeA z=c.tapeA z) ∧
    ∀ z,¬writesB z → out.tapeB z=c.tapeB z := by
  intro T R A out
  let A0:=c.headA
  let B0:=c.headB
  let B1:=overwrite c.tapeB B0 (put (A (A0-2)) (c.tapeB B0) true 0)
  let B2:=overwrite B1 (B0+1) (put (A (A0-1)) (B1 (B0+1)) false 0)
  let B3:=overwrite B2 (B0+2) (put (A A0) (B2 (B0+2)) false 0)
  let B4:=overwrite B3 (B0+3) (put (A (A0+1)) (B3 (B0+3)) false 0)
  let B5:=overwrite B4 (B0+4) (put (A (A0+2)) (B4 (B0+4)) false 1)
  have echo {d : Nat} (w : Int→Fin d) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq:i=z <;> simp [overwrite,eq]
  have r1 : R 1=⟨1,A,c.tapeB,A0-1,B0⟩ := by
    change step T c=_
    have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=
        ⟨1,mark (c.tapeA c.headA),c.tapeB c.headB,.left,.stay⟩ :=by rw [entry]; rfl
    unfold step
    rw [row]
    change (⟨1,A,overwrite c.tapeB c.headB (c.tapeB c.headB),
      c.headA+Motion.left.delta,c.headB+Motion.stay.delta⟩ : Configuration 12 a b)=_
    have moveA : c.headA+Motion.left.delta=A0-1 :=by change A0+(-1)=A0-1; omega
    have moveB : c.headB+Motion.stay.delta=B0 :=Int.add_zero _
    rw [echo c.tapeB c.headB,moveA,moveB]
  have r2 : R 2=⟨2,A,c.tapeB,A0-2,B0⟩ := by
    change step T (R 1)=_
    rw [r1]
    have row : T (1:Fin 12) (A (A0-1)) (c.tapeB (B0))=
        ⟨2,(A (A0-1)),(c.tapeB (B0)),.left,.stay⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨2,overwrite A (A0-1) (A (A0-1)),overwrite c.tapeB (B0) (c.tapeB (B0)),
      (A0-1)+Motion.left.delta,(B0)+Motion.stay.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0-1)+Motion.left.delta=A0-2 :=by simp only [Motion.delta]; omega
    have moveB : (B0)+Motion.stay.delta=B0 :=by simp only [Motion.delta]; omega
    rw [echo A (A0-1),echo c.tapeB (B0),moveA,moveB]
  have r3 : R 3=⟨3,A,B1,A0-1,B0+1⟩ := by
    change step T (R 2)=_
    rw [r2]
    have row : T (2:Fin 12) (A (A0-2)) (c.tapeB (B0))=
        ⟨3,(A (A0-2)),(put (A (A0-2)) (c.tapeB (B0)) true 0),.right,.right⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨3,overwrite A (A0-2) (A (A0-2)),overwrite c.tapeB (B0) (put (A (A0-2)) (c.tapeB (B0)) true 0),
      (A0-2)+Motion.right.delta,(B0)+Motion.right.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0-2)+Motion.right.delta=A0-1 :=by simp only [Motion.delta]; omega
    have moveB : (B0)+Motion.right.delta=B0+1 :=by simp only [Motion.delta]
    rw [echo A (A0-2),moveA,moveB]
  have r4 : R 4=⟨4,A,B2,A0,B0+2⟩ := by
    change step T (R 3)=_
    rw [r3]
    have row : T (3:Fin 12) (A (A0-1)) (B1 (B0+1))=
        ⟨4,(A (A0-1)),(put (A (A0-1)) (B1 (B0+1)) false 0),.right,.right⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨4,overwrite A (A0-1) (A (A0-1)),overwrite B1 (B0+1) (put (A (A0-1)) (B1 (B0+1)) false 0),
      (A0-1)+Motion.right.delta,(B0+1)+Motion.right.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0-1)+Motion.right.delta=A0 :=by simp only [Motion.delta]; omega
    have moveB : (B0+1)+Motion.right.delta=B0+2 :=by simp only [Motion.delta]; omega
    rw [echo A (A0-1),moveA,moveB]
  have r5 : R 5=⟨5,A,B3,A0+1,B0+3⟩ := by
    change step T (R 4)=_
    rw [r4]
    have row : T (4:Fin 12) (A (A0)) (B2 (B0+2))=
        ⟨5,(A (A0)),(put (A (A0)) (B2 (B0+2)) false 0),.right,.right⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨5,overwrite A (A0) (A (A0)),overwrite B2 (B0+2) (put (A (A0)) (B2 (B0+2)) false 0),
      (A0)+Motion.right.delta,(B0+2)+Motion.right.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0)+Motion.right.delta=A0+1 :=by simp only [Motion.delta]
    have moveB : (B0+2)+Motion.right.delta=B0+3 :=by simp only [Motion.delta]; omega
    rw [echo A (A0),moveA,moveB]
  have r6 : R 6=⟨6,A,B4,A0+2,B0+4⟩ := by
    change step T (R 5)=_
    rw [r5]
    have row : T (5:Fin 12) (A (A0+1)) (B3 (B0+3))=
        ⟨6,(A (A0+1)),(put (A (A0+1)) (B3 (B0+3)) false 0),.right,.right⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨6,overwrite A (A0+1) (A (A0+1)),overwrite B3 (B0+3) (put (A (A0+1)) (B3 (B0+3)) false 0),
      (A0+1)+Motion.right.delta,(B0+3)+Motion.right.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0+1)+Motion.right.delta=A0+2 :=by simp only [Motion.delta]; omega
    have moveB : (B0+3)+Motion.right.delta=B0+4 :=by simp only [Motion.delta]; omega
    rw [echo A (A0+1),moveA,moveB]
  have r7 : R 7=⟨7,A,B5,A0+2,B0+4⟩ := by
    change step T (R 6)=_
    rw [r6]
    have row : T (6:Fin 12) (A (A0+2)) (B4 (B0+4))=
        ⟨7,(A (A0+2)),(put (A (A0+2)) (B4 (B0+4)) false 1),.stay,.stay⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨7,overwrite A (A0+2) (A (A0+2)),overwrite B4 (B0+4) (put (A (A0+2)) (B4 (B0+4)) false 1),
      (A0+2)+Motion.stay.delta,(B0+4)+Motion.stay.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0+2)+Motion.stay.delta=A0+2 :=by simp only [Motion.delta]; omega
    have moveB : (B0+4)+Motion.stay.delta=B0+4 :=by simp only [Motion.delta]; omega
    rw [echo A (A0+2),moveA,moveB]
  have r8 : R 8=⟨8,A,B5,A0+1,B0+3⟩ := by
    change step T (R 7)=_
    rw [r7]
    have row : T (7:Fin 12) (A (A0+2)) (B5 (B0+4))=
        ⟨8,(A (A0+2)),(B5 (B0+4)),.left,.left⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨8,overwrite A (A0+2) (A (A0+2)),overwrite B5 (B0+4) (B5 (B0+4)),
      (A0+2)+Motion.left.delta,(B0+4)+Motion.left.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0+2)+Motion.left.delta=A0+1 :=by simp only [Motion.delta]; omega
    have moveB : (B0+4)+Motion.left.delta=B0+3 :=by simp only [Motion.delta]; omega
    rw [echo A (A0+2),echo B5 (B0+4),moveA,moveB]
  have r9 : R 9=⟨9,A,B5,A0,B0+2⟩ := by
    change step T (R 8)=_
    rw [r8]
    have row : T (8:Fin 12) (A (A0+1)) (B5 (B0+3))=
        ⟨9,(A (A0+1)),(B5 (B0+3)),.left,.left⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨9,overwrite A (A0+1) (A (A0+1)),overwrite B5 (B0+3) (B5 (B0+3)),
      (A0+1)+Motion.left.delta,(B0+3)+Motion.left.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0+1)+Motion.left.delta=A0 :=by simp only [Motion.delta]; omega
    have moveB : (B0+3)+Motion.left.delta=B0+2 :=by simp only [Motion.delta]; omega
    rw [echo A (A0+1),echo B5 (B0+3),moveA,moveB]
  have r10 : R 10=⟨10,A,B5,A0,B0+1⟩ := by
    change step T (R 9)=_
    rw [r9]
    have row : T (9:Fin 12) (A (A0)) (B5 (B0+2))=
        ⟨10,(A (A0)),(B5 (B0+2)),.stay,.left⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨10,overwrite A (A0) (A (A0)),overwrite B5 (B0+2) (B5 (B0+2)),
      (A0)+Motion.stay.delta,(B0+2)+Motion.left.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0)+Motion.stay.delta=A0 :=by simp only [Motion.delta]; omega
    have moveB : (B0+2)+Motion.left.delta=B0+1 :=by simp only [Motion.delta]; omega
    rw [echo A (A0),echo B5 (B0+2),moveA,moveB]
  have r11 : R 11=⟨11,A,B5,A0,B0⟩ := by
    change step T (R 10)=_
    rw [r10]
    have row : T (10:Fin 12) (A (A0)) (B5 (B0+1))=
        ⟨11,(A (A0)),(B5 (B0+1)),.stay,.left⟩ :=rfl
    unfold step
    dsimp only
    rw [row]
    change (⟨11,overwrite A (A0) (A (A0)),overwrite B5 (B0+1) (B5 (B0+1)),
      (A0)+Motion.stay.delta,(B0+1)+Motion.left.delta⟩ : Configuration 12 a b)=_
    have moveA : (A0)+Motion.stay.delta=A0 :=by simp only [Motion.delta]; omega
    have moveB : (B0+1)+Motion.left.delta=B0 :=by simp only [Motion.delta]; omega
    rw [echo A (A0),echo B5 (B0+1),moveA,moveB]
  have addrZero : c.headB+Int.ofNat 0=B0 :=by
    change c.headB+0=c.headB
    exact Int.add_zero _
  have zeroLease : ownsB B0 :=by
    have h:=(leaseB 0 (by decide)).1
    rw [addrZero] at h
    exact h
  have outEq : out=⟨11,A,B5,A0,B0⟩ :=r11
  have everyVisited (t : Nat) (ht : t≤11) : (R t).state.val=t ∧ ownsA (R t).headA ∧ ownsB (R t).headB := by
    have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 :=by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h|h|h <;> subst t
    · change c.state.val=0 ∧ ownsA c.headA ∧ ownsB c.headB; rw [entry]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0
        omega
      · change A0≤A0+2
        omega
      · exact zeroLease
    · rw [r1]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0-1
        omega
      · change A0-1≤A0+2
        omega
      · exact zeroLease
    · rw [r2]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0-2
        omega
      · change A0-2≤A0+2
        omega
      · exact zeroLease
    · rw [r3]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0-1
        omega
      · change A0-1≤A0+2
        omega
      · exact (leaseB 1 (by decide)).1
    · rw [r4]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0
        omega
      · change A0≤A0+2
        omega
      · exact (leaseB 2 (by decide)).1
    · rw [r5]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0+1
        omega
      · change A0+1≤A0+2
        omega
      · exact (leaseB 3 (by decide)).1
    · rw [r6]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0+2
        omega
      · change A0+2≤A0+2
        omega
      · exact (leaseB 4 (by decide)).1
    · rw [r7]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0+2
        omega
      · change A0+2≤A0+2
        omega
      · exact (leaseB 4 (by decide)).1
    · rw [r8]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0+1
        omega
      · change A0+1≤A0+2
        omega
      · exact (leaseB 3 (by decide)).1
    · rw [r9]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0
        omega
      · change A0≤A0+2
        omega
      · exact (leaseB 2 (by decide)).1
    · rw [r10]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0
        omega
      · change A0≤A0+2
        omega
      · exact (leaseB 1 (by decide)).1
    · rw [r11]
      refine ⟨rfl,leaseA _ ?_ ?_,?_⟩
      · change A0-2≤A0
        omega
      · change A0≤A0+2
        omega
      · exact zeroLease
  have noA (z : Int) (off : z≠c.headA) : A z=c.tapeA z :=by simp [A,overwrite,off]
  have noB (z : Int) (off : z<B0 ∨ B0+4<z) : B5 z=c.tapeB z :=by
    have e0:z≠B0:=by omega
    have e1:z≠B0+1:=by omega
    have e2:z≠B0+2:=by omega
    have e3:z≠B0+3:=by omega
    have e4:z≠B0+4:=by omega
    simp only [B5,B4,B3,B2,B1,overwrite,ite_eq_right e0,ite_eq_right e1,ite_eq_right e2,ite_eq_right e3,ite_eq_right e4]
  refine ⟨everyVisited,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [outEq]
  · rw [outEq]
  · rw [outEq]
  · rw [outEq]
  · intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 :=by omega
    rcases cases with h|h|h|h|h <;> subst i
    · rw [outEq,addrZero]
      change B5 (B0)=put (A (A0-2+Int.ofNat 0)) (c.tapeB (B0)) (decide (0=0)) (if 0=4 then (1:Fin 2) else 0)
      have pos : A0-2+Int.ofNat 0=A0-2 :=by omega
      rw [pos]
      simp [B5,B4,B3,B2,B1,overwrite]
    · rw [outEq]
      change B5 (B0+1)=put (A (A0-2+Int.ofNat 1)) (c.tapeB (B0+1)) (decide (1=0)) (if 1=4 then (1:Fin 2) else 0)
      have pos : A0-2+Int.ofNat 1=A0-1 :=by
        change A0-2+(1:Int)=A0-1
        omega
      rw [pos]
      simp [B5,B4,B3,B2,B1,overwrite]
    · rw [outEq]
      change B5 (B0+2)=put (A (A0-2+Int.ofNat 2)) (c.tapeB (B0+2)) (decide (2=0)) (if 2=4 then (1:Fin 2) else 0)
      have pos : A0-2+Int.ofNat 2=A0 :=by
        change A0-2+(2:Int)=A0
        omega
      rw [pos]
      simp [B5,B4,B3,B2,B1,overwrite]
    · rw [outEq]
      change B5 (B0+3)=put (A (A0-2+Int.ofNat 3)) (c.tapeB (B0+3)) (decide (3=0)) (if 3=4 then (1:Fin 2) else 0)
      have pos : A0-2+Int.ofNat 3=A0+1 :=by
        change A0-2+(3:Int)=A0+1
        omega
      rw [pos]
      simp [B5,B4,B3,B2,B1,overwrite]
    · rw [outEq]
      change B5 (B0+4)=put (A (A0-2+Int.ofNat 4)) (c.tapeB (B0+4)) (decide (4=0)) (if 4=4 then (1:Fin 2) else 0)
      have pos : A0-2+Int.ofNat 4=A0+2 :=by
        change A0-2+(4:Int)=A0+2
        omega
      rw [pos]
      simp [B5,B4,B3,B2,B1,overwrite]
  · intro z off
    rw [outEq]
    exact noA z off
  · intro z off
    rw [outEq]
    exact noB z off
  · intro z no
    rw [outEq]
    apply noA z
    intro eq
    apply no
    rw [eq]
    exact writeMark
  · intro z no
    rw [outEq]
    apply noB z
    by_contra inside
    have lower : B0≤z :=by omega
    have upper : z≤B0+4 :=by omega
    let i:=(z-B0).toNat
    have cast : Int.ofNat i=z-B0 :=Int.toNat_of_nonneg (by omega)
    have cap : i≤4 :=Int.ofNat_le.mp (by
      change Int.ofNat i≤(4:Int)
      rw [cast]
      omega)
    have address : z=B0+Int.ofNat i :=by rw [cast]; omega
    apply no
    rw [address]
    exact (leaseB i cap).2

end TwoTapes.Physical.Preparation
