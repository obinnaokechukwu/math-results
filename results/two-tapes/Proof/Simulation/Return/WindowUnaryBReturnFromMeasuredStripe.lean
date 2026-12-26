module

public import WindowUnaryBReturnCore
public import WindowUnaryConsumedCore
import WindowUnaryBReturnLocal
import WindowUnaryBReturnReplay

public section

namespace TwoTapes.Physical.Preparation

/-- An actual measured B return and first q28, from the same prefix
and its first physically attained q27. The cut poses/guide are
typed outputs of the physical stripe author, not assumptions on
a future run. The established stripe lease suffices. -/
theorem unaryBReturnFromMeasuredStripe {a b : Nat}
    (old : Table 28 a b) (isLow : Fin b → Bool)
    (initialOld : Configuration 28 a b) (first L : Nat) (A B : Int)
    (positive : 0<L) (firstOld : ∀ t : Nat, t<first → (run old initialOld t).state≠27)
    (done : (run old initialOld first).state=27)
    (aAt : (run old initialOld first).headA=A)
    (bAt : (run old initialOld first).headB=unaryCountAddress B (L-1))
    (stripe : ∀ i : Nat, i<L → isLow ((run old initialOld first).tapeB (unaryCountAddress B i))=decide (i=0))
    (ownsA ownsB : Int → Prop)
    (frameA : ownsA (unaryCountAddress A 0))
    (frameB : ∀ i : Nat, i<L → ownsB (unaryCountAddress B i)) :
    let boundary := run old initialOld first
    let r := run (unaryBReturnTable old isLow) (unaryBReturnOldCfg initialOld)
    (∀ t : Nat, t≤first → r t=unaryBReturnOldCfg (run old initialOld t)) ∧
    (∀ t : Nat, t≤L →
      let x := r (first+t)
      x=⟨(if t=L then 28 else 27),boundary.tapeA,boundary.tapeB,A,
        unaryCountAddress B (L-1-t)⟩ ∧ ownsA x.headA ∧ ownsB x.headB) ∧
    r (first+L)=⟨28,boundary.tapeA,boundary.tapeB,A,B⟩ := by
  intro boundary r
  let T := unaryBReturnTable old isLow
  have priorFull : ∀ t : Nat, t≤first → r t=unaryBReturnOldCfg (run old initialOld t) :=
    unaryBReturnOriginal old isLow initialOld first firstOld
  let seed := unaryBReturnOldCfg boundary
  have atA : seed.headA=A := aAt
  have atB : seed.headB=unaryCountAddress B (L-1) := bAt
  have q : seed.state=27 := by
    change unaryBReturnOldMode boundary.state=27
    have endMode : boundary.state=27 := done
    rw [endMode]
    rfl
  have low (i : Nat) (hi : i<L) :
      isLow (seed.tapeB (unaryCountAddress B i))=decide (i=0) := by
    exact stripe i hi
  have zero : unaryCountAddress A 0=A := by
    change A+Int.ofNat 0=A
    rw [show Int.ofNat 0=0 from rfl,Int.add_zero]
  have inA : ownsA seed.headA := by
    rw [atA,← zero]
    exact frameA
  have inB (i : Nat) (hi : i<L) := frameB i hi
  have measured := unaryBReturnLocal old isLow L B seed positive q atB low
    ownsA ownsB inA inB
  have append (v : Configuration 29 a b) (i j : Nat) :
      run T v (i+j)=run T (run T v i) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (run T v (i+j))=step T (run T (run T v i) j)
      rw [ih]
  have junction (t : Nat) : r (first+t)=run T seed t :=
    (append (unaryBReturnOldCfg initialOld) first t).trans
      (congrArg (fun v : Configuration 29 a b => run T v t) (priorFull first (Nat.le_refl _)))
  have returned (t : Nat) (ht : t≤L) :
      (r (first+t)=⟨(if t=L then 28 else 27),boundary.tapeA,boundary.tapeB,A,
          unaryCountAddress B (L-1-t)⟩) ∧
      ownsA (r (first+t)).headA ∧ ownsB (r (first+t)).headB := by
    rw [junction t]
    have fact := (measured t ht).1
    have pose : run T seed t=⟨(if t=L then 28 else 27),boundary.tapeA,boundary.tapeB,
        seed.headA,unaryCountAddress B (L-1-t)⟩ := fact
    rw [atA] at pose
    exact ⟨pose,(measured t ht).2⟩
  refine ⟨priorFull,returned,?_⟩
  have endPose := (returned L (Nat.le_refl _)).1
  rw [ite_eq_left (Eq.refl L),show L-1-L=0 by omega] at endPose
  have startB : unaryCountAddress B 0=B := by
    change B+Int.ofNat 0=B
    rw [show Int.ofNat 0=0 from rfl,Int.add_zero]
  rwa [startB] at endPose

end TwoTapes.Physical.Preparation
