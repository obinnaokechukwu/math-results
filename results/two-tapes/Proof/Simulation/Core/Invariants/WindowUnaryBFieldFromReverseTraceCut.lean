module

public import WindowUnaryBFieldPaintCore
public import WindowUnaryConsumedScheduleCore
public import WindowUnaryPainterContCore
import WindowUnaryBFieldPaintReplay
import WindowUnaryFramePaintActualReverseTrace

public section

namespace TwoTapes.Physical.Preparation

/-- Measured, actually executed B stripe from a real old prefix
cut. The exact already-verified Fin28 rows are unchanged. This input
form allows a projected old alphabet to be linked without rebuilding
the complete unary-header and bank theory over a wider alphabet. -/
theorem unaryBFieldFromReverseTraceCut {a b pbField : Nat}
    (old : Table 26 a b) (D : UnaryFramePaintCodec b a pbField)
    (original : Configuration 26 a b) (first d : Nat)
    (A B : Int) (positive : 0<d)
    (before : ∀ t : Nat, t<first → (run old original t).state≠25)
    (mode : (run old original first).state=25)
    (atA : (run old original first).headA=unaryCountAddress A (d-1))
    (atB : (run old original first).headB=B)
    (low : ∀ i : Nat, i<d → D.lowB ((run old original first).tapeA
      ((run old original first).headA-Int.ofNat i))=decide (i+1=d))
    (ownsA ownsB writeBField : Int → Prop)
    (frameA : ∀ i : Nat, i<d → ownsA (unaryCountAddress A i))
    (frameB : ∀ i : Nat, i<d → ownsB (unaryCountAddress B i))
    (fieldLease : ∀ i : Nat, i<d → writeBField (unaryCountAddress B i)) :
    let prior := run old original
    let cut := prior first
    let r := run (unaryBFieldPaintTable old D) (unaryBFieldOldCfg original)
    let x := r (first+d)
    (∀ t : Nat, t≤first → r t=unaryBFieldOldCfg (prior t)) ∧
    (∀ t : Nat, t<d → (r (first+t)).state≠27) ∧
    (∀ t : Nat, t≤d → ownsA (r (first+t)).headA ∧ ownsB (r (first+t)).headB ∧
      (r (first+t)).tapeA=cut.tapeA ∧
      ∀ z : Int, D.keepA ((r (first+t)).tapeB z)=D.keepA (cut.tapeB z)) ∧
    x.state=27 ∧ x.headA=A ∧ x.headB=unaryCountAddress B (d-1) ∧
    (∀ i : Nat, i<d → x.tapeB (unaryCountAddress B i)=
      D.stampA (cut.tapeB (unaryCountAddress B i)) (decide (i=0)) (decide (i+1=d))) ∧
    (∀ z : Int, (∀ i : Nat, i<d → z≠unaryCountAddress B i) → x.tapeB z=cut.tapeB z) := by
  intro prior cut r x
  let T := unaryBFieldPaintTable old D
  let seed : Configuration 26 b a := ⟨21,cut.tapeB,cut.tapeA,cut.headB,cut.headA⟩
  let donor := unaryFramePaintTable unaryBFieldDormant D
  have firstProof : ∀ t : Nat, t≤first → r t=unaryBFieldOldCfg (prior t) :=
    unaryBFieldPrior old D original first before
  have ready : r first=unaryBFieldSwapLift seed := by
    have originalPose : r first=unaryBFieldOldCfg cut := firstProof first (Nat.le_refl _)
    rw [originalPose]
    have entryQ : unaryBFieldOldMode cut.state=unaryBFieldDonorMode (21 : Fin 26) := by
      change cut.state=25 at mode
      rw [mode]
      rfl
    change (⟨unaryBFieldOldMode cut.state,cut.tapeA,cut.tapeB,cut.headA,cut.headB⟩ : Configuration 28 a b)=
      ⟨unaryBFieldDonorMode (21 : Fin 26),cut.tapeA,cut.tapeB,cut.headA,cut.headB⟩
    exact congrArg (fun w => (⟨w,cut.tapeA,cut.tapeB,cut.headA,cut.headB⟩ : Configuration 28 a b)) entryQ
  have headA : seed.headA=B := atB
  have headB : seed.headB=unaryCountAddress A (d-1) := atA
  have authentic (i : Nat) (inside : i<d) :
      D.lowB (seed.tapeB (seed.headB-Int.ofNat i))=decide (i+1=d) := by
    exact low i inside
  have readB (i : Nat) (inside : i<d) : ownsB (seed.headA+Int.ofNat i) := by
    rw [headA]
    exact frameB i inside
  have paintB (i : Nat) (inside : i<d) : writeBField (seed.headA+Int.ofNat i) := by
    rw [headA]
    exact fieldLease i inside
  have readA (i : Nat) (inside : i<d) : ownsA (seed.headB-Int.ofNat i) := by
    have sum : d-1-i+i=d-1 := by omega
    have cast : Int.ofNat (d-1-i+i)=Int.ofNat (d-1-i)+Int.ofNat i := Int.natCast_add _ _
    rw [sum] at cast
    have eq : seed.headB-Int.ofNat i=unaryCountAddress A (d-1-i) := by
      rw [headB]
      unfold unaryCountAddress
      rw [cast]
      omega
    rw [eq]
    exact frameA _ (by omega)
  have auditTrace := unaryFramePaintActualReverseTrace unaryBFieldDormant D seed d positive rfl authentic
  have active (i : Nat) (inside : i<d) :
      (run donor seed i).state=21 ∨ (run donor seed i).state=24 := by
    have q : (run donor seed i).state=(if i=0 then 21 else if i=d then 25 else 24) :=
      (auditTrace i (Nat.le_of_lt inside)).1
    rw [q,ite_eq_right (Nat.ne_of_lt inside)]
    by_cases h : i=0
    · exact Or.inl (ite_eq_left h)
    · exact Or.inr (ite_eq_right h)
  have append (u : Configuration 28 a b) (i j : Nat) :
      run T u (i+j)=run T (run T u i) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step T (run T u (i+j))=step T (run T (run T u i) j)
      rw [ih]
  have splice (t : Nat) (ht : t≤d) :
      r (first+t)=unaryBFieldSwapLift (run donor seed t) :=
    ((append (unaryBFieldOldCfg original) first t).trans
      (congrArg (fun y : Configuration 28 a b => run T y t) ready)).trans
        (unaryBFieldDonorReplay old D seed d active t ht)
  have donorHold (t : Nat) (ht : t≤d) :
      let y := run donor seed t
      ownsA y.headB ∧ ownsB y.headA ∧ y.tapeB=seed.tapeB ∧
      (∀ z, D.keepA (y.tapeA z)=D.keepA (seed.tapeA z)) := by
    intro y
    let k := if t=d then d-1 else t
    have hk : k<d := by
      unfold k
      split <;> omega
    obtain ⟨_,bAt,aAt,tapeA,ink,outside⟩ := auditTrace t ht
    have aPose : y.headB=seed.headB-Int.ofNat k := aAt
    have bPose : y.headA=seed.headA+Int.ofNat k := bAt
    refine ⟨aPose.symm ▸ readA k hk,bPose.symm ▸ readB k hk,tapeA,?_⟩
    intro z
    by_cases wrote : ∃ j<t, z=seed.headA+Int.ofNat j
    · obtain ⟨j,hj,eq⟩ := wrote
      rw [eq]
      have written : y.tapeA (seed.headA+Int.ofNat j)=
          D.stampA (seed.tapeA (seed.headA+Int.ofNat j)) (decide (j=0)) (decide (j+1=d)) := ink j hj
      rw [written]
      exact D.wroteKeep _ _ _
    · have keep : y.tapeA z=seed.tapeA z := outside z (fun j hj eq => wrote ⟨j,hj,eq⟩)
      rw [keep]
  obtain ⟨qFinal,aFinal,bFinal,_,ink,outside⟩ := auditTrace d (Nat.le_refl _)
  have done : (run donor seed d).state=25 := by
    have q : (run donor seed d).state=(if d=0 then 21 else if d=d then 25 else 24) := qFinal
    rw [q,ite_eq_right (by omega : d≠0),ite_eq_left (Eq.refl d)]
  have endB : (run donor seed d).headA=seed.headA+Int.ofNat (d-1) := by
    change (run donor seed d).headA=seed.headA+Int.ofNat (if d=d then d-1 else d) at aFinal
    rw [ite_eq_left (Eq.refl d)] at aFinal
    exact aFinal
  have endA : (run donor seed d).headB=seed.headB-Int.ofNat (d-1) := by
    change (run donor seed d).headB=seed.headB-Int.ofNat (if d=d then d-1 else d) at bFinal
    rw [ite_eq_left (Eq.refl d)] at bFinal
    exact bFinal
  refine ⟨firstProof,?_,?_,?_⟩
  · intro t ht
    rw [splice t (Nat.le_of_lt ht)]
    change unaryBFieldDonorMode (run donor seed t).state≠27
    rcases active t ht with q | q <;> rw [q] <;> decide
  · intro t ht
    rw [splice t ht]
    exact donorHold t ht
  · have finish : x=unaryBFieldSwapLift (run donor seed d) := splice d (Nat.le_refl _)
    rw [finish]
    refine ⟨?_,?_,?_,?_,?_⟩
    · change unaryBFieldDonorMode (run donor seed d).state=27
      have q : (run donor seed d).state=25 := done
      exact (congrArg unaryBFieldDonorMode q).trans
        (show unaryBFieldDonorMode (25 : Fin 26)=27 from rfl)
    · have p : (run donor seed d).headB=seed.headB-Int.ofNat (d-1) := endA
      rw [headB] at p
      unfold unaryCountAddress at p
      change (run donor seed d).headB=A
      omega
    · have p : (run donor seed d).headA=seed.headA+Int.ofNat (d-1) := endB
      rw [headA] at p
      exact p
    · intro i hi
      have current := ink i hi
      change (run donor seed d).tapeA (seed.headA+Int.ofNat i)=
        D.stampA (seed.tapeA (seed.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=d)) at current
      rw [headA] at current
      exact current
    · intro z off
      exact outside z (fun i hi => by rw [headA]; exact off i hi)

end TwoTapes.Physical.Preparation
