module
public import WindowTexOriginalOwnedSlotCounterAdvanceRows
public import WindowTexOriginalOwnedSlotCounterRippleValue

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Forward width trace for the real carry bank. The last write holds B
at the high digit and records overflow in the selected reverse mode. -/
theorem texSlotCounterAdvanceMeasuredForward {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (c : Configuration 6 a b)
    (u : Nat) (positive : 0<u) (start : c.state=0)
    (ownsA ownsB scratchB : Int → Prop) (parked : ownsA c.headA)
    (lease : ∀ i<u, ownsB (c.headB+Int.ofNat i) ∧ scratchB (c.headB+Int.ofNat i))
    (marks : ∀ i<u, F.hi (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=u)) :
    let R := run (texSlotCounterAdvanceTable F) c
    let word := fun i => F.digit (c.tapeB (c.headB+Int.ofNat i))
    let carry := texSlotCounterRipple word true
    let updated := fun i => texSlotCounterSum (carry i) (word i)
    ∀ t≤u,
      let y := R t
      y.state=(if t=u then (if carry t then 3 else 2) else (if carry t then 0 else 1)) ∧
      y.headA=c.headA ∧ y.tapeA=c.tapeA ∧ ownsA y.headA ∧
      y.headB=c.headB+Int.ofNat (min t (u-1)) ∧ ownsB y.headB ∧
      (t<u → scratchB y.headB) ∧
      (∀ i<t, y.tapeB (c.headB+Int.ofNat i)=F.put (c.tapeB (c.headB+Int.ofNat i)) (updated i)) ∧
      (∀ z, (∀ i<t, z≠c.headB+Int.ofNat i) → y.tapeB z=c.tapeB z) := by
  intro R word carry updated t bound
  let addr := fun i : Nat => c.headB+Int.ofNat i
  have addrInject : Function.Injective addr := by
    intro i j eq
    change c.headB+Int.ofNat i=c.headB+Int.ofNat j at eq
    exact Int.ofNat_inj.mp (Int.add_left_cancel eq)
  have plainNext (i : Nat) : addr i+1=addr (i+1) := by
    change (c.headB+Int.ofNat i)+1=c.headB+Int.ofNat (i+1)
    have plus : Int.ofNat (i+1)=Int.ofNat i+(1 : Int) := Int.natCast_add i 1
    rw [plus,Int.add_assoc]
  have hold {n : Nat} (tape : Int → Fin n) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z
    · subst i
      simp [overwrite]
    · simp [overwrite,eq]
  have frames (t : Nat) (ht : t≤u) :
      let y := R t
      y.state=(if t=u then (if carry t then 3 else 2) else (if carry t then 0 else 1)) ∧
      y.headA=c.headA ∧ y.tapeA=c.tapeA ∧ y.headB=addr (min t (u-1)) ∧
      (∀ i<t, y.tapeB (addr i)=F.put (c.tapeB (addr i)) (updated i)) ∧
      (∀ z, (∀ i<t, z≠addr i) → y.tapeB z=c.tapeB z) := by
    induction t with
    | zero =>
      have state : (R 0).state=(if 0=u then (if carry 0 then 3 else 2) else (if carry 0 then 0 else 1)) := by
        rw [ite_eq_right (Nat.ne_of_lt positive)]
        exact start
      refine ⟨state,rfl,rfl,?_,fun i hi => False.elim (Nat.not_lt_zero i hi),fun _ _ => rfl⟩
      change c.headB=addr _
      simp [addr]
    | succ t ih =>
      have lt : t<u := Nat.lt_of_succ_le ht
      let x := R t
      obtain ⟨mode,atA,oldA,atB,prior,outside⟩ := ih (Nat.le_of_lt lt)
      have mid : min t (u-1)=t := Nat.min_eq_left (by omega)
      have here : x.headB=addr t := by simpa only [mid] using atB
      have oldCell : x.tapeB (addr t)=c.tapeB (addr t) :=
        outside _ (fun i hi eq => (Nat.ne_of_gt hi) (addrInject eq))
      have mode' : x.state=(if carry t then 0 else 1) := mode.trans (ite_eq_right (Nat.ne_of_lt lt))
      have forward : x.state=0 ∨ x.state=1 := by
        cases h : carry t <;> simp [mode',h]
      have carryRead : decide (x.state=0)=carry t := by
        cases h : carry t <;> simp [mode',h]
      have row : texSlotCounterAdvanceTable F x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          ⟨if t+1=u then (if carry (t+1) then 3 else 2) else (if carry (t+1) then 0 else 1),
            x.tapeA x.headA,F.put (c.tapeB (addr t)) (updated t),.stay,
            if t+1=u then .stay else .right⟩ := by
        rw [texSlotCounterAdvanceForward F _ _ _ forward]
        rw [carryRead,here,oldCell]
        have last : F.hi (c.tapeB (addr t))=decide (t+1=u) := marks t lt
        rw [last]
        have flip : texSlotCounterCarry (carry t) (F.digit (c.tapeB (addr t)))=carry (t+1) := rfl
        have written : texSlotCounterSum (carry t) (F.digit (c.tapeB (addr t)))=updated t := rfl
        rw [flip,written]
        simp only [decide_eq_true_eq]
      have nextB : x.headB+(if t+1=u then Motion.stay else Motion.right).delta=addr (min (t+1) (u-1)) := by
        rw [here]
        by_cases last : t+1=u
        · have m : min (t+1) (u-1)=t := (Nat.min_eq_right (by omega)).trans (by omega)
          rw [ite_eq_left last,m]
          exact Int.add_zero _
        · have m : min (t+1) (u-1)=t+1 := Nat.min_eq_left (by omega)
          rw [ite_eq_right last,m]
          exact plainNext t
      have stepEq : R (t+1)=
          ⟨if t+1=u then (if carry (t+1) then 3 else 2) else (if carry (t+1) then 0 else 1),
            c.tapeA,overwrite x.tapeB (addr t) (F.put (c.tapeB (addr t)) (updated t)),
            c.headA,addr (min (t+1) (u-1))⟩ := by
        change step (texSlotCounterAdvanceTable F) x=_
        unfold step
        dsimp only
        have holdA : x.headA=c.headA := atA
        rw [row,hold,oldA,nextB,here]
        simp only [Motion.delta,Int.add_zero]
        rw [holdA]
      rw [stepEq]
      refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
      · intro i hi
        change overwrite x.tapeB (addr t) (F.put (c.tapeB (addr t)) (updated t)) (addr i)=_
        by_cases on : i=t
        · subst i
          simp [overwrite]
        · have away : addr i≠addr t := fun h => on (addrInject h)
          simpa [overwrite,away] using prior i (by omega)
      · intro z away
        change overwrite x.tapeB (addr t) (F.put (c.tapeB (addr t)) (updated t)) z=_
        have notAt := away t (Nat.lt_succ_self _)
        simpa [overwrite,notAt] using outside z (fun i hi => away i (Nat.lt_succ_of_lt hi))
  obtain ⟨mode,atA,tapeA,atB,inside,outside⟩ := frames t bound
  have minInside : min t (u-1)<u :=
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt positive (by decide : 0<(1 : Nat)))
  refine ⟨mode,atA,tapeA,atA.symm ▸ parked,atB,?_,?_,inside,outside⟩
  · rw [atB]
    exact (lease _ minInside).1
  · intro _
    rw [atB]
    exact (lease _ minInside).2

end TwoTapes.Physical.Preparation
