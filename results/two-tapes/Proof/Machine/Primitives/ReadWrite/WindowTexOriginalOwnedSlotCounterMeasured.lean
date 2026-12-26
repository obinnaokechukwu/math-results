module
public import WindowTexOriginalOwnedSlotCounterMeasuredForward
public import WindowTexOriginalOwnedSlotCounterMeasuredReverse

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact run contract for the six literal counter modes. The caller supplies
a genuinely delimited writable arithmetic field, not a bound alone.
The table takes neither the width nor the value as a transition parameter. -/
theorem texSlotCounterAdvanceMeasured {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (c : Configuration 6 a b)
    (u : Nat) (positive : 0<u) (start : c.state=0)
    (ownsA ownsB scratchB : Int → Prop) (parked : ownsA c.headA)
    (lease : ∀ i<u, ownsB (c.headB+Int.ofNat i) ∧ scratchB (c.headB+Int.ofNat i))
    (marks : ∀ i<u, let y := c.tapeB (c.headB+Int.ofNat i)
      F.lo y=decide (i=0) ∧ F.hi y=decide (i+1=u)) :
    let R := run (texSlotCounterAdvanceTable F) c
    let word := fun i => F.digit (c.tapeB (c.headB+Int.ofNat i))
    let overflow := texSlotCounterRipple word true u
    let updated := fun i => texSlotCounterSum (texSlotCounterRipple word true i) (word i)
    (∀ j<u,
      (R j).state=(if texSlotCounterRipple word true j then 0 else 1) ∧
      (R j).headB=c.headB+Int.ofNat j ∧
      (∀ i<j, F.digit ((R j).tapeB (c.headB+Int.ofNat i))=updated i) ∧
      (∀ i, j≤i → (R j).tapeB (c.headB+Int.ofNat i)=c.tapeB (c.headB+Int.ofNat i))) ∧
    (∀ j<u,
      (R (u+j)).state=(if overflow then 3 else 2) ∧
      (R (u+j)).headB=c.headB+Int.ofNat (u-1-j) ∧
      (R (u+j)).tapeB=(R u).tapeB) ∧
    (∀ j<2*u, (R j).state≠4 ∧ (R j).state≠5) ∧
    (R (2*u)).state=(if overflow then 5 else 4) ∧
    (R (2*u)).headB=c.headB ∧
    (∀ j≤2*u, (R j).headA=c.headA ∧ (R j).tapeA=c.tapeA ∧
      ownsA (R j).headA ∧ ownsB (R j).headB) ∧
    (∀ j<u, scratchB (R j).headB) ∧
    (∀ j≤2*u, ∀ z, F.oldWord ((R j).tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ j≤2*u, ∀ z, (∀ i<u, z≠c.headB+Int.ofNat i) →
      (R j).tapeB z=c.tapeB z) ∧
    (∀ i<u, let y := (R (2*u)).tapeB (c.headB+Int.ofNat i)
      F.digit y=updated i ∧ F.lo y=decide (i=0) ∧ F.hi y=decide (i+1=u)) ∧
    ((R (2*u)).state=5 ↔ texSlotCounterValue u word+1=2^u) := by
  intro R word overflow updated
  have f := texSlotCounterAdvanceMeasuredForward F c u positive start ownsA ownsB scratchB
    parked lease (fun i hi => (marks i hi).2)
  let turn := R u
  have fU := f u (Nat.le_refl _)
  have modeU : turn.state=(if overflow then 3 else 2) :=
    fU.1.trans (ite_eq_left rfl)
  have high : turn.headB=c.headB+Int.ofNat (u-1) := by
    simpa only [Nat.min_eq_right (Nat.sub_le _ _)] using fU.2.2.2.2.1
  have written (i : Nat) (hi : i<u) :
      turn.tapeB (c.headB+Int.ofNat i)=F.put (c.tapeB (c.headB+Int.ofNat i)) (updated i) :=
    fU.2.2.2.2.2.2.2.1 i hi
  have outside (z : Int) (hz : ∀ i<u, z≠c.headB+Int.ofNat i) :
      turn.tapeB z=c.tapeB z := fU.2.2.2.2.2.2.2.2 z hz
  have atA : turn.headA=c.headA := fU.2.1
  have tapeA : turn.tapeA=c.tapeA := fU.2.2.1
  have lowMark (i : Nat) (hi : i<u) :
      F.lo (turn.tapeB (c.headB+Int.ofNat i))=decide (i=0) := by
    rw [written i hi,F.loPut]
    exact (marks i hi).1
  obtain ⟨previous,modeStop,headStop,visits⟩ :=
    texSlotCounterAdvanceMeasuredReverse F turn c.headB u positive overflow modeU high ownsA ownsB
      (atA.symm ▸ parked) (fun i hi => (lease i hi).1) lowMark
  have after (j : Nat) : R (u+j)=run (texSlotCounterAdvanceTable F) turn j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change step (texSlotCounterAdvanceTable F) (R (u+j))=_
      rw [ih]
      rfl
  have lastTape : (R (2*u)).tapeB=turn.tapeB := by
    rw [show 2*u=u+u by omega,after u]
    exact (visits u (Nat.le_refl _)).2.2.1
  have lastMode : (R (2*u)).state=(if overflow then 5 else 4) := by
    rw [show 2*u=u+u by omega,after u]
    exact modeStop
  have addrInject (i j : Nat) :
      c.headB+Int.ofNat i=c.headB+Int.ofNat j → i=j := by
    intro h
    exact Int.ofNat_inj.mp (Int.add_left_cancel h)
  refine ⟨?_,?_,?_,lastMode,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    have h := f j (Nat.le_of_lt hj)
    refine ⟨h.1.trans (ite_eq_right (Nat.ne_of_lt hj)),?_,?_,?_⟩
    · simpa only [Nat.min_eq_left (show j≤u-1 by omega)] using h.2.2.2.2.1
    · intro i hi
      rw [h.2.2.2.2.2.2.2.1 i hi]
      exact F.digitPut _ _
    · intro i hi
      apply h.2.2.2.2.2.2.2.2
      intro k hk same
      have eq := addrInject i k same
      omega
  · intro j hj
    rw [after j]
    exact ⟨previous j hj,(visits j (Nat.le_of_lt hj)).2.2.2.1,
      (visits j (Nat.le_of_lt hj)).2.2.1⟩
  · intro j hj
    by_cases early : j<u
    · have state := (f j (Nat.le_of_lt early)).1.trans (ite_eq_right (Nat.ne_of_lt early))
      rw [state]
      cases texSlotCounterRipple word true j <;> decide
    · let i := j-u
      have time : u+i=j := by dsimp [i]; omega
      have short : i<u := by dsimp [i]; omega
      rw [← time,after i,previous i short]
      cases overflow <;> decide
  · rw [show 2*u=u+u by omega,after u]
    exact headStop
  · intro j hj
    by_cases early : j≤u
    · have h := f j early
      exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩
    · let i := j-u
      have time : u+i=j := by dsimp [i]; omega
      have within : i≤u := by dsimp [i]; omega
      rw [← time,after i]
      obtain ⟨head,hold,_,_,ownA,ownB⟩ := visits i within
      exact ⟨head.trans atA,hold.trans tapeA,ownA,ownB⟩
  · intro j hj
    exact (f j (Nat.le_of_lt hj)).2.2.2.2.2.2.1 hj
  · intro j hj z
    classical
    by_cases early : j≤u
    · have h := f j early
      by_cases cell : ∃ i<j, z=c.headB+Int.ofNat i
      · obtain ⟨i,hi,rfl⟩ := cell
        rw [h.2.2.2.2.2.2.2.1 i hi]
        exact F.oldPut _ _
      · rw [h.2.2.2.2.2.2.2.2 z]
        exact fun i hi eq => cell ⟨i,hi,eq⟩
    · let i := j-u
      have time : u+i=j := by dsimp [i]; omega
      have within : i≤u := by dsimp [i]; omega
      rw [← time,after i,(visits i within).2.2.1]
      by_cases cell : ∃ k<u, z=c.headB+Int.ofNat k
      · obtain ⟨k,hk,rfl⟩ := cell
        rw [written k hk]
        exact F.oldPut _ _
      · rw [outside z]
        exact fun k hk eq => cell ⟨k,hk,eq⟩
  · intro j hj z hz
    by_cases early : j≤u
    · exact (f j early).2.2.2.2.2.2.2.2 z (fun i hi => hz i (lt_of_lt_of_le hi early))
    · let i := j-u
      have time : u+i=j := by dsimp [i]; omega
      have within : i≤u := by dsimp [i]; omega
      rw [← time,after i,(visits i within).2.2.1]
      exact outside z hz
  · intro i hi
    rw [lastTape,written i hi]
    exact ⟨F.digitPut _ _,(F.loPut _ _).trans (marks i hi).1,(F.hiPut _ _).trans (marks i hi).2⟩
  · rw [lastMode]
    have flag : (if overflow then (5 : Fin 6) else 4)=5 ↔ overflow=true := by
      cases overflow <;> decide
    exact flag.trans (texSlotCounterOverflowIffLastValue u word)

end TwoTapes.Physical.Preparation
