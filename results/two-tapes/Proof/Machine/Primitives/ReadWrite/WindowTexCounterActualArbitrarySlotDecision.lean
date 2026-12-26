module
public import WindowTexOriginalOwnedSlotCounterMeasured

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texSlotCounterValueCongr (n : Nat) (x y : Nat → Bool)
    (agree : ∀ i<n, x i=y i) : texSlotCounterValue n x=texSlotCounterValue n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have tail : texSlotCounterValue n (fun i => x (i+1))=texSlotCounterValue n (fun i => y (i+1)) :=
      ih _ _ (fun i hi => agree (i+1) (Nat.succ_lt_succ hi))
    rw [texSlotCounterValue,texSlotCounterValue,agree 0 (Nat.zero_lt_succ _),tail]

/-- Measured counter result for arbitrary runtime slot index j. The two
literal terminal modes are an actual arithmetic branch, not supplied by
an outer scheduler. The full updated field encodes j+1 or zero; the
operational word is decoded only in the proof. -/
theorem texSlotCounterActualSlotDecision {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (c : Configuration 6 a b)
    (u j : Nat) (positive : 0<u) (start : c.state=0)
    (index : texSlotCounterValue u (fun i => F.digit (c.tapeB (c.headB+Int.ofNat i)))=j)
    (ownsA ownsB scratchB : Int → Prop) (parked : ownsA c.headA)
    (lease : ∀ i<u, ownsB (c.headB+Int.ofNat i) ∧ scratchB (c.headB+Int.ofNat i))
    (marks : ∀ i<u, let y := c.tapeB (c.headB+Int.ofNat i)
      F.lo y=decide (i=0) ∧ F.hi y=decide (i+1=u)) :
    let R := run (texSlotCounterAdvanceTable F) c
    let y := R (2*u)
    let out := fun i => F.digit (y.tapeB (c.headB+Int.ofNat i))
    j<2^u ∧ y.headB=c.headB ∧
    (∀ t<2*u, (R t).state≠4 ∧ (R t).state≠5) ∧
    (j+1<2^u → y.state=4 ∧ texSlotCounterValue u out=j+1) ∧
    (j+1=2^u → y.state=5 ∧ texSlotCounterValue u out=0) := by
  intro R y out
  let word := fun i => F.digit (c.tapeB (c.headB+Int.ofNat i))
  let overflow := texSlotCounterRipple word true u
  let updated := fun i => texSlotCounterSum (texSlotCounterRipple word true i) (word i)
  obtain ⟨_forward,_reverse,early,mode,headB,_visits,_writes,_project,_outside,placed,last⟩ :=
    texSlotCounterAdvanceMeasured F c u positive start ownsA ownsB scratchB parked lease marks
  have val : texSlotCounterValue u word=j := index
  have bound := texSlotCounterValueBound u word
  rw [val] at bound
  have wrote : texSlotCounterValue u out=texSlotCounterValue u updated :=
    texSlotCounterValueCongr u out updated (fun i hi => (placed i hi).1)
  have arith := texSlotCounterRippleValue u word true
  change texSlotCounterValue u updated+(2^u)*(if overflow then 1 else 0)=texSlotCounterValue u word+1 at arith
  rw [val,← wrote] at arith
  refine ⟨bound,headB,early,?_,?_⟩
  · intro below
    have no : overflow=false := by
      cases h : overflow
      · rfl
      · have hit := (texSlotCounterOverflowIffLastValue u word).1 h
        rw [val] at hit
        omega
    have realMode : y.state=(if overflow then 5 else 4) := mode
    rw [no,ite_eq_right (by decide : ¬false=true)] at realMode arith
    exact ⟨realMode,by omega⟩
  · intro equal
    have yes : overflow=true := (texSlotCounterOverflowIffLastValue u word).2 (by rw [val]; exact equal)
    have realMode : y.state=5 := last.2 (by rw [val]; exact equal)
    rw [yes,ite_eq_left rfl] at arith
    exact ⟨realMode,by omega⟩

end TwoTapes.Physical.Preparation
