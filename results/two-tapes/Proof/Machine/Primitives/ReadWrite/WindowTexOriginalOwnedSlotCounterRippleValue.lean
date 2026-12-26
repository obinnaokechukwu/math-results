module
public import WindowTexOriginalOwnedSlotCounterAdvanceRows

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texSlotCounterValue : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, word => (if word 0 then 1 else 0) + 2*texSlotCounterValue n (fun i => word (i+1))

def texSlotCounterRipple (word : Nat → Bool) (initial : Bool) : Nat → Bool
  | 0 => initial
  | n+1 => texSlotCounterCarry (texSlotCounterRipple word initial n) (word n)

theorem texSlotCounterRippleShift (word : Nat → Bool) (initial : Bool) (n : Nat) :
    texSlotCounterRipple word initial (n+1)=
      texSlotCounterRipple (fun i => word (i+1)) (texSlotCounterCarry initial (word 0)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change texSlotCounterCarry (texSlotCounterRipple word initial (n+1)) (word (n+1)) =
      texSlotCounterCarry
        (texSlotCounterRipple (fun i => word (i+1)) (texSlotCounterCarry initial (word 0)) n)
        (word (n+1))
    exact congrArg (fun v => texSlotCounterCarry v (word (n+1))) ih

theorem texSlotCounterValueBound (n : Nat) (word : Nat → Bool) :
    texSlotCounterValue n word < 2^n := by
  induction n generalizing word with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have tail := ih (fun i => word (i+1))
    rw [texSlotCounterValue, Nat.pow_succ]
    have digit : (if word 0 then 1 else 0 : Nat)≤1 := by cases word 0 <;> decide
    omega

theorem texSlotCounterRippleValue (n : Nat) (word : Nat → Bool) (initial : Bool) :
    texSlotCounterValue n
        (fun i => texSlotCounterSum (texSlotCounterRipple word initial i) (word i)) +
      2^n*(if texSlotCounterRipple word initial n then 1 else 0) =
    texSlotCounterValue n word+(if initial then 1 else 0) := by
  induction n generalizing word initial with
  | zero =>
    simp [texSlotCounterValue,texSlotCounterRipple]
    rfl
  | succ n ih =>
    let next := texSlotCounterCarry initial (word 0)
    let tail := fun i => word (i+1)
    have smaller := ih tail next
    have head := texSlotCounterAdvanceConservation initial (word 0)
    rw [Nat.pow_succ,texSlotCounterValue,texSlotCounterValue]
    have shift : (fun i => texSlotCounterSum (texSlotCounterRipple word initial (i+1)) (word (i+1))) =
        (fun i => texSlotCounterSum (texSlotCounterRipple tail next i) (tail i)) := by
      funext i
      rw [texSlotCounterRippleShift]
    rw [shift,texSlotCounterRippleShift]
    change (if texSlotCounterSum initial (word 0) then 1 else 0) +
        2*texSlotCounterValue n (fun i => texSlotCounterSum (texSlotCounterRipple tail next i) (tail i)) +
        (2^n*2)*(if texSlotCounterRipple tail next n then 1 else 0) =
      (if word 0 then 1 else 0)+2*texSlotCounterValue n tail+(if initial then 1 else 0)
    change (if texSlotCounterSum initial (word 0) then 1 else 0) +
        2*(if next then 1 else 0)=(if initial then 1 else 0)+(if word 0 then 1 else 0) at head
    cases h : texSlotCounterRipple tail next n <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,
      Nat.mul_zero,Nat.mul_one] at smaller ⊢ <;> omega

theorem texSlotCounterOverflowIffAllOnes (n : Nat) (word : Nat → Bool) :
    texSlotCounterRipple word true n=true ↔ ∀ i<n, word i=true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi
      exact False.elim (Nat.not_lt_zero i hi)
    · intro _
      rfl
  | succ n ih =>
    change texSlotCounterRipple word true n && word n = true ↔ _
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h, last⟩ i hi
      by_cases atLast : i=n
      · rw [atLast]
        exact last
      · exact h i (by omega)
    · intro all
      exact ⟨fun i hi => all i (by omega),all n (Nat.lt_succ_self _)⟩

theorem texSlotCounterOverflowIffLastValue (n : Nat) (word : Nat → Bool) :
    texSlotCounterRipple word true n=true ↔ texSlotCounterValue n word+1=2^n := by
  have identity := texSlotCounterRippleValue n word true
  let result := fun i => texSlotCounterSum (texSlotCounterRipple word true i) (word i)
  have bound := texSlotCounterValueBound n word
  have resultBound := texSlotCounterValueBound n result
  change texSlotCounterValue n result+
    2^n*(if texSlotCounterRipple word true n then 1 else 0)=texSlotCounterValue n word+1 at identity
  cases h : texSlotCounterRipple word true n
  · simp only [h,Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.add_zero] at identity
    constructor
    · intro bad
      cases bad
    · intro last
      omega
  · simp only [h,ite_true,Nat.mul_one] at identity
    constructor
    · intro _
      omega
    · intro _
      rfl

end TwoTapes.Physical.Preparation
