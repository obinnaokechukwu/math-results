module

public import FairPrefixMaskRep

@[expose] public section

namespace FairPrefixMasks

/-- Read the actual first `n` binary coordinates. After they have all been
fixed, test the row using an arbitrary all-false tail. -/
def tabulatePrefix : (n : Nat) → ((Nat → Bool) → Bool) → Mask n
  | 0, f => .leaf (f (fun _ => false))
  | n + 1, f =>
    .fork (tabulatePrefix n (fun x => f (prependBit false x)))
      (tabulatePrefix n (fun x => f (prependBit true x)))

/-- The arbitrary terminal tail does not matter for a predicate local to the
literal `n` prefix. Both branches keep the original coordinate order. -/
theorem eval_tabulatePrefix_of_locality :
    ∀ (n : Nat) (f : (Nat → Bool) → Bool) (x : Nat → Bool),
      (∀ a b, (∀ j, j < n → a j = b j) → f a = f b) →
      eval (tabulatePrefix n f) x 0 = f x := by
  intro n
  induction n with
  | zero =>
      intro f x locality
      change f (fun _ => false) = f x
      exact locality (fun _ => false) x (fun j inside => (Nat.not_lt_zero j inside).elim)
  | succ n ih =>
      intro f x locality
      let tail : Nat → Bool := fun j => x (j+1)
      have glue : prependBit (x 0) tail = x := by
        funext j
        cases j <;> rfl
      have branch (bit : Bool) (a b : Nat → Bool)
          (same : ∀ j, j < n → a j = b j) :
          f (prependBit bit a) = f (prependBit bit b) := by
        apply locality
        intro j inside
        cases j with
        | zero => rfl
        | succ j => exact same j (Nat.lt_of_succ_lt_succ inside)
      have rebuilt (bit : Bool) :
          eval (tabulatePrefix (n+1) f) (prependBit bit tail) 0 =
            f (prependBit bit tail) := by
        cases bit with
        | false =>
            rw [tabulatePrefix, eval_fork_prepend_false]
            exact ih (fun t => f (prependBit false t)) tail (branch false)
        | true =>
            rw [tabulatePrefix, eval_fork_prepend_true]
            exact ih (fun t => f (prependBit true t)) tail (branch true)
      calc
        eval (tabulatePrefix (n+1) f) x 0 =
            eval (tabulatePrefix (n+1) f) (prependBit (x 0) tail) 0 :=
          congrArg (fun t : Nat → Bool => eval (tabulatePrefix (n+1) f) t 0) glue.symm
        _ = f (prependBit (x 0) tail) := rebuilt (x 0)
        _ = f x := congrArg f glue

end FairPrefixMasks
