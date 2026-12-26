module

public import FiniteCountAlgebra
public import UniformFiber
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! The exact bit-word/agreement-set correspondence for one fixed guess. -/

namespace TwoTapes.WindowList

private def agreementSet {v : Nat} (p x : Bits v) : Finset (Fin v) :=
  Finset.univ.filter fun i => p i = x i

private def assignmentFor {v : Nat} (p : Bits v) (A : Finset (Fin v)) : Bits v :=
  fun i => if i ∈ A then p i else !(p i)

/-- For fixed proposed bits, each agreement set identifies one observed
assignment, by flipping the remaining proposed bits. -/
private def agreementEquiv {v : Nat} (p : Bits v) : Bits v ≃ Finset (Fin v) where
  toFun := agreementSet p
  invFun := assignmentFor p
  left_inv := by
    intro x
    funext i
    cases hp : p i <;> cases hx : x i <;> simp [assignmentFor, agreementSet, hp, hx]
  right_inv := by
    intro A
    ext i
    by_cases hi : i ∈ A
    · simp [assignmentFor, agreementSet, hi]
    · simp [assignmentFor, agreementSet, hi]

private theorem agreements_add_disagreements {l v : Nat} (g : Guess l v) (w : Bits l) :
    (agreementSet g.proposed (g.observed w)).card + g.disagreements w = v := by
  simpa only [agreementSet, Guess.disagreements, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin v)))
      (fun i => g.proposed i = g.observed w i))

/-- For an arbitrary fixed guess, counting windows where the agreement count
passes `cut` is exactly counting passing agreement sets and freely completing
the unguessed bits. The guess's selected coordinates need not be consecutive. -/
theorem count_guess_agreements {l v : Nat} (g : Guess l v) (cut : Nat → Prop) :
    countWhere (fun w : Bits l => cut (v - g.disagreements w)) =
      countWhere (fun A : Finset (Fin v) => cut A.card) * 2 ^ (l - v) := by
  classical
  let F (x : Bits v) : Prop := cut (agreementSet g.proposed x).card
  let Q (A : Finset (Fin v)) : Prop := cut A.card
  have hF (w : Bits l) : cut (v - g.disagreements w) ↔ F (restrict g.offsets w) := by
    have hadd := agreements_add_disagreements g w
    have heq : v - g.disagreements w = (agreementSet g.proposed (g.observed w)).card := by
      omega
    rw [heq]
    rfl
  have hcounts : countWhere F = countWhere Q := calc
    _ = Fintype.card {x : Bits v // F x} := countWhere_eq_card F _
    _ = Fintype.card {A : Finset (Fin v) // Q A} :=
      Fintype.card_congr ((agreementEquiv g.proposed).subtypeEquiv (fun _ => Iff.rfl))
    _ = _ := (countWhere_eq_card Q _).symm
  calc
    _ = countWhere (fun w => F (restrict g.offsets w)) := countWhere_congr hF
    _ = countWhere F * 2 ^ (l - v) :=
      countWhere_constant_fibers (restrict g.offsets) F _ (count_restrict_fiber g.offsets)
    _ = _ := by rw [hcounts]

end TwoTapes.WindowList
