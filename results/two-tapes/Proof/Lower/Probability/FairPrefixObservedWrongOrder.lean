module

public import FairPrefixMaskInclusion

@[expose] public section

namespace FairPrefixMasks

/-- A wrong emitted reply, not a failed-success event. Timeout is
not a reply and is counted as false by this observation. -/
def observedWrong {α : Type u} (wrong : α → Bool) : Option α → Bool
  | none => false
  | some reply => wrong reply

theorem observedWrong_timeout {α : Type u} (wrong : α → Bool) :
    observedWrong wrong none=false := rfl

/-- Once a bounded observation produces an actual reply, later
observation must return the very same reply on this same stream. -/
theorem observedWrong_inclusion {α : Type u} (wrong : α → Bool)
    (early later : (Nat → Bool) → Option α)
    (persists : ∀ x r, early x=some r → later x=some r) :
    ∀ x, observedWrong wrong (early x)=true → observedWrong wrong (later x)=true := by
  intro x hit
  cases first : early x with
  | none =>
    have impossible : false=true := by simpa only [first,observedWrong] using hit
    cases impossible
  | some r =>
    have known : wrong r=true := by simpa only [first,observedWrong] using hit
    simpa only [persists x r first,observedWrong] using known

/-- Plug the exact finite mask for each respective observation horizon
into the dyadic event inequality. Persistence is an input paid by the
real simulator, not by normalization of the prefix mask. -/
theorem count_cross_le_of_observedWrong {α : Type u} {n d : Nat}
    (wrong : α → Bool) (early later : (Nat → Bool) → Option α)
    (m : Mask n) (p : Mask d)
    (mExact : ∀ x, eval m x 0=observedWrong wrong (early x))
    (pExact : ∀ x, eval p x 0=observedWrong wrong (later x))
    (persists : ∀ x r, early x=some r → later x=some r) :
    count m*2^d≤count p*2^n := by
  apply count_cross_le_of_eval_inclusion m p
  intro x hit
  exact (pExact x).trans (observedWrong_inclusion wrong early later persists x ((mExact x).symm.trans hit))

end FairPrefixMasks
