module

public import TrailingOriginalObservedOverlapDebit
public import MiddleAccurateResourceWeight

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

/-- The actual completed original input obeys the paper's measured
cheap-child debit. All overlap, time, and gross whole-tuple errors
come from one bounded observation. This does not remove the single
first-consultation crossing child. -/
theorem trailing_original_observed_gross_resource_debit
    {p κ N b H a : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (arity : b = 4 * a) (branch : 2 ≤ b)
    (positive : 0 < q) (dPositive : 0 < D) (depth : H ≤ D)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T)
    (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat) (errorCap : Fin H → Nat)
    (initial : ReplayState p Q Sym) {last : TrailingState p Q Sym (StoreTuple κ)}
    {rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (observed : runTrailingToReply M
      (paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q)))
      coins T K (trailingInitial initial) = some (last, rows)) :
    let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
    let measured := trailingOriginalMeasuredVisits M source coins T K observed
    let r := TwoTapes.LowerOverlap.toReplyCuts measured
    let ρ := TwoTapes.LowerOverlap.actualResourceOverlap measured b H (4 * q) N
    let gross := trailingObservedGrossAccurateChild (b := b) q words global errorCap rows
    let overlapDen := (4 * den) * (p * β + 1)
    middleTrueWeight arity (4 * q) gross ≤ (2 + overlapDen * p) * rows.length +
      middleTrueWeight arity (4 * q)
        (fun v j => gross v j ∧ threeCheap r (4 * q) N D overlapDen ρ v j) := by
  intro source measured r ρ gross overlapDen
  have widthBound : N + b ^ H * (4 * q) ≤ T := by
    rw [queryWidth]
    exact covered
  have leafPositive : 0 < 4 * q := Nat.mul_pos (by decide) positive
  have once : totalOverlap ρ ≤ p * rows.length :=
    trailing_original_observed_overlap_paid_once M source coins T K (4 * q) N observed
      branch leafPositive widthBound
  exact middle_accuracy_resource_ledger r arity (4 * q) N D overlapDen ρ p once
    dPositive depth widthBound gross

end TwoTapes.TrailingInput
