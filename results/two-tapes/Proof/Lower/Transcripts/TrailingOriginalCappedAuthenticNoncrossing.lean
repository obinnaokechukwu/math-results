module

public import TrailingOriginalObservedOverlapDebit
public import TrailingInputConsultLocation
public import MiddleAccurateResourceWeight

@[expose] public section

/-! Original actual capped residual with the authentic consultation classifier. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

/-- A new explicit bridge to the original observed event: completion,
gross selected accuracy, no genuine crossing, and the three true
measured resources. This does not name an unrecovered historical
definition or manufacture a successful row on timeout. -/
def trailingOriginalCappedCheapNoncrossing
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym) (v : Parent b H) (j : Fin b) : Prop :=
  let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
  let leaf := 4 * q
  let width := childWidth b H leaf v.1
  let lo := parentStart b H leaf N v + j.val * width
  ∃ (last : TrailingState p Q Sym (StoreTuple κ))
      (rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool)))
      (observed : runTrailingToReply M source coins T K (trailingInitial initial) = some (last, rows)),
    let measured := trailingOriginalMeasuredVisits M source coins T K observed
    let ρ := TwoTapes.LowerOverlap.actualResourceOverlap measured b H leaf N
    (trailingObservedGrossAccurateChild q words global errorCap rows v j ∧
      trailingChildConsultCase N N lo (lo + width) rows ≠ .crossesFirst) ∧
    threeCheap (TwoTapes.LowerOverlap.toReplyCuts measured) leaf N D ((4 * den) * (p * β + 1)) ρ v j

/-- Read the authentic branch on this exact original full bounded run,
and return no branch at all if that run does not complete. -/
def trailingOriginalCappedConsultCase
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (initial : ReplayState p Q Sym) (v : Parent b H) (j : Fin b) : Option TrailingChildConsultCase :=
  let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
  let width := childWidth b H (4 * q) v.1
  let lo := parentStart b H (4 * q) N v + j.val * width
  (runTrailingToReply M source coins T K (trailingInitial initial)).map
    (fun result => trailingChildConsultCase N N lo (lo + width) result.2)

/-- Same observation and same whole selected-error count, with no
independent successful run. -/
theorem trailing_original_capped_noncrossing_implies_gross
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym) (v : Parent b H) (j : Fin b)
    (hit : trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j) :
    trailingActualCappedGrossAccurate M coins T K q words global errorCap initial v j := by
  obtain ⟨last, rows, observed, physical⟩ := hit
  exact ⟨last, rows, observed, physical.1.1⟩

/-- A genuine capped cheap noncrossing hit supplies one of the two
authentic paper modes. It cannot supply an independent opaque mode. -/
theorem trailing_original_capped_noncrossing_has_authentic_mode
    {p κ N b H : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym) (v : Parent b H) (j : Fin b)
    (hit : trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j) :
    trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .beforeFirst ∨
      trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .afterFirst := by
  obtain ⟨last, rows, observed, physical⟩ := hit
  let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
  let width := childWidth b H (4 * q) v.1
  let lo := parentStart b H (4 * q) N v + j.val * width
  have notCross : trailingChildConsultCase N N lo (lo + width) rows ≠ .crossesFirst :=
    physical.1.2
  have same : trailingOriginalCappedConsultCase M coins T K q words global initial v j =
      some (trailingChildConsultCase N N lo (lo + width) rows) := by
    change (runTrailingToReply M source coins T K (trailingInitial initial)).map
      (fun result => trailingChildConsultCase N N lo (lo + width) result.2) = _
    rw [show runTrailingToReply M source coins T K (trailingInitial initial) = some (last, rows)
      from observed, Option.map_some]
  have result (c : TrailingChildConsultCase)
      (found : trailingOriginalCappedConsultCase M coins T K q words global initial v j = some c)
      (excluded : c ≠ .crossesFirst) :
      trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .beforeFirst ∨
        trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .afterFirst := by
    cases c with
    | beforeFirst => exact Or.inl found
    | afterFirst => exact Or.inr found
    | crossesFirst => exact False.elim (excluded rfl)
  exact result _ same notCross

end TwoTapes.TrailingInput
