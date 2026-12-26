module

public import TrailingOriginalCappedAuthenticNoncrossing
public import TrailingOriginalFinitePatchedWorkReplay
public import TrailingOriginalLateEndpointPatchWire
import TrailingOriginalCappedAfterFirstPaidParentSlice
import TrailingOriginalMeasuredSharedIntervalEndpoints

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

/-- The finite patch mask inside the exact relative decoder is recovered
solely from relative interval endpoints. This uses genuine measured
sibling scans on the same fixed coin table and original full horizon.
The construction is uniform in the strip origin and is applied to the
physical chart's own origin, not an independently selected tape. -/
theorem trailing_original_capped_after_first_actual_mask_has_endpoint_wire
    {p κ N b H stripWidth : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (queryWidth : b ^ H * (4 * q) = N)
    (covered : N + N ≤ T) (v : Parent b H) (j : Fin b)
    (origin : Fin p → Int)
    {final : TrailingState p Q Sym (StoreTuple κ)}
    {rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (observed : runTrailingToReply M (paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q)))
      coins T K (trailingInitial initial) = some (final, rows))
    (hit : trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j)
    (mode : trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .afterFirst) :
    let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
    let measured := trailingOriginalMeasuredVisits M source coins T K observed
    let paid := TwoTapes.LowerOverlap.siblingOverlap measured b H (4 * q) N v j
    ∃ intervals : Fin p → TrailingOriginalRelativeInterval stripWidth,
      trailingOriginalEndpointPatchMask intervals =
        trailingOriginalLocalOverlapMask (width := stripWidth) origin paid := by
  intro source measured paid
  obtain ⟨namedFinal, namedRows, namedObs, parent, entry, child, pre, earlier, body, after,
    toParent, toEntry, inChild, afterChild, joined, _⟩ :=
    trailing_original_capped_after_first_has_paid_parent_and_child_slices M coins T K q D β den
      words global errorCap initial zero queryWidth covered v j hit mode
  have same : (namedFinal, namedRows) = (final, rows) := Option.some.inj (namedObs.symm.trans observed)
  have lastEq : namedFinal = final := congrArg Prod.fst same
  have rowsEq : namedRows = rows := congrArg Prod.snd same
  have actualJoined : rows = pre ++ (earlier ++ (body ++ after)) :=
    rowsEq.symm.trans joined
  have actualAfter : runTrailingToReply M source coins T
      (K - (pre ++ earlier).length - body.length) child = some (final, after) := by
    calc
      _ = some (namedFinal, after) := afterChild
      _ = some (final, after) := congrArg (fun last => some (last, after)) lastEq
  obtain ⟨intervals, intervalLaw⟩ :=
    trailing_original_measured_shared_overlap_has_relative_endpoints
      (stripWidth := stripWidth) M source coins T K (4 * q) N v j origin observed actualJoined
      toParent toEntry inChild actualAfter
  refine ⟨intervals, ?_⟩
  apply Finset.ext
  intro c
  obtain ⟨i, k⟩ := c
  rw [trailing_original_endpoint_patch_membership]
  have originalMembership :
      (i, k) ∈ trailingOriginalLocalOverlapMask origin paid ↔
        trailingOriginalAbsoluteStripCell origin (i, k) ∈ paid := by
    simp [trailingOriginalLocalOverlapMask]
  exact (intervalLaw i k).symm.trans originalMembership.symm

end TwoTapes.TrailingInput
