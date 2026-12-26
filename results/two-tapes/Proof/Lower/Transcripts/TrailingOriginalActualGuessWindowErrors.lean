module

public import DecoderWindowCore

import TrailingOriginalEarlyCoordinateAccuracy

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.DecoderWindowCore

/-- The actual binary decode is required to return the very same guess
whose proposals were the observed whole replies. Correctness is charged
against those whole replies, not against a fresh per-coordinate oracle. -/
theorem trailing_original_actual_guess_pays_window_errors
    {κ N : Nat}
    (decode : Decoder κ) (m : Nat) (i : Fin κ)
    (description advice : List Bool) (descCap adviceCap errorCap : Nat)
    (word : Fin N → Bool) (start : Nat)
    (guess : Guess (m / 16) (m / 64))
    (observed truthful : Fin (m / 64) → Fin κ → Bool)
    (descPaid : description.length ≤ descCap) (advicePaid : advice.length ≤ adviceCap)
    (positive : 0 < m / 16) (whole : start + m / 16 ≤ N)
    (binary : decode m i description advice = some guess)
    (proposals : ∀ k, guess.proposed k = observed k i)
    (wordRead : ∀ k, (List.ofFn word)[start + (guess.offsets k).val]? = some (truthful k i))
    (accurate : (List.ofFn fun k : Fin (m / 64) =>
      @ite Nat (observed k = truthful k) (Classical.propDecidable _) 0 1).sum ≤ errorCap) :
    coreMatchesWindow decode m i description descCap adviceCap errorCap (List.ofFn word) start := by
  have logicalAccuracy : TwoTapes.StagedDecoder.tupleErrorCount observed truthful ≤ errorCap := accurate
  have coordinates := TwoTapes.StagedDecoder.selected_coordinate_errors_le_tuple_errors observed truthful i
  have discrepancies : disagreements guess (List.ofFn word) start =
      TwoTapes.StagedDecoder.coordinateErrorCount (fun k => observed k i) (fun k => truthful k i) := by
    unfold disagreements TwoTapes.StagedDecoder.coordinateErrorCount
    apply congrArg List.sum
    apply congrArg (fun f : Fin (m / 64) → Nat => List.ofFn f)
    funext k
    rw [proposals k, wordWindowBit, wordRead k, Option.getD_some]
  refine ⟨descPaid, ?_, ?_, advice, guess, advicePaid, binary, ?_⟩
  · rw [List.length_ofFn]
    omega
  · simpa only [List.length_ofFn] using whole
  · rw [discrepancies]
    exact Nat.le_trans coordinates logicalAccuracy

end TwoTapes.TrailingInput
