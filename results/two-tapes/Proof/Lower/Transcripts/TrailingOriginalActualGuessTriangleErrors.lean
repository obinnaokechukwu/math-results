module

public import TrailingOriginalActualGuessWindowErrors
public import TrailingOriginalSelectedActualTriangleWindow

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource
open TwoTapes.DecoderWindowCore

/-- Charge the selected guess from the original complete label sample
against the original loaded word at its actual zero-based triangle.
The whole observed tuple and selected offsets must be those of the
same guess that the literal binary decoder returned. -/
theorem trailing_original_actual_guess_matches_sample_triangle
    {κ N half H r : Nat} (unit : Nat) (unitPos : 0 < unit) (hb : 0 < 2 * half)
    (swing : H * r ≤ 2 * half)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N)
    (words : Fin κ → Fin N → Bool) (v : Parent (2 * half) H) (j : Fin (2 * half))
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (labels : Fin κ → Fin r)
    (finer : Fin (2 * half) → LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v))
    (decode : Decoder κ) (i : Fin κ)
    (description advice : List Bool) (descCap adviceCap errorCap : Nat)
    (descPaid : description.length ≤ descCap) (advicePaid : advice.length ≤ adviceCap) :
    let loc := actualRateParentLocation half H hb v
    let full := joinLabelSample loc (outside, (labels, finer))
    let q := (2 * half) * unit
    let m := childWidth (2 * half) H (4 * q) v.1
    let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
    let query := sourceLeafCommand (samplePopTable unit full) N (4 * q)
    let truth := sourceTrueSelectedTuple q (m / 64) query N lo (fun a => List.ofFn (words a))
    let start := labelWindowStart (sampleBeforePops loc outside unit i) (2 * half)
      (unit * (2 * half) ^ rateChildDepth v) (sampleInheritedRate loc outside i) j.val (labels i).val
    ∀ (guess : Guess (m / 16) (m / 64)) (observed : Fin (m / 64) → Fin κ → Bool),
      decode m i description advice = some guess →
      (∀ k, (guess.offsets k).val = sourcePopRank query i lo (selectedStage q (m / 64) k) ∧
        guess.proposed k = observed k i) →
      tupleErrorCount observed truth ≤ errorCap →
      coreMatchesWindow decode m i description descCap adviceCap errorCap (List.ofFn (words i)) start := by
  intro loc full q m lo query truth start guess observed binary sameGuess gross
  have geo := trailing_original_selected_actual_triangle_window unit unitPos hb swing leafDiv queryWidth
    words v j outside labels finer i
  have whole : start + m / 16 ≤ N := geo.2.1
  obtain ⟨offset, _, actualRank, sourceReads⟩ := geo.2.2
  have wordRead (k : Fin (m / 64)) :
      (List.ofFn (words i))[start + (guess.offsets k).val]? = some (truth k i) := by
    obtain ⟨bit, read, _, truthful⟩ := sourceReads k
    have sameOffset : (guess.offsets k).val = (offset k).val := (sameGuess k).1.trans (actualRank k).symm
    have sameTruth : truth k i = bit := truthful
    rw [sameOffset, sameTruth]
    exact read
  let rows := (2 * half) ^ rateChildDepth v
  have size : m = rows * (4 * q) := rfl
  have mPos : 0 < m := by
    rw [size]
    exact Nat.mul_pos (Nat.pow_pos hb) (Nat.mul_pos (by decide) (Nat.mul_pos hb unitPos))
  have fullDiv : 64 ∣ m := by
    rw [size]
    exact Nat.dvd_mul_left_of_dvd leafDiv rows
  have widthPositive : 0 < m / 16 := by
    have := Nat.le_of_dvd mPos fullDiv
    omega
  exact trailing_original_actual_guess_pays_window_errors decode m i description advice descCap
    adviceCap errorCap (words i) start guess observed truth descPaid advicePaid widthPositive whole
    binary (fun k => (sameGuess k).2) wordRead gross

end TwoTapes.TrailingInput
