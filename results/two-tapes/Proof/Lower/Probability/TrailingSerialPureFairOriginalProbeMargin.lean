module

public import TrailingSerialPureFairOriginalCorrectRows
public import TrailingOriginalSerialFiniteCorrectRate
public import TrailingOriginalEarlyWrongIndexedMargin

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube
open FairPrefixMasks FairRationalCut

/-- The exact designated emitted-wrong marginal on the original ambient
coin population. No reply by fuel K contributes no wrong reply. The
chronological correct-reply premise and table-side probe use the same
original source, ordinal, start, and prescribed whole reply. -/
theorem trailing_original_literal_probe_margin_of_pure_fair_correct
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (d T K G : Nat) (inside : d < T) (s : TrailingState p Q Sym Cmd)
    (reset : s.work.header.nextCoin = 0) (truth : Reply) (two : 2 ≤ G)
    (fairCorrect : ∀ num den : Nat, 0 < den →
      num * (2 * G) < (G + 2) * den →
      (rationalMaskOuterCost (fun x => ∃ L, pureSerialObservedCorrectEvent M
        ⟨source, d, s, truth⟩ L x)).lower (mkRat num den)) :
    let population := words (T * K)
    (2 * G) * indexEventCount (fun i : Fin population.length =>
      trailingDesignatedProbeWrong M source (trailingLiteralAmbientCoinTable T population i)
        d K s truth) ≤ (G - 2) * population.length := by
  let test : SerialCorrectTest p Q Cmd Sym Reply := ⟨source, d, s, truth⟩
  have correctTests (num den : Nat) (positive : 0 < den)
      (threshold : num * (2 * G) < (G + 2) * den) :
      ∃ L : Nat, num * 2 ^ L <
        countOn (originalSerialCorrectAtCapBit M source d L s truth) (words L) * den := by
    have each : ∀ t ∈ [test],
        (rationalMaskOuterCost (fun x => ∃ L, pureSerialObservedCorrectEvent M t L x)).lower
          (mkRat num den) := by
      intro t h
      have same : t = test := List.mem_singleton.mp h
      subst t
      exact fairCorrect num den positive threshold
    obtain ⟨L, _, all⟩ := original_serial_uniform_rows_of_pure_fair_correct
      M [test] num den 0 positive each
    exact ⟨L, all test (List.mem_cons_self ..)⟩
  have capBound := trailing_original_serial_wrong_mask_rate_of_correct_tests
    M source d K s truth G two correctTests
  exact trailing_original_early_wrong_mask_upper_literal_index
    M source d T K inside s reset truth (G - 2) (2 * G) capBound

end TwoTapes.TrailingInput
