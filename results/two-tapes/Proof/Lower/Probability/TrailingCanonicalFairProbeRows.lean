module

public import TrailingCanonicalFairCoinTableABI
public import TrailingOriginalAmbientIndexCore
public import TrailingSerialPureFairCorrectLimit

import TrailingSerialPureFairOriginalProbeMargin

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube
open FairPrefixMasks FairRationalCut

theorem trailing_canonical_fair_probe_row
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
      trailingDesignatedProbeWrong M source (canonicalFairLiteralCoinTable T population i)
        d K s truth) ≤ (G - 2) * population.length := by
  have aligned : canonicalFairLiteralCoinTable = trailingLiteralAmbientCoinTable := rfl
  simpa only [aligned] using
    trailing_original_literal_probe_margin_of_pure_fair_correct
      M source d T K G inside s reset truth two fairCorrect

end TwoTapes.TrailingInput
