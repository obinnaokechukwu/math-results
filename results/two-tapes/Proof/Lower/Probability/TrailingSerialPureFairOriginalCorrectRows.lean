module

public import TrailingSerialPureFairCorrectLimit
public import TrailingSerialCanonicalOperationalCap

@[expose] public section

namespace TwoTapes.TrailingInput
open FairPrefixMasks FairRationalCut TwoTapes.StagedDecoder TwoTapes.AdaptiveCube

private theorem nonnegativeSerialThreshold (num den : Nat) (positive : 0 < den) :
    0 ≤ mkRat num den := by
  rw [Rat.mkRat_eq_div, Rat.div_def]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.natCast_nonneg _))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_lt_natCast.mpr positive)))

/-- One actual common cap for the unmodified literal integer tests.
Every source/ordinal/start/truth record stays fixed in the fair law. -/
theorem original_serial_uniform_rows_of_pure_fair_correct
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (tests : List (SerialCorrectTest p Q Cmd Sym Reply))
    (num den minCap : Nat) (positive : 0 < den)
    (seen : ∀ t ∈ tests,
      (rationalMaskOuterCost (fun x => ∃ K, pureSerialObservedCorrectEvent M t K x)).lower
        (mkRat num den)) :
    ∃ L, minCap ≤ L ∧ ∀ t ∈ tests, num*2^L < countOn
      (originalSerialCorrectAtCapBit M t.source t.ordinal L t.start t.truth) (words L) * den := by
  apply original_countOn_cross_exists_uniform_cap M tests num den minCap positive
  intro t ht
  obtain ⟨K, mass⟩ := pureSerialCorrect_finite_cap M t (mkRat num den)
    (nonnegativeSerialThreshold num den positive) (seen t ht)
  have pay := (serialCorrectMask_ratWeight_gt_iff_literal_countOn_cross M t K num den positive).mp mass
  have aliasEq : literalSerialCorrectAtCapWord M t K =
      originalSerialCorrectAtCapBit M t.source t.ordinal K t.start t.truth :=
    funext (literalSerialCorrectAtCapWord_eq_original M t K)
  exact ⟨K, by simpa only [aliasEq] using pay⟩

end TwoTapes.TrailingInput
