module
public import SharpSparseBases.AlgorithmTwoIntegerWeight
public import SharpSparseBases.AlgorithmTwoAggregateWidth
import Mathlib.Tactic

/-! # Exact initial fraction and integer comparison widths, valid at every
prefix of a fixed total length. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
variable {N R r : ℕ} {Z : Fin 0→Type}

def htwoWeightWidth (N B R r : ℕ) : ℕ := htwoAggregateWidth N B R r+1
def htwoCompareWidth (N B R r : ℕ) : ℕ := htwoWeightWidth N B R r+htwoAggregateWidth N B R r+1

theorem initialTwoWeightFraction_fits (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k b : ℕ)
    (h : 0 < initialTwoJCount T k b) :
    (initialTwoWeightFraction T k b h).Fits (htwoWeightWidth N b R r) := by
  obtain ⟨hJ,hK⟩:=actualTwoCounts_bound T b k b (fun _=>0) (by simp)
  change initialTwoJCount T k b≤_ at hJ
  change initialTwoKCount T k b≤_ at hK
  unfold Fraction.Fits initialTwoWeightFraction htwoWeightWidth
  simp only [Int.natAbs_natCast,pow_succ]
  omega

theorem initialTwo_integerScore_fits {p l : ℕ} (T : SolvedTable (Fin R) (Fin r) Z (Fin N))
    (k : ℕ) (pre : Fin p→Fin N) (h : 0 < initialTwoJCount T k (p+l)) :
    (twoIntegerScore (actualTwoRows T) (actualTwoPairs T) (initialTwoWeightFraction T k (p+l) h)
      l k (occurrenceCount pre)).natAbs≤2^(htwoCompareWidth N (p+l) R r) := by
  exact twoIntegerScore_bound T _ l k (p+l) _ (occurrenceCount pre) (htwo_prefix_counts_fits pre)
    (initialTwoWeightFraction_fits T k (p+l) h)

end SharpSparseBases.Algorithm
