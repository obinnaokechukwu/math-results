module

public import FairRationalCutMaskCoverExact

@[expose] public section

namespace FairRationalCut

/-- Being outside a finite nonnegative threshold is exactly a
certified numerical upper bound, not a guessed real representative. -/
theorem lower_not_iff_le_ofRat (a : Cut) (q : Rat) (hq : 0 ≤ q) :
    ¬ a.lower q ↔ a ≤ ofRat q hq := by
  constructor
  · intro hn r hr
    exact Rat.not_le.mp (fun h => hn (a.down h hr))
  · intro h hit
    exact Rat.lt_irrefl (h q hit)

theorem nonneg_of_not_lower {a : Cut} {q : Rat} (h : ¬ a.lower q) :
    0 ≤ q := Rat.not_lt.mp (fun hn => h (a.neg_mem hn))

end FairRationalCut

namespace FairPrefixMasks

open FairRationalCut

/-- A blocked threshold in the actual outer covering cost yields an
actual rationally bounded masked cover at every strictly larger threshold.
This is directly the defining rounded infimum. -/
theorem rationalMaskOuterCost_approx (S : CutStream → Prop)
    (q r : Rat) (hqr : q < r)
    (blocked : ¬ (rationalMaskOuterCost S).lower q) :
    ∃ c : RationalMaskCover S,
      rationalMaskCoverCost c ≤ ofRat r (Rat.le_trans (nonneg_of_not_lower blocked) (Rat.le_of_lt hqr)) := by
  classical
  apply Classical.byContradiction
  intro noCover
  apply blocked
  refine ⟨r, hqr, ?_⟩
  intro c
  apply Classical.byContradiction
  intro noHit
  exact noCover ⟨c, (lower_not_iff_le_ofRat (rationalMaskCoverCost c) r _).mp noHit⟩

end FairPrefixMasks
