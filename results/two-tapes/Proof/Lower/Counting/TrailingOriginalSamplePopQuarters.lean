module

public import StagedOriginalSamplePopCore

@[expose] public section

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows

private theorem original_sample_pop_quarters_bounded_coordinate
    {κ half r : Nat} (H : Nat) (sample : LabelTreeSample half (Fin κ → Fin r) H) (i : Fin κ) :
    boundedRateLabels half r H (labelTreeToRates half (fun z => (z i).val) H sample) := by
  induction H with
  | zero => trivial
  | succ k ih =>
    change (sample.1 i).val ≤ r ∧
      ∀ j, boundedRateLabels half r k (labelTreeToRates half (fun z => (z i).val) k (sample.2 j))
    exact ⟨Nat.le_of_lt (sample.1 i).isLt, fun j => ih (sample.2 j)⟩

/-- The total original finite-tree sample schedule always supplies legal
initial-quarter Pop counts, including its already genuine boundary default.
No rate or distribution is supplied for a substitute source. -/
theorem trailing_original_sample_pop_table_quarters
    {κ half H r : Nat} (unit : Nat) (sample : LabelTreeSample half (Fin κ → Fin r) H)
    (swing : H * r ≤ 2 * half) (leaf : Nat) (i : Fin κ) :
    (2 * half) * unit ≤ samplePopTable unit sample leaf i ∧
      samplePopTable unit sample leaf i ≤ 3 * ((2 * half) * unit) := by
  let tree : RateLabels half H :=
    labelTreeToRates half (fun z : Fin κ → Fin r => (z i).val) H sample
  have labelsBounded : boundedRateLabels half r H tree :=
    original_sample_pop_quarters_bounded_coordinate H sample i
  change (2 * half) * unit ≤ generatedLeafPop half unit H tree leaf ∧
    generatedLeafPop half unit H tree leaf ≤ 3 * ((2 * half) * unit)
  exact generated_leaf_pop_quarters half unit H r tree labelsBounded swing leaf

end TwoTapes.StagedDecoder
