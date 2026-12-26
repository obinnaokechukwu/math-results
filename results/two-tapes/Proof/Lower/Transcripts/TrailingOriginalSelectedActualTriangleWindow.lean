module

public import StagedOriginalSampleChildTriangle
public import TrailingOriginalSelectedActualWindowOffsets

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource

/-- On the literal complete original sample at the real chosen
child cut, the true logical data window used by the selected stages
starts at the exact triangular single-coordinate label formula.
Every selected offset is the actual original Pop rank after that
cut, with its original bit and whole truthful tuple. -/
theorem trailing_original_selected_actual_triangle_window
    {κ N half H r : Nat} (unit : Nat) (unitPos : 0 < unit) (hb : 0 < 2 * half)
    (swing : H * r ≤ 2 * half)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N)
    (words : Fin κ → Fin N → Bool) (v : Parent (2 * half) H) (j : Fin (2 * half))
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (labels : Fin κ → Fin r)
    (finer : Fin (2 * half) → LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v))
    (i : Fin κ) :
    let loc := actualRateParentLocation half H hb v
    let full := joinLabelSample loc (outside, (labels, finer))
    let q := (2 * half) * unit
    let width := childWidth (2 * half) H (4 * q) v.1
    let lo := parentStart (2 * half) H (4 * q) N v + j.val * width
    let query := sourceLeafCommand (samplePopTable unit full) N (4 * q)
    let start := labelWindowStart (sampleBeforePops loc outside unit i) (2 * half)
      (unit * (2 * half) ^ rateChildDepth v) (sampleInheritedRate loc outside i) j.val (labels i).val
    sourcePopRank query i N (lo - N) = start ∧
    start + width / 16 ≤ N ∧
    ∃ offset : Fin (width / 64) → Fin (width / 16),
      (∀ a b : Fin (width / 64), a.val < b.val → (offset a).val < (offset b).val) ∧
      (∀ k : Fin (width / 64), (offset k).val = sourcePopRank query i lo (selectedStage q (width / 64) k)) ∧
      ∀ k : Fin (width / 64), ∃ bit : Bool,
        (List.ofFn (words i))[start + (offset k).val]? = some bit ∧
        trueStagePopBit query i N (List.ofFn (words i)) (lo - N + selectedStage q (width / 64) k) =
          some bit ∧
        sourceTrueSelectedTuple q (width / 64) query N lo (fun a => List.ofFn (words a)) k i = bit := by
  intro loc full q width lo query start
  let leaf := locationLeadingLeaves loc + j.val * (2 * half) ^ rateChildDepth v
  let actualStart := sourcePopRank query i N (lo - N)
  have pure := (original_complete_sample_child_prefix_population
    loc outside labels finer unit j swing i).2
  have actual := trailing_original_actual_selected_window_offsets unit unitPos hb swing leafDiv
    queryWidth full words v j i
  have population : actualStart =
    (List.ofFn (fun a : Fin leaf => samplePopTable unit full a.val i)).sum := actual.1
  have triangle : actualStart = start := population.trans pure
  refine ⟨triangle, ?_⟩
  rw [← triangle]
  exact actual.2

end TwoTapes.TrailingInput
