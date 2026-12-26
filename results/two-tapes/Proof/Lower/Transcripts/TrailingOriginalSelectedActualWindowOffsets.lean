module

public import TrailingOriginalLogicalPopRanks
public import StagedOriginalSamplePopCore
public import StagedRateParentChronology

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource

private theorem original_each_coordinate_has_bounded_rate_labels
    {κ half r : Nat} (H : Nat) (sample : LabelTreeSample half (Fin κ → Fin r) H) (i : Fin κ) :
    boundedRateLabels half r H (labelTreeToRates half (fun z => (z i).val) H sample) := by
  induction H with
  | zero => trivial
  | succ k ih =>
    change (sample.1 i).val ≤ r ∧
      ∀ j, boundedRateLabels half r k (labelTreeToRates half (fun z => (z i).val) k (sample.2 j))
    exact ⟨Nat.le_of_lt (sample.1 i).isLt, fun j => ih (sample.2 j)⟩

/-- The true original complete label sample, physical middle-child
location (any child is allowed here), and genuine window of data have
the exact same selected Pop offsets. The offsets are strictly ordered,
lie in the actual m/16 window, and read the original loaded words at
rank+offset. The start rank is the actual population of preceding
query leaves, without an assumed mirror source or arbitrary match. -/
theorem trailing_original_actual_selected_window_offsets
    {κ N half H r : Nat} (unit : Nat) (unitPos : 0 < unit) (hb : 0 < 2 * half)
    (swing : H * r ≤ 2 * half)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N)
    (sample : LabelTreeSample half (Fin κ → Fin r) H) (words : Fin κ → Fin N → Bool)
    (v : Parent (2 * half) H) (j : Fin (2 * half)) (i : Fin κ) :
    let q := (2 * half) * unit
    let width := childWidth (2 * half) H (4 * q) v.1
    let lo := parentStart (2 * half) H (4 * q) N v + j.val * width
    let leaf := locationLeadingLeaves (actualRateParentLocation half H hb v) +
      j.val * (2 * half) ^ rateChildDepth v
    let query := sourceLeafCommand (samplePopTable unit sample) N (4 * q)
    let startPop := sourcePopRank query i N (lo - N)
    startPop = (List.ofFn (fun l : Fin leaf => samplePopTable unit sample l.val i)).sum ∧
    startPop + width / 16 ≤ N ∧
    ∃ offset : Fin (width / 64) → Fin (width / 16),
      (∀ a b : Fin (width / 64), a.val < b.val → (offset a).val < (offset b).val) ∧
      (∀ k : Fin (width / 64), (offset k).val = sourcePopRank query i lo (selectedStage q (width / 64) k)) ∧
      ∀ k : Fin (width / 64), ∃ bit : Bool,
        (List.ofFn (words i))[startPop + (offset k).val]? = some bit ∧
        trueStagePopBit query i N (List.ofFn (words i)) (lo - N + selectedStage q (width / 64) k) =
          some bit ∧
        sourceTrueSelectedTuple q (width / 64) query N lo (fun a => List.ofFn (words a)) k i = bit := by
  intro q width lo leaf query startPop
  have qPos : 0 < q := Nat.mul_pos hb unitPos
  have legal (l : Nat) (a : Fin κ) :
      q ≤ samplePopTable unit sample l a ∧ samplePopTable unit sample l a ≤ 3 * q := by
    let tree : RateLabels half H :=
      labelTreeToRates half (fun z : Fin κ → Fin r => (z a).val) H sample
    have bounded : boundedRateLabels half r H tree :=
      original_each_coordinate_has_bounded_rate_labels H sample a
    change (2 * half) * unit ≤ generatedLeafPop half unit H tree l ∧
      generatedLeafPop half unit H tree l ≤ 3 * ((2 * half) * unit)
    exact generated_leaf_pop_quarters half unit H r tree bounded swing l
  have loBase : lo = N + leaf * (4 * q) := by
    have relative := (actual_rate_parent_and_child_chronology half H (4 * q) hb v j).2.1
    change leaf * (4 * q) = parentStart (2 * half) H (4 * q) 0 v + j.val * width at relative
    rw [relative]
    simp only [lo, parentStart, Nat.zero_add, Nat.add_assoc]
  have relativeLo : lo - N = leaf * (4 * q) := by rw [loBase, Nat.add_sub_cancel_left]
  have fits : lo - N + width ≤ N := by
    have good := actual_rate_child_end_fits_query (4 * q) v j
    rw [queryWidth] at good
    have z := (actual_rate_parent_and_child_chronology half H (4 * q) hb v j).2.1
    change leaf * (4 * q) = parentStart (2 * half) H (4 * q) 0 v + j.val * width at z
    change parentStart (2 * half) H (4 * q) 0 v + j.val * width + width ≤ N at good
    rw [relativeLo, z]
    exact good
  have fullDiv : 64 ∣ width :=
    Nat.dvd_mul_left_of_dvd leafDiv ((2 * half) ^ rateChildDepth v)
  have lengthExact : 4 * (width / 64) = width / 16 := by
    have rem := Nat.mod_eq_zero_of_dvd fullDiv
    have division := Nat.div_add_mod' width 64
    omega
  have beforeRank : startPop ≤ lo - N := trailing_original_source_pop_rank_le_span query i N (lo - N)
  have windowFits : startPop + width / 16 ≤ N := by omega
  have countEq : startPop = (List.ofFn (fun l : Fin leaf => samplePopTable unit sample l.val i)).sum := by
    change sourcePopRank query i N (lo - N) = _
    rw [relativeLo]
    exact trailing_original_source_prefix_pop_rank_is_leaf_sum (samplePopTable unit sample) N (4 * q)
      (by omega) i (fun l => Nat.le_trans (legal l i).2 (by omega)) leaf
  have selectedPop (k : Fin (width / 64)) : query (lo + selectedStage q (width / 64) k) i = .pop := by
    change sourceLeafCommand (samplePopTable unit sample) N (4 * q) (lo + selectedStage q (width / 64) k) i = .pop
    rw [loBase]
    exact trailing_original_selected_leaf_slot_is_pop (samplePopTable unit sample) N q leaf (width / 64)
      qPos (fun l a => (legal l a).1) k i
  let localRank (k : Fin (width / 64)) := sourcePopRank query i lo (selectedStage q (width / 64) k)
  have localBound (k : Fin (width / 64)) : localRank k < width / 16 := by
    have travel := trailing_original_source_pop_rank_le_span query i lo (selectedStage q (width / 64) k)
    have selected := selectedStage_in_window q (width / 64) k
    dsimp only [localRank]
    omega
  let offset (k : Fin (width / 64)) : Fin (width / 16) := ⟨localRank k, localBound k⟩
  refine ⟨countEq, windowFits, offset, ?_, fun _ => rfl, ?_⟩
  · intro a b order
    exact trailing_original_source_pop_rank_strict_after_pop query i lo
      (selectedStage q (width / 64) a) (selectedStage q (width / 64) b)
      (trailing_original_selected_stage_strictly_ordered q (width / 64) a b order) (selectedPop a)
  · intro k
    let stage := selectedStage q (width / 64) k
    have loGe : N ≤ lo := by rw [loBase]; exact Nat.le_add_right _ _
    have cutAbs : N + (lo - N) = lo := Nat.add_sub_of_le loGe
    have popAbs : query (N + (lo - N + stage)) i = .pop := by
      rw [← Nat.add_assoc, cutAbs]
      exact selectedPop k
    have readRank : sourcePopRank query i N (lo - N + stage) = startPop + (offset k).val := by
      rw [source_pop_rank_append, cutAbs]
    have realIndex : startPop + (offset k).val < N := by
      have off := (offset k).isLt
      omega
    let bit := words i ⟨startPop + (offset k).val, realIndex⟩
    have bitAt : (List.ofFn (words i))[startPop + (offset k).val]? = some bit := by
      rw [List.getElem?_ofFn, dite_eq_left realIndex]
    have trueBit : trueStagePopBit query i N (List.ofFn (words i)) (lo - N + stage) = some bit := by
      rw [true_stage_pop_bit_rank query i N (List.ofFn (words i)) (lo - N + stage) popAbs, readRank]
      exact bitAt
    refine ⟨bit, bitAt, trueBit, ?_⟩
    change (trueStagePopBit query i N (List.ofFn (words i)) (lo - N + stage)).getD false = bit
    rw [trueBit, Option.getD_some]

end TwoTapes.TrailingInput
