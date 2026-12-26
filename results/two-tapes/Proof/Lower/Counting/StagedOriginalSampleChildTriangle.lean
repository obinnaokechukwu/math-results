module

public import BalancedTrueChildPrefix
public import StagedOriginalSampleOutsideArithmetic
public import StagedParentLocationCore

@[expose] public section

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows

private theorem flatten_of_equal_length (rows : List (List Int)) (n : Nat)
    (hLen : ∀ row ∈ rows, row.length = n) :
    rows.flatten.length = rows.length * n := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have hRow := hLen row List.mem_cons_self
    have hRest := ih (fun q h => hLen q (List.mem_cons_of_mem row h))
    simp only [List.flatten_cons, List.length_append, hRow, hRest, List.length_cons, Nat.succ_mul]
    ac_rfl

/-- The whole outside prefix has a common leaf count determined exclusively
by the fixed source tree path. This count is independent of all labels and
agrees for all coordinate projections of a single sample. -/
private theorem original_true_child_outside_prefix_length {half target d : Nat} {Atom : Type}
    (project : Atom → Nat) (loc : FixedRateLocation half target d)
    (outside : OutsideLabelSample Atom loc) (unit : Nat) (base : Int) :
    (outsidePrefixPops (outsideSampleToRateContext project loc outside) unit base).length =
      locationLeadingLeaves loc := by
  induction loc generalizing base with
  | here => rfl
  | @child k slot below ih =>
    let sons (j : Fin (2 * half)) : RateLabels half k :=
      if h : j = slot then zeroRateLabels half k
      else labelTreeToRates half project k (outside.2.1 ⟨j, h⟩)
    let rate (j : Fin (2 * half)) := childRateNumerator half base (project outside.1) j.val
    let rows := List.ofFn (fun i : Fin (2 * half) => orderedLeafPops half unit k (sons i) (rate i))
    let earlierRows := rows.take slot.val
    have hCount : earlierRows.length = slot.val := by
      apply List.length_take_of_le
      change slot.val ≤ (List.ofFn (fun i : Fin (2 * half) =>
        orderedLeafPops half unit k (sons i) (rate i))).length
      rw [List.length_ofFn]
      exact Nat.le_of_lt slot.isLt
    have hRow (row : List Int) (hr : row ∈ earlierRows) : row.length = (2 * half) ^ k := by
      have hr' : row ∈ rows := List.mem_of_mem_take hr
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hr'
      rw [← hj]
      exact ordered_leaf_pops_length half unit k (sons j) (rate j)
    have hFlat := flatten_of_equal_length earlierRows ((2 * half) ^ k) hRow
    change (earlierRows.flatten ++ outsidePrefixPops
      (outsideSampleToRateContext project below outside.2.2) unit (rate slot)).length =
        slot.val * (2 * half) ^ k + locationLeadingLeaves below
    rw [List.length_append, hFlat, hCount, ih]

private theorem original_generated_prefix_count_int {κ : Nat}
    (half unit d limit : Nat) (trees : Fin κ → RateLabels half d) (i : Fin κ)
    (hLabels : boundedRateLabels half limit d (trees i)) (hSwing : d * limit ≤ 2 * half)
    (k : Nat) (hk : k ≤ (2 * half) ^ d) :
    ((List.ofFn (fun j : Fin k => generatedPopTable half unit d trees j.val i)).sum : Int) =
      ((orderedLeafPops half unit d (trees i) ((2 * (2 * half) : Nat) : Int)).take k).sum := by
  let rows := orderedLeafPops half unit d (trees i) ((2 * (2 * half) : Nat) : Int)
  let counts := generatedPopTable half unit d trees
  have hL : rows.length = (2 * half) ^ d := ordered_leaf_pops_length half unit d (trees i) _
  change ((List.ofFn (fun j : Fin k => counts j.val i)).sum : Int) = (rows.take k).sum
  induction k with
  | zero => simp [List.ofFn_zero]
  | succ k ih =>
    have hkRoot : k < (2 * half) ^ d := Nat.lt_of_succ_le hk
    have hkRows : k < rows.length := by simpa only [hL] using hkRoot
    have hGet : (counts k i : Int) = rows[k]'hkRows := by
      change (generatedLeafPop half unit d (trees i) k : Int) = rows[k]'hkRows
      rw [generated_leaf_is_actual (trees i) k hkRoot]
      have hMem : rows[k]'hkRows ∈ rows := List.mem_of_getElem? (List.getElem?_eq_getElem hkRows)
      have hRange := root_ordered_leaf_population_quarters half unit d limit (trees i) hLabels
        hSwing (rows[k]'hkRows) hMem
      exact Int.toNat_of_nonneg (Int.le_trans (Int.natCast_nonneg _) hRange.1)
    rw [List.ofFn_succ_last, List.sum_append_nat, List.sum_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Int.natCast_add, ih (Nat.le_of_lt hkRoot), hGet,
      List.take_succ_eq_append_getElem hkRows, List.sum_append_int, List.sum_singleton]

/-- The exact original complete sample counts at the physical child's
leaf cut equal the fixed outside population plus the triangular
single-coordinate term from its actual current parent label. No other
factor of the inside ordered tree is held back from the original source;
finer labels need not agree with any reference completion. -/
theorem original_complete_sample_child_prefix_population
    {κ half childDepth d r : Nat}
    (loc : FixedRateLocation half (childDepth + 1) d)
    (outside : OutsideLabelSample (Fin κ → Fin r) loc)
    (labels : Fin κ → Fin r)
    (finer : Fin (2 * half) → LabelTreeSample half (Fin κ → Fin r) childDepth)
    (unit : Nat) (j : Fin (2 * half)) (hSwing : d * r ≤ 2 * half) (i : Fin κ) :
    let k := locationLeadingLeaves loc + j.val * (2 * half) ^ childDepth
    let counts := samplePopTable unit (joinLabelSample loc (outside, (labels, finer)))
    k ≤ (2 * half) ^ d ∧
    (List.ofFn (fun l : Fin k => counts l.val i)).sum =
      labelWindowStart (sampleBeforePops loc outside unit i) (2 * half)
        (unit * (2 * half) ^ childDepth) (sampleInheritedRate loc outside i) j.val (labels i).val := by
  intro k counts
  let project := fun z : Fin κ → Fin r => (z i).val
  let inside : LabelTreeSample half (Fin κ → Fin r) (childDepth + 1) := (labels, finer)
  let full := joinLabelSample loc (outside, inside)
  let ctx := sampleOutsideContext loc outside i
  let rootRate : Int := ((2 * (2 * half) : Nat) : Int)
  let children (a : Fin (2 * half)) := labelTreeToRates half project childDepth (finer a)
  let replacement := RateLabels.node (labels i).val children
  let tree := fillRateContext ctx replacement
  let outsideRows := outsidePrefixPops ctx unit rootRate
  let insideRows := orderedLeafPops half unit (childDepth + 1) replacement (outsideEntryRate ctx rootRate)
  let start := labelWindowStart (sampleBeforePops loc outside unit i) (2 * half)
    (unit * (2 * half) ^ childDepth) (sampleInheritedRate loc outside i) j.val (labels i).val
  have material : labelTreeToRates half project d full = tree :=
    joined_sample_is_context_fill project loc (outside, inside)
  have prefixLen : outsideRows.length = locationLeadingLeaves loc :=
    original_true_child_outside_prefix_length project loc outside unit rootRate
  obtain ⟨right, split⟩ := filled_rate_tree_ordered_split ctx replacement unit rootRate
  have listSplit : orderedLeafPops half unit d tree rootRate = outsideRows ++ insideRows ++ right := split
  have totalLen : (2 * half) ^ d = outsideRows.length + insideRows.length + right.length := by
    simpa only [ordered_leaf_pops_length, List.length_append] using congrArg List.length listSplit
  have insideLen : insideRows.length = (2 * half) ^ (childDepth + 1) :=
    ordered_leaf_pops_length half unit (childDepth + 1) replacement _
  have earlierFits : j.val * (2 * half) ^ childDepth ≤ insideRows.length := by
    rw [insideLen, Nat.pow_succ, Nat.mul_comm ((2 * half) ^ childDepth) (2 * half)]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt j.isLt)
  have depthFits : k ≤ (2 * half) ^ d := by
    dsimp only [k]
    rw [← prefixLen]
    omega
  have original := original_generated_prefix_count_int half unit d r
    (fun a => labelTreeToRates half (fun z => (z a).val) d full) i
    (complete_sample_labels_bounded full i) hSwing k depthFits
  change ((List.ofFn (fun l : Fin k => counts l.val i)).sum : Int) =
    ((orderedLeafPops half unit d (labelTreeToRates half project d full) rootRate).take k).sum at original
  have beforeAndBase := actual_sample_outside_values_exact loc outside inside unit hSwing i
  have triangle := filled_parent_true_child_population_start ctx unit rootRate
    (sampleBeforePops loc outside unit i) (sampleInheritedRate loc outside i) (labels i).val
    j.val children (Nat.le_of_lt j.isLt) beforeAndBase.1 beforeAndBase.2
  change ((orderedLeafPops half unit d tree rootRate).take
    (outsideRows.length + j.val * (2 * half) ^ childDepth)).sum = (start : Int) at triangle
  rw [prefixLen] at triangle
  rw [material] at original
  have equality := original.trans triangle
  refine ⟨depthFits, ?_⟩
  change (List.ofFn (fun l : Fin k => counts l.val i)).sum = start
  omega

end TwoTapes.StagedDecoder
