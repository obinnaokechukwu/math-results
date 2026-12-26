module

public import BalancedRateOutsideContext
public import BalancedLeafRateValidity

@[expose] public section

/-! Exact chronological leaf prefix ending before a selected child. -/

namespace TwoTapes.BalancedRateWindows

def firstChildrenLeafRows (half unit d : Nat) (base : Int) (label : Nat)
    (children : Fin (2 * half) → RateLabels half d) (j : Nat) (hj : j ≤ 2 * half) : List Int :=
  (List.ofFn fun i : Fin j =>
    orderedLeafPops half unit d (children (Fin.castLE hj i))
      (childRateNumerator half base label i.val)).flatten

private theorem ofFn_take_castLE {α : Type} {n k : Nat} (f : Fin n → α) (hk : k ≤ n) :
    (List.ofFn f).take k = List.ofFn (fun i : Fin k => f (Fin.castLE hk i)) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < k
  · have hjn := Nat.lt_of_lt_of_le hj hk
    rw [List.getElem?_take_of_lt hj]
    simp only [List.getElem?_ofFn, dite_eq_left hj, dite_eq_left hjn] <;> rfl
  · simp only [List.getElem?_take_eq_none (Nat.le_of_not_gt hj), List.getElem?_ofFn, dite_eq_right hj]

private theorem same_lengths_sum (n m : Nat) : (List.ofFn (fun _ : Fin n => m)).sum = n * m := by
  induction n with
  | zero => simp [List.ofFn_zero]
  | succ n ih => simp only [List.ofFn_succ, List.sum_cons, ih, Nat.succ_mul] <;> ac_rfl

private theorem int_flatten_sum (rows : List (List Int)) :
    rows.flatten.sum = (rows.map List.sum).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.flatten_cons, List.sum_append_int, List.map_cons, List.sum_cons, ih]

/-- The chronological parent leaf list begins with exactly all leaves
of the first j children. This is an actual list boundary, not a rate
identity imposed on an unrelated source command sequence. -/
theorem parent_leaf_prefix_is_first_children (half unit d : Nat) (base : Int) (label : Nat)
    (children : Fin (2 * half) → RateLabels half d) (j : Nat) (hj : j ≤ 2 * half) :
    (orderedLeafPops half unit (d + 1) (.node label children) base).take (j * (2 * half) ^ d) =
      firstChildrenLeafRows half unit d base label children j hj := by
  let f (i : Fin (2 * half)) :=
    orderedLeafPops half unit d (children i) (childRateNumerator half base label i.val)
  let blocks := List.ofFn f
  let lp := (2 * half) ^ d
  have hPrefix : (blocks.take j).flatten = firstChildrenLeafRows half unit d base label children j hj := by
    change ((List.ofFn f).take j).flatten = _
    rw [ofFn_take_castLE f hj] <;> rfl
  have hLength : (blocks.take j).flatten.length = j * lp := by
    rw [hPrefix]
    unfold firstChildrenLeafRows
    simp only [List.length_flatten, List.map_ofFn, Function.comp_def, ordered_leaf_pops_length]
    exact same_lengths_sum j lp
  have hSplit : blocks.flatten = (blocks.take j).flatten ++ (blocks.drop j).flatten := by
    exact (congrArg List.flatten (List.take_append_drop j blocks).symm).trans List.flatten_append
  change ((List.ofFn (fun i : Fin (2 * half) => i)).flatMap f).take (j * lp) = _
  rw [List.flatMap_def, List.map_ofFn]
  change blocks.flatten.take (j * lp) = _
  rw [hSplit, ← hLength, List.take_append_length]
  exact hPrefix

theorem first_children_leaf_rows_sum (half unit d : Nat) (base : Int) (label : Nat)
    (children : Fin (2 * half) → RateLabels half d) (j : Nat) (hj : j ≤ 2 * half) :
    (firstChildrenLeafRows half unit d base label children j hj).sum =
      orderedChildPrefixPops half unit d base label children j hj := by
  unfold firstChildrenLeafRows orderedChildPrefixPops
  rw [int_flatten_sum, List.map_ofFn] <;> rfl

/-- At a chosen parent hole, take the exact global prefix ending before
its jth child. It consists of the fixed outside prefix and the actual
preceding siblings in the filled subtree. -/
theorem filled_parent_true_child_prefix {half d root : Nat}
    (ctx : OutsideRateContext half (d + 1) root) (unit : Nat) (rootBase : Int)
    (label j : Nat) (children : Fin (2 * half) → RateLabels half d) (hj : j ≤ 2 * half) :
    let outside := outsidePrefixPops ctx unit rootBase
    let base := outsideEntryRate ctx rootBase
    let prefixLeaves := outside.length + j * (2 * half) ^ d
    List.take prefixLeaves
      (orderedLeafPops half unit root (fillRateContext ctx (.node label children)) rootBase) =
        outside ++ firstChildrenLeafRows half unit d base label children j hj := by
  let outside := outsidePrefixPops ctx unit rootBase
  let base := outsideEntryRate ctx rootBase
  let inside := orderedLeafPops half unit (d + 1) (.node label children) base
  let count := j * (2 * half) ^ d
  obtain ⟨right, hSplit⟩ := filled_rate_tree_ordered_split ctx (.node label children) unit rootBase
  have hCut : count ≤ inside.length := by
    change j * (2 * half) ^ d ≤
      (orderedLeafPops half unit (d + 1) (.node label children) base).length
    rw [ordered_leaf_pops_length, Nat.pow_succ, Nat.mul_comm ((2 * half) ^ d) (2 * half)]
    exact Nat.mul_le_mul_right _ hj
  change ((orderedLeafPops half unit root (fillRateContext ctx (.node label children))
    rootBase).take (outside.length + count)) =
      outside ++ firstChildrenLeafRows half unit d base label children j hj
  rw [hSplit]
  change ((outside ++ inside ++ right).take (outside.length + count)) = _
  rw [List.append_assoc, List.take_append, Nat.add_sub_cancel_left,
    List.take_of_length_le (Nat.le_add_right outside.length count),
    List.take_append_of_le_length hCut]
  exact congrArg (fun rows => outside ++ rows)
    (parent_leaf_prefix_is_first_children half unit d base label children j hj)

theorem filled_parent_true_child_population_start {half d root : Nat}
    (ctx : OutsideRateContext half (d + 1) root) (unit : Nat) (rootBase : Int)
    (before base label j : Nat) (children : Fin (2 * half) → RateLabels half d) (hj : j ≤ 2 * half)
    (hBefore : (outsidePrefixPops ctx unit rootBase).sum = (before : Int))
    (hBase : outsideEntryRate ctx rootBase = (base : Int)) :
    let prefixLeaves := (outsidePrefixPops ctx unit rootBase).length + j * (2 * half) ^ d
    (List.take prefixLeaves
      (orderedLeafPops half unit root (fillRateContext ctx (.node label children)) rootBase)).sum =
        (labelWindowStart before (2 * half) (unit * (2 * half) ^ d) base j label : Int) := by
  change (List.take ((outsidePrefixPops ctx unit rootBase).length + j * (2 * half) ^ d)
    (orderedLeafPops half unit root (fillRateContext ctx (.node label children)) rootBase)).sum =
      (labelWindowStart before (2 * half) (unit * (2 * half) ^ d) base j label : Int)
  rw [filled_parent_true_child_prefix ctx unit rootBase label j children hj]
  rw [List.sum_append_int, hBefore, hBase, first_children_leaf_rows_sum]
  exact (actual_ordered_label_start before half unit d base label j children hj).symm

end TwoTapes.BalancedRateWindows
