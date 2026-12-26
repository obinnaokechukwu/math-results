module

public import BalancedRateWindows

@[expose] public section

/-! Cancellation of all finer labels in the ordered query subtree. -/

namespace TwoTapes.BalancedRateWindows

inductive RateLabels (half : Nat) : Nat → Type where
  | leaf : RateLabels half 0
  | node {d : Nat} (label : Nat) (children : Fin (2 * half) → RateLabels half d) :
      RateLabels half (d + 1)

def childRateNumerator (half : Nat) (base : Int) (label j : Nat) : Int :=
  base + (label : Int) * (if j < half then 1 else -1)

/-- Enumerate actual leaf pop counts in chronological order. Each leaf
has the same stage length 4b*unit, so its integer pop count is its
rate numerator times unit, with the same denominator 4b throughout. -/
def orderedLeafPops (half unit : Nat) : (d : Nat) → RateLabels half d → Int → List Int
  | 0, .leaf, base => [(unit : Int) * base]
  | d + 1, .node label children, base =>
    (List.ofFn fun i : Fin (2 * half) => i).flatMap fun i =>
      orderedLeafPops half unit d (children i) (childRateNumerator half base label i.val)

/-- Sum the ordered leaf populations of exactly the first j children.
The Fin cast is an initial index embedding, not a permutation of labels. -/
def orderedChildPrefixPops (half unit d : Nat) (base : Int) (label : Nat)
    (children : Fin (2 * half) → RateLabels half d) (j : Nat) (hj : j ≤ 2 * half) : Int :=
  (List.ofFn fun i : Fin j => (orderedLeafPops half unit d (children (Fin.castLE hj i))
    (childRateNumerator half base label i.val)).sum).sum

private theorem sum_flat_pop_lists {α : Type} (rows : List α) (f : α → List Int) :
    (rows.flatMap f).sum = (rows.map (fun a => (f a).sum)).sum := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.sum_append_int, ih]

private theorem signed_child_pop_fin_sum (half unit : Nat) (base : Int) (label j : Nat) :
    (List.ofFn fun i : Fin j => signedChildPops unit half base label i.val).sum =
      signedPrefixPops unit half base label j := by
  induction j with
  | zero => simp [List.ofFn_zero, signedPrefixPops]
  | succ j ih =>
    rw [List.ofFn_succ_last]
    simp only [List.sum_append_int, List.sum_singleton, Fin.val_castSucc, Fin.val_last, ih]
    rfl

/-- At every depth the ordered leaf populations sum to node length
times its own rate. Labels inside the node disappear from this sum. -/
theorem ordered_leaf_pops_sum (half unit d : Nat) (tree : RateLabels half d) (base : Int) :
    (orderedLeafPops half unit d tree base).sum = ((unit * (2 * half) ^ d : Nat) : Int) * base := by
  induction d generalizing base with
  | zero =>
    cases tree
    simp [orderedLeafPops]
  | succ d ih =>
    cases tree with
    | node z children =>
      let unitChild := unit * (2 * half) ^ d
      let pops (i : Fin (2 * half)) :=
        orderedLeafPops half unit d (children i) (childRateNumerator half base z i.val)
      have hEach (i : Fin (2 * half)) :
          (pops i).sum = signedChildPops unitChild half base z i.val := by
        dsimp only [pops]
        rw [ih]
        rfl
      change ((List.ofFn fun i : Fin (2 * half) => i).flatMap pops).sum =
        ((unit * (2 * half) ^ (d + 1) : Nat) : Int) * base
      rw [sum_flat_pop_lists]
      simp only [List.map_ofFn, Function.comp_def, hEach]
      rw [signed_child_pop_fin_sum, parent_label_cancels]
      simp only [unitChild, Nat.pow_succ, Int.natCast_mul, Int.mul_assoc]

/-- Each child in the prefix contributes its own rate times its length,
even if earlier siblings contained arbitrary finer labels. -/
theorem ordered_child_prefix_pops_exact (half unit d : Nat) (base : Int) (label : Nat)
    (children : Fin (2 * half) → RateLabels half d) (j : Nat) (hj : j ≤ 2 * half) :
    orderedChildPrefixPops half unit d base label children j hj =
      signedPrefixPops (unit * (2 * half) ^ d) half base label j := by
  have hEach (i : Fin j) :
      (orderedLeafPops half unit d (children (Fin.castLE hj i))
        (childRateNumerator half base label i.val)).sum =
        signedChildPops (unit * (2 * half) ^ d) half base label i.val := by
    rw [ordered_leaf_pops_sum] <;> rfl
  unfold orderedChildPrefixPops
  simp only [hEach]
  exact signed_child_pop_fin_sum half (unit * (2 * half) ^ d) base label j

theorem earlier_children_totals_ignore_finer_labels (half unit d : Nat) (base : Int) (label : Nat)
    (children children' : Fin (2 * half) → RateLabels half d) (j : Nat) (hj : j ≤ 2 * half) :
    orderedChildPrefixPops half unit d base label children j hj =
      orderedChildPrefixPops half unit d base label children' j hj := by
  rw [ordered_child_prefix_pops_exact, ordered_child_prefix_pops_exact]

/-- When the parent counter is the true number of preceding pops, the
displayed source start is exactly its old count plus the total true
ordered leaf population of the preceding siblings. -/
theorem actual_ordered_label_start (before half unit d base label j : Nat)
    (children : Fin (2 * half) → RateLabels half d) (hj : j ≤ 2 * half) :
    (labelWindowStart before (2 * half) (unit * (2 * half) ^ d) base j label : Int) =
      (before : Int) + orderedChildPrefixPops half unit d (base : Int) label children j hj := by
  rw [ordered_child_prefix_pops_exact]
  exact label_window_start_formula before (unit * (2 * half) ^ d) base half j label hj

/-- The root rate 1/2 therefore consumes exactly half of the original
pushed bit count. No choice of any descendant labels changes this. -/
theorem root_population_is_half (half unit d : Nat) (tree : RateLabels half d) :
    (orderedLeafPops half unit d tree ((2 * (2 * half) : Nat) : Int)).sum =
      (((4 * (2 * half) * unit * (2 * half) ^ d) / 2 : Nat) : Int) := by
  have hSize : 4 * (2 * half) * unit * (2 * half) ^ d =
      (unit * (2 * half) ^ d * (2 * (2 * half))) * 2 := by
    rw [show (4 : Nat) = 2 * 2 from rfl]
    ac_rfl
  rw [ordered_leaf_pops_sum, hSize, Nat.mul_div_cancel _ (by decide)]
  exact (Int.natCast_mul _ _).symm

end TwoTapes.BalancedRateWindows
