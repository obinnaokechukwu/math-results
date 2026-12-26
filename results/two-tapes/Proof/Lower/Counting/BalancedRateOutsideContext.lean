module

public import BalancedOrderedRateTree

@[expose] public section

/-! Ordered leaf prefixes and parent rates from the fixed outside subtree. -/

namespace TwoTapes.BalancedRateWindows

/-- A one-hole ordered tree at a fixed node. Ancestor labels and the
siblings off the selected path are outside context only. The child at
slot in the siblings argument is never consulted. -/
inductive OutsideRateContext (half target : Nat) : Nat → Type where
  | hole : OutsideRateContext half target target
  | atChild {d : Nat} (label : Nat) (slot : Fin (2 * half))
      (siblings : Fin (2 * half) → RateLabels half d)
      (below : OutsideRateContext half target d) : OutsideRateContext half target (d + 1)

def fillRateContext {half target d : Nat} (ctx : OutsideRateContext half target d)
    (replacement : RateLabels half target) : RateLabels half d :=
  match ctx with
  | .hole => replacement
  | .atChild label slot siblings below =>
    .node label (fun i => if i = slot then fillRateContext below replacement else siblings i)

def outsideEntryRate {half target d : Nat} (ctx : OutsideRateContext half target d)
    (base : Int) : Int :=
  match ctx with
  | .hole => base
  | .atChild label slot _siblings below =>
    outsideEntryRate below (childRateNumerator half base label slot.val)

def outsidePrefixPops {half target d : Nat} (ctx : OutsideRateContext half target d)
    (unit : Nat) (base : Int) : List Int :=
  match ctx with
  | .hole => []
  | @OutsideRateContext.atChild _ _ d label slot siblings below =>
    (List.take slot.val (List.ofFn fun i : Fin (2 * half) =>
      orderedLeafPops half unit d (siblings i) (childRateNumerator half base label i.val))).flatten ++
      outsidePrefixPops below unit (childRateNumerator half base label slot.val)

private theorem ofFn_equal_before {α : Type} {b : Nat} (n : Nat) (f g : Fin b → α)
    (hSame : ∀ i, i.val < n → f i = g i) :
    (List.ofFn f).take n = (List.ofFn g).take n := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · by_cases hb : j < b
    · simp only [List.getElem?_take_of_lt hj, List.getElem?_ofFn, dite_eq_left hb,
        hSame ⟨j, hb⟩ hj]
    · simp only [List.getElem?_take_of_lt hj, List.getElem?_ofFn, dite_eq_right hb]
  · simp only [List.getElem?_take_eq_none (Nat.le_of_not_gt hj)]

private theorem flatten_ofFn_at_slot {α : Type} {b : Nat}
    (f : Fin b → List α) (slot : Fin b) :
    (List.ofFn f).flatten =
      ((List.ofFn f).take slot.val).flatten ++ f slot ++ ((List.ofFn f).drop (slot.val + 1)).flatten := by
  let blocks := List.ofFn f
  have hIn : slot.val < blocks.length := by
    rw [List.length_ofFn]
    exact slot.isLt
  have hGet : blocks[slot.val]'hIn = f slot := List.getElem_ofFn hIn
  have hTake : blocks.take slot.val ++ [f slot] = blocks.take (slot.val + 1) := by
    simpa only [hGet] using List.take_append_getElem hIn
  have hSplit : blocks = blocks.take slot.val ++ [f slot] ++ blocks.drop (slot.val + 1) := by
    rw [hTake, List.take_append_drop]
  calc
    blocks.flatten = (blocks.take slot.val ++ [f slot] ++ blocks.drop (slot.val + 1)).flatten :=
      congrArg List.flatten hSplit
    _ = _ := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] <;> rfl

/-- For every replacement of the actual parent subtree, the prefix is
the same known outside leaf list, followed immediately by the replacement
expanded at its unchanged inherited parent rate. -/
theorem filled_rate_tree_ordered_split {half target d : Nat} (ctx : OutsideRateContext half target d)
    (replacement : RateLabels half target) (unit : Nat) (base : Int) :
    ∃ right : List Int,
      orderedLeafPops half unit d (fillRateContext ctx replacement) base =
        outsidePrefixPops ctx unit base ++
          orderedLeafPops half unit target replacement (outsideEntryRate ctx base) ++ right := by
  induction ctx generalizing base with
  | hole =>
    refine ⟨[], ?_⟩
    simp [fillRateContext, outsidePrefixPops, outsideEntryRate]
  | @atChild d label slot siblings below ih =>
    let actual (i : Fin (2 * half)) :=
      orderedLeafPops half unit d
        (if i = slot then fillRateContext below replacement else siblings i)
        (childRateNumerator half base label i.val)
    let outside (i : Fin (2 * half)) :=
      orderedLeafPops half unit d (siblings i) (childRateNumerator half base label i.val)
    let inherited := childRateNumerator half base label slot.val
    have hEarlier (i : Fin (2 * half)) (hi : i.val < slot.val) : actual i = outside i := by
      have hne : i ≠ slot := by intro he; subst i; exact (Nat.lt_irrefl _ hi)
      simp only [actual, outside, ite_eq_right hne]
    have hTake : (List.ofFn actual).take slot.val = (List.ofFn outside).take slot.val :=
      ofFn_equal_before slot.val actual outside hEarlier
    have hSlot : actual slot =
        orderedLeafPops half unit d (fillRateContext below replacement) inherited := by
      simp [actual, inherited]
    obtain ⟨innerRight, hInner⟩ := ih inherited
    refine ⟨innerRight ++ ((List.ofFn actual).drop (slot.val + 1)).flatten, ?_⟩
    change ((List.ofFn (fun i : Fin (2 * half) => i)).flatMap actual) =
      (((List.ofFn outside).take slot.val).flatten ++ outsidePrefixPops below unit inherited) ++
        orderedLeafPops half unit target replacement (outsideEntryRate below inherited) ++
        (innerRight ++ ((List.ofFn actual).drop (slot.val + 1)).flatten)
    simp only [List.flatMap_def, List.map_ofFn, Function.comp_def]
    rw [flatten_ofFn_at_slot actual slot, hTake, hSlot, hInner]
    simp only [List.append_assoc]

theorem filled_rate_tree_prefix_invariant {half target d : Nat}
    (ctx : OutsideRateContext half target d) (replacement replacement' : RateLabels half target)
    (unit : Nat) (base : Int) :
    List.take (outsidePrefixPops ctx unit base).length
      (orderedLeafPops half unit d (fillRateContext ctx replacement) base) =
    List.take (outsidePrefixPops ctx unit base).length
      (orderedLeafPops half unit d (fillRateContext ctx replacement') base) := by
  obtain ⟨right, hSplit⟩ := filled_rate_tree_ordered_split ctx replacement unit base
  obtain ⟨right', hSplit'⟩ := filled_rate_tree_ordered_split ctx replacement' unit base
  rw [hSplit, hSplit']
  simp only [List.append_assoc, List.take_append_length]

end TwoTapes.BalancedRateWindows
