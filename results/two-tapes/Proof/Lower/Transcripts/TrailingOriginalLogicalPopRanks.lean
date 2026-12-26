module

public import TrailingOriginalSelectedWholeError

@[expose] public section

/-! Actual original logical stack bits and the exact leaf-aligned query schedule. -/

namespace TwoTapes.StagedDecoder

/-- Count logical pops in [first,first+span), excluding the next command. -/
def sourcePopRank {κ : Nat} (source : Nat → QueryTuple κ) (i : Fin κ)
    (first : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => sourcePopRank source i first j +
    if source (first + j) i = .pop then 1 else 0

theorem reverse_loaded_stack_top_order (word : List Bool) : reverseLoadedStack word = word := by
  simp [reverseLoadedStack]

theorem source_pop_rank_append {κ : Nat} (source : Nat → QueryTuple κ) (i : Fin κ)
    (first a b : Nat) :
    sourcePopRank source i first (a + b) =
      sourcePopRank source i first a + sourcePopRank source i (first + a) b := by
  induction b with
  | zero => simp [sourcePopRank]
  | succ b ih =>
    change sourcePopRank source i first (a + b) +
        (if source (first + (a + b)) i = .pop then 1 else 0) =
      sourcePopRank source i first a +
        (sourcePopRank source i (first + a) b +
          (if source ((first + a) + b) i = .pop then 1 else 0))
    rw [ih]
    simp only [Nat.add_assoc]

/-- The actual stack top after a query prefix is the unpopped suffix of
the original word; tests keep it unchanged. -/
theorem logical_query_stack_drop {κ : Nat} (source : Nat → QueryTuple κ) (i : Fin κ)
    (queryBase : Nat) (word : List Bool) (j : Nat) :
    logicalQueryStack source i queryBase word j = word.drop (sourcePopRank source i queryBase j) := by
  induction j with
  | zero => simp [logicalQueryStack, sourcePopRank, reverse_loaded_stack_top_order]
  | succ j ih =>
    by_cases h : source (queryBase + j) i = .pop
    · simp [logicalQueryStack, sourcePopRank, h, ih, ← List.drop_one]
    · simp [logicalQueryStack, sourcePopRank, h, ih]

theorem true_stage_pop_bit_rank {κ : Nat} (source : Nat → QueryTuple κ) (i : Fin κ)
    (queryBase : Nat) (word : List Bool) (j : Nat) (hPop : source (queryBase + j) i = .pop) :
    trueStagePopBit source i queryBase word j = word[sourcePopRank source i queryBase j]? := by
  rw [trueStagePopBit, ite_eq_left hPop, logical_query_stack_drop, List.head?_drop]

/-- A pop counter on an actual finite command span cannot exceed the
number of commands in that span. -/
theorem trailing_original_source_pop_rank_le_span {κ : Nat}
    (source : Nat → QueryTuple κ) (i : Fin κ) (first span : Nat) :
    sourcePopRank source i first span ≤ span := by
  induction span with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    change sourcePopRank source i first j +
      (if source (first + j) i = .pop then 1 else 0) ≤ j + 1
    split <;> omega

/-- Two selected indices at which a real pop occurs have different
ranks. No pseudo offset is used for a test. -/
theorem trailing_original_source_pop_rank_strict_after_pop {κ : Nat}
    (source : Nat → QueryTuple κ) (i : Fin κ) (first a b : Nat) (order : a < b)
    (earlierPop : source (first + a) i = .pop) :
    sourcePopRank source i first a < sourcePopRank source i first b := by
  have atNext : sourcePopRank source i first (a + 1) =
      sourcePopRank source i first a + 1 := by
    simp [sourcePopRank, earlierPop]
  have hSplit : a + 1 + (b - (a + 1)) = b := Nat.add_sub_of_le (Nat.succ_le_of_lt order)
  have pieces := source_pop_rank_append source i first (a + 1) (b - (a + 1))
  rw [hSplit, atNext] at pieces
  omega

/-- A real original query leaf slot submits exactly the Pop or Test
dictated by the actual population and its in-leaf position. -/
theorem trailing_original_source_leaf_slot_exact {κ : Nat}
    (global : Nat → Fin κ → Nat) (base leafLen leaf slot : Nat)
    (positive : 0 < leafLen) (inside : slot < leafLen) (i : Fin κ) :
    sourceLeafCommand global base leafLen (base + leaf * leafLen + slot) i =
      if slot < global leaf i then .pop else .test := by
  have relative : base + leaf * leafLen + slot - base = leaf * leafLen + slot := by omega
  have atLeaf : (leaf * leafLen + slot) / leafLen = leaf := by
    rw [Nat.add_comm (leaf * leafLen) slot, Nat.add_mul_div_right slot leaf positive,
      Nat.div_eq_of_lt inside, Nat.zero_add]
  have atSlot : (leaf * leafLen + slot) % leafLen = slot := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt inside]
  simp only [sourceLeafCommand, relative, atLeaf, atSlot, leafSlotTuple]

/-- The exact logical pop count inside the first s slots of an actual
complete leaf, before any command in a following leaf. -/
theorem trailing_original_leaf_prefix_pop_rank {κ : Nat}
    (global : Nat → Fin κ → Nat) (base leafLen leaf : Nat) (positive : 0 < leafLen)
    (i : Fin κ) (span : Nat) (within : span ≤ leafLen) :
    sourcePopRank (sourceLeafCommand global base leafLen) i (base + leaf * leafLen) span =
      min span (global leaf i) := by
  induction span with
  | zero => simp [sourcePopRank]
  | succ j ih =>
    have atSlot : j < leafLen := Nat.lt_of_succ_le within
    have previous := ih (Nat.le_of_lt atSlot)
    change sourcePopRank (sourceLeafCommand global base leafLen) i (base + leaf * leafLen) j +
      (if sourceLeafCommand global base leafLen (base + leaf * leafLen + j) i = .pop then 1 else 0) =
        min (j + 1) (global leaf i)
    rw [previous, trailing_original_source_leaf_slot_exact global base leafLen leaf j positive atSlot i]
    by_cases pop : j < global leaf i
    · rw [Nat.min_eq_left (Nat.le_of_lt pop), Nat.min_eq_left (Nat.succ_le_of_lt pop)]
      simp [pop]
    · have bound : global leaf i ≤ j := Nat.le_of_not_gt pop
      rw [Nat.min_eq_right bound, Nat.min_eq_right (Nat.le_trans bound (Nat.le_succ j))]
      simp [pop]

/-- At every actual leaf boundary the chronological pop rank is the
literal population of all earlier whole leaves. -/
theorem trailing_original_source_prefix_pop_rank_is_leaf_sum {κ : Nat}
    (global : Nat → Fin κ → Nat) (base leafLen : Nat) (positive : 0 < leafLen)
    (i : Fin κ) (allLegal : ∀ leaf : Nat, global leaf i ≤ leafLen) (leaves : Nat) :
    sourcePopRank (sourceLeafCommand global base leafLen) i base (leaves * leafLen) =
      (List.ofFn (fun l : Fin leaves => global l.val i)).sum := by
  induction leaves with
  | zero => simp [sourcePopRank]
  | succ leaves ih =>
    rw [Nat.succ_mul, source_pop_rank_append, ih, List.ofFn_succ_last, List.sum_append_nat, List.sum_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [trailing_original_leaf_prefix_pop_rank global base leafLen leaves positive i leafLen (Nat.le_refl _),
      Nat.min_eq_right (allLegal leaves)]

/-- Exact chronological order of the first-quarter selected positions. -/
theorem trailing_original_selected_stage_strictly_ordered (q ν : Nat)
    (a b : Fin ν) (order : a.val < b.val) :
    selectedStage q ν a < selectedStage q ν b := by
  have count (k : Nat) : quarterStage q k = k + 3 * (k / q * q) := by
    have division := Nat.div_add_mod' k q
    have arithmetic : k / q * (4 * q) = 4 * (k / q * q) := by ac_rfl
    unfold quarterStage
    rw [arithmetic]
    omega
  have quotient : a.val / q ≤ b.val / q := Nat.div_le_div_right (Nat.le_of_lt order)
  have multiplied := Nat.mul_le_mul_right q quotient
  change quarterStage q a.val < quarterStage q b.val
  rw [count, count]
  omega

/-- All coordinates are Pop in each paper-selected first-quarter slot
of this leaf-aligned child, when their actual leaf counts are at least q. -/
theorem trailing_original_selected_leaf_slot_is_pop {κ : Nat}
    (global : Nat → Fin κ → Nat) (base q leaf ν : Nat) (positive : 0 < q)
    (allPops : ∀ l : Nat, ∀ i : Fin κ, q ≤ global l i)
    (k : Fin ν) (i : Fin κ) :
    sourceLeafCommand global base (4 * q) (base + leaf * (4 * q) + selectedStage q ν k) i = .pop := by
  have ordinal : base + leaf * (4 * q) + selectedStage q ν k =
      base + (leaf + k.val / q) * (4 * q) + k.val % q := by
    simp only [selectedStage, quarterStage, Nat.add_mul, Nat.add_assoc]
  have within := Nat.mod_lt k.val positive
  rw [ordinal, trailing_original_source_leaf_slot_exact global base (4 * q) (leaf + k.val / q)
    (k.val % q) (by omega) (by omega) i]
  exact ite_eq_left (Nat.lt_of_lt_of_le within (allPops (leaf + k.val / q) i))

end TwoTapes.StagedDecoder
