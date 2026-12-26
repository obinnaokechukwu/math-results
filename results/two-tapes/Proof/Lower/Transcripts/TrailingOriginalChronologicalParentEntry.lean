module

public import StagedRateParentChronology
public import StagedOriginalSamplePopCore
public import TrailingOriginalObservedPrefixReplay

@[expose] public section

/-! The original interpreter at the literal parent cut of the complete ordered label tree. -/

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows

def filledContextPopTable {κ half target d : Nat} (unit : Nat)
    (ctx : Fin κ → OutsideRateContext half target d)
    (replacement : Fin κ → RateLabels half target) : Nat → Fin κ → Nat :=
  generatedPopTable half unit d (fun i => fillRateContext (ctx i) (replacement i))

/-- Every actual source row strictly before the chosen parent leaf boundary
is invariant under replacing all labels inside that parent. -/
theorem outside_prefix_generated_pop_table_same {κ half target d : Nat}
    (unit before : Nat) (ctx : Fin κ → OutsideRateContext half target d)
    (first second : Fin κ → RateLabels half target)
    (hBefore : ∀ i,
      before ≤ (outsidePrefixPops (ctx i) unit ((2 * (2 * half) : Nat) : Int)).length)
    (leaf : Nat) (hLeaf : leaf < before) :
    filledContextPopTable unit ctx first leaf = filledContextPopTable unit ctx second leaf := by
  funext i
  have hi : leaf < (outsidePrefixPops (ctx i) unit ((2 * (2 * half) : Nat) : Int)).length :=
    Nat.lt_of_lt_of_le hLeaf (hBefore i)
  have hPrefix := filled_rate_tree_prefix_invariant (ctx i) (first i) (second i)
    unit ((2 * (2 * half) : Nat) : Int)
  have hIndex := congrArg (fun rows : List Int => rows[leaf]?) hPrefix
  simp only [List.getElem?_take_of_lt hi] at hIndex
  exact congrArg (fun value : Option Int => (value.getD (((2 * half) * unit : Nat) : Int)).toNat) hIndex

/-- Absolute ordinals strictly before the chosen parent boundary consult
the same commands under every inside-subtree label assignment. -/
theorem outside_prefix_source_commands_same {κ half target d : Nat}
    (unit before queryBase leafLen : Nat) (hLen : 0 < leafLen)
    (ctx : Fin κ → OutsideRateContext half target d) (first second : Fin κ → RateLabels half target)
    (hBefore : ∀ i,
      before ≤ (outsidePrefixPops (ctx i) unit ((2 * (2 * half) : Nat) : Int)).length)
    (ordinal : Nat) (hQuery : queryBase ≤ ordinal)
    (hOrdinal : ordinal < queryBase + before * leafLen) :
    sourceLeafCommand (filledContextPopTable unit ctx first) queryBase leafLen ordinal =
      sourceLeafCommand (filledContextPopTable unit ctx second) queryBase leafLen ordinal := by
  have hRel : ordinal - queryBase < before * leafLen := by omega
  have hIndex : (ordinal - queryBase) / leafLen < before :=
    (Nat.div_lt_iff_lt_mul hLen).mpr hRel
  have hTable := outside_prefix_generated_pop_table_same unit before ctx first second hBefore
    ((ordinal - queryBase) / leafLen) hIndex
  simp only [sourceLeafCommand, hTable]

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
theorem outside_sample_prefix_length {half target d : Nat} {Atom : Type}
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

theorem sample_pop_table_materializes_fixed_context {κ half target d r : Nat}
    (unit : Nat) (loc : FixedRateLocation half target d)
    (outside : OutsideLabelSample (Fin κ → Fin r) loc)
    (inside : LabelTreeSample half (Fin κ → Fin r) target) :
    samplePopTable unit (joinLabelSample loc (outside, inside)) =
      filledContextPopTable unit
        (fun i => outsideSampleToRateContext (fun z => (z i).val) loc outside)
        (fun i => labelTreeToRates half (fun z => (z i).val) target inside) := by
  have hTrees :
      (fun i : Fin κ => labelTreeToRates half (fun z => (z i).val) d
        (joinLabelSample loc (outside, inside))) =
      fun i => fillRateContext (outsideSampleToRateContext (fun z => (z i).val) loc outside)
        (labelTreeToRates half (fun z => (z i).val) target inside) := by
    funext i
    exact joined_sample_is_context_fill (fun z => (z i).val) loc (outside, inside)
  unfold samplePopTable filledContextPopTable
  rw [hTrees]

end TwoTapes.StagedDecoder

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource

/-- This is the complete original command word, not a restriction to a
staged query oracle. Inside replacements share all loaded binary words
and every external label of the actual ordered rate tree. -/
def trailingOriginalFixedOutsideCommands {κ N half target H r : Nat}
    (T unit q : Nat) (words : Fin κ → Fin N → Bool)
    (loc : FixedRateLocation half target H)
    (outside : OutsideLabelSample (Fin κ → Fin r) loc)
    (inside : LabelTreeSample half (Fin κ → Fin r) target) :
    CommandSchedule (StoreTuple κ) :=
  paperBinaryStoreCommands N T words
    (sourceLeafCommand (samplePopTable unit (joinLabelSample loc (outside, inside))) N (4 * q))

/-- For the exact source-tree rank and its measured ledger parent cut,
all actual bounded cut observations agree under inside relabeling.
This includes all parent-entry tapes, heads, control, cursor, latch,
and the full list of actual reports, or no observation on both sides. -/
theorem trailing_original_fixed_outside_parent_cut_eq
    {p κ N half H r : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K unit q : Nat) (positive : 0 < q) (hb : 0 < 2 * half)
    (words : Fin κ → Fin N → Bool) (initial : ReplayState p Q Sym) (v : Parent (2 * half) H)
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (first second : LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v + 1)) :
    runTrailingToReply M
      (trailingOriginalFixedOutsideCommands T unit q words (actualRateParentLocation half H hb v)
        outside first) coins (parentStart (2 * half) H (4 * q) N v) K (trailingInitial initial) =
    runTrailingToReply M
      (trailingOriginalFixedOutsideCommands T unit q words (actualRateParentLocation half H hb v)
        outside second) coins (parentStart (2 * half) H (4 * q) N v) K (trailingInitial initial) := by
  let loc := actualRateParentLocation half H hb v
  let ctx (i : Fin κ) :=
    outsideSampleToRateContext (fun z : Fin κ → Fin r => (z i).val) loc outside
  let firstLabels (i : Fin κ) :=
    labelTreeToRates half (fun z : Fin κ → Fin r => (z i).val) (rateChildDepth v + 1) first
  let secondLabels (i : Fin κ) :=
    labelTreeToRates half (fun z : Fin κ → Fin r => (z i).val) (rateChildDepth v + 1) second
  have sameLength (i : Fin κ) : locationLeadingLeaves loc ≤
      (outsidePrefixPops (ctx i) unit ((2 * (2 * half) : Nat) : Int)).length :=
    Nat.le_of_eq (outside_sample_prefix_length (fun z : Fin κ → Fin r => (z i).val) loc
      outside unit ((2 * (2 * half) : Nat) : Int)).symm
  have sameFirst : samplePopTable unit (joinLabelSample loc (outside, first)) =
      filledContextPopTable unit ctx firstLabels :=
    sample_pop_table_materializes_fixed_context unit loc outside first
  have sameSecond : samplePopTable unit (joinLabelSample loc (outside, second)) =
      filledContextPopTable unit ctx secondLabels :=
    sample_pop_table_materializes_fixed_context unit loc outside second
  have zeroStart : locationLeadingLeaves loc * (4 * q) = parentStart (2 * half) H (4 * q) 0 v :=
    (actual_rate_parent_and_child_chronology half H (4 * q) hb v ⟨0, hb⟩).1
  have parentCut : N + locationLeadingLeaves loc * (4 * q) =
      parentStart (2 * half) H (4 * q) N v := by
    rw [zeroStart]
    simp only [parentStart, Nat.zero_add]
  apply trailing_first_reply_cut_input_noninterference
  intro ordinal before
  have beforeLeaf : ordinal < N + locationLeadingLeaves loc * (4 * q) := by
    rw [parentCut]
    exact before
  change paperBinaryStoreCommands N T words
      (sourceLeafCommand (samplePopTable unit (joinLabelSample loc (outside, first))) N (4 * q)) ordinal =
    paperBinaryStoreCommands N T words
      (sourceLeafCommand (samplePopTable unit (joinLabelSample loc (outside, second))) N (4 * q)) ordinal
  rw [sameFirst, sameSecond]
  by_cases active : ordinal < T
  · by_cases loading : ordinal < N
    · simp [paperBinaryStoreCommands, active, loading]
    · by_cases querying : ordinal < N + N
      · have commandEq := outside_prefix_source_commands_same unit (locationLeadingLeaves loc)
          N (4 * q) (by omega) ctx firstLabels secondLabels sameLength ordinal
          (Nat.le_of_not_gt loading) beforeLeaf
        simp [paperBinaryStoreCommands, active, loading, querying, commandEq]
      · simp [paperBinaryStoreCommands, active, loading, querying]
  · simp [paperBinaryStoreCommands, active]

/-- An actual successful original full bounded run produces this one
parent-entry physical state and literal report prefix for every inside
replacement, at the same fuel and on the same coin table. Parent-cut
coverage is deduced from the original full query length, not assumed
as a second successful run or chosen tape state. -/
theorem trailing_original_completed_sample_has_shared_parent_entry
    {p κ N half H r : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K unit q : Nat) (positive : 0 < q) (hb : 0 < 2 * half)
    (querySize : (2 * half) ^ H * (4 * q) = N) (horizon : N + N ≤ T)
    (words : Fin κ → Fin N → Bool) (initial : ReplayState p Q Sym) (starts : initial.header.ordinal = 0)
    (v : Parent (2 * half) H)
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (first : LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v + 1))
    {finish : TrailingState p Q Sym (StoreTuple κ)}
    {rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (observed : runTrailingToReply M
      (trailingOriginalFixedOutsideCommands T unit q words (actualRateParentLocation half H hb v)
        outside first) coins T K (trailingInitial initial) = some (finish, rows)) :
    ∃ (mid : TrailingState p Q Sym (StoreTuple κ))
      (before after : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))),
      rows = before ++ after ∧
      ∀ replacement : LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v + 1),
        runTrailingToReply M
          (trailingOriginalFixedOutsideCommands T unit q words (actualRateParentLocation half H hb v)
            outside replacement) coins (parentStart (2 * half) H (4 * q) N v) K
            (trailingInitial initial) = some (mid, before) := by
  let addr := parentStart (2 * half) H (4 * q) N v
  let loc := actualRateParentLocation half H hb v
  let input := trailingOriginalFixedOutsideCommands T unit q words loc outside first
  have zeroBound : parentStart (2 * half) H (4 * q) 0 v ≤ N := by
    have fit := actual_rate_child_end_fits_query (4 * q) v (⟨0, hb⟩ : Fin (2 * half))
    rw [querySize] at fit
    omega
  have addrOffset : addr = N + parentStart (2 * half) H (4 * q) 0 v := by
    simp only [addr, parentStart, Nat.zero_add]
  have covered : addr ≤ T := by omega
  have notEarlier : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.ordinal ≤ addr := by
    change initial.header.ordinal ≤ addr
    rw [starts]
    exact Nat.zero_le _
  obtain ⟨mid, before, after, pref, hSplit⟩ :=
    trailing_original_observed_run_has_exact_cut_prefix M input coins T addr K
      ⟨notEarlier, covered⟩ observed
  refine ⟨mid, before, after, hSplit, ?_⟩
  intro replacement
  have same := trailing_original_fixed_outside_parent_cut_eq M coins T K unit q positive hb
    words initial v outside first replacement
  exact same.symm.trans pref

end TwoTapes.TrailingInput
