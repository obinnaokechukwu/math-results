module

public import TrailingOriginalLogicalPopRanks
public import StagedOriginalSampleOutsideArithmetic

@[expose] public section

/-! The actual canonical source's complete original query pop rank.
The historical proof is reused against the exact already compiled
logical store source and actual generated pop table. -/

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows

def prefixLeafPopSum {κ : Nat} (counts : Nat → Fin κ → Nat) (i : Fin κ) : Nat → Nat
  | 0 => 0
  | j + 1 => prefixLeafPopSum counts i j + counts j i

theorem leaf_command_in_its_range {κ : Nat} (counts : Nat → Fin κ → Nat)
    (queryBase leafLen leaf j : Nat) (hLen : 0 < leafLen) (hj : j < leafLen) :
    sourceLeafCommand counts queryBase leafLen (queryBase + leaf * leafLen + j) =
      leafSlotTuple j (counts leaf) := by
  have hRel : queryBase + leaf * leafLen + j - queryBase = leaf * leafLen + j := by omega
  have hQuot : (leaf * leafLen + j) / leafLen = leaf := by
    rw [Nat.mul_comm leaf leafLen, Nat.mul_add_div hLen, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hRem : (leaf * leafLen + j) % leafLen = j := Nat.mul_add_mod_of_lt hj
  simp only [sourceLeafCommand, hRel, hQuot, hRem]

theorem source_pop_rank_inside_leaf {κ : Nat} (counts : Nat → Fin κ → Nat)
    (i : Fin κ) (queryBase leafLen leaf span : Nat) (hLen : 0 < leafLen) (hSpan : span ≤ leafLen) :
    sourcePopRank (sourceLeafCommand counts queryBase leafLen) i (queryBase + leaf * leafLen) span =
      min span (counts leaf i) := by
  induction span with
  | zero => simp [sourcePopRank]
  | succ k ih =>
    have hk : k < leafLen := Nat.lt_of_succ_le hSpan
    have hPrev := ih (Nat.le_of_lt hk)
    have hHere := leaf_command_in_its_range counts queryBase leafLen leaf k hLen hk
    by_cases h : k < counts leaf i
    · have hPop : sourceLeafCommand counts queryBase leafLen (queryBase + leaf * leafLen + k) i =
          .pop := by simpa [leafSlotTuple, h] using congrFun hHere i
      have hm0 : k ≤ counts leaf i := Nat.le_of_lt h
      have hm1 : k + 1 ≤ counts leaf i := Nat.succ_le_of_lt h
      simp [sourcePopRank, hPrev, hPop, Nat.min_eq_left hm0, Nat.min_eq_left hm1]
    · have hTest : sourceLeafCommand counts queryBase leafLen (queryBase + leaf * leafLen + k) i =
          .test := by simpa [leafSlotTuple, h] using congrFun hHere i
      have hm0 : counts leaf i ≤ k := Nat.le_of_not_gt h
      have hm1 : counts leaf i ≤ k + 1 := Nat.le_trans hm0 (Nat.le_succ _)
      simp [sourcePopRank, hPrev, hTest, Nat.min_eq_right hm0, Nat.min_eq_right hm1]

/-- The chronological Pop count at a genuine leaf boundary equals the
sum over exactly those leaf rows, independently for every logical stack. -/
theorem source_pop_rank_at_leaf_boundary {κ : Nat} (counts : Nat → Fin κ → Nat)
    (i : Fin κ) (queryBase leafLen leaf : Nat) (hLen : 0 < leafLen)
    (hCount : ∀ j, counts j i ≤ leafLen) :
    sourcePopRank (sourceLeafCommand counts queryBase leafLen) i queryBase (leaf * leafLen) =
      prefixLeafPopSum counts i leaf := by
  induction leaf with
  | zero => simp [sourcePopRank, prefixLeafPopSum]
  | succ leaf ih =>
    rw [Nat.succ_mul, source_pop_rank_append, ih]
    rw [source_pop_rank_inside_leaf counts i queryBase leafLen leaf leafLen hLen (Nat.le_refl _)]
    rw [Nat.min_eq_right (hCount leaf)] <;> rfl

private theorem prefix_leaf_sum_list {κ : Nat} (counts : Nat → Fin κ → Nat)
    (i : Fin κ) (n : Nat) :
    prefixLeafPopSum counts i n = (List.ofFn fun j : Fin n => counts j.val i).sum := by
  induction n with
  | zero => simp [prefixLeafPopSum, List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ_last]
    simp only [List.sum_append_nat, List.sum_singleton, Fin.val_castSucc, Fin.val_last,
      prefixLeafPopSum, ih]

private theorem nat_list_sum_cast (xs : List Nat) :
    (xs.sum : Int) = (xs.map Int.ofNat).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.sum_cons, List.map_cons, Int.natCast_add, ih] <;> rfl

private theorem generated_prefix_leaf_entries {κ : Nat} (half unit d limit : Nat)
    (trees : Fin κ → RateLabels half d) (i : Fin κ)
    (hLabels : boundedRateLabels half limit d (trees i)) (hSwing : d * limit ≤ 2 * half) :
    (List.ofFn (fun j : Fin ((2 * half) ^ d) =>
      (generatedPopTable half unit d trees j.val i : Int))) =
      orderedLeafPops half unit d (trees i) ((2 * (2 * half) : Nat) : Int) := by
  let rows := orderedLeafPops half unit d (trees i) ((2 * (2 * half) : Nat) : Int)
  have hSize : rows.length = (2 * half) ^ d := ordered_leaf_pops_length half unit d (trees i) _
  change (List.ofFn (fun j : Fin ((2 * half) ^ d) =>
    (generatedPopTable half unit d trees j.val i : Int))) = rows
  apply List.ext_getElem?
  intro k
  by_cases h : k < (2 * half) ^ d
  · have hb : k < rows.length := by simpa only [hSize] using h
    rw [List.getElem?_ofFn, dite_eq_left h, List.getElem?_eq_getElem hb]
    apply congrArg some
    change (generatedLeafPop half unit d (trees i) k : Int) = rows[k]'hb
    rw [generated_leaf_is_actual (trees i) k h]
    have hm : rows[k]'hb ∈ rows := List.mem_of_getElem? (List.getElem?_eq_getElem hb)
    have hv := root_ordered_leaf_population_quarters half unit d limit (trees i) hLabels hSwing
      (rows[k]'hb) hm
    exact Int.toNat_of_nonneg (Int.le_trans (Int.natCast_nonneg _) hv.1)
  · have hb : rows.length ≤ k := by simpa only [hSize] using Nat.le_of_not_gt h
    rw [List.getElem?_ofFn, dite_eq_right h, List.getElem?_eq_none hb]

/-- During its entire actual query tree, each logical store consumes
exactly half the original pushed data. The claim is about the genuine
chronological commands, not just the sum of an assumed pop table. -/
theorem generated_root_source_pops_half {κ : Nat} (half unit d limit queryBase : Nat)
    (trees : Fin κ → RateLabels half d) (i : Fin κ) (hLeaf : 0 < 4 * ((2 * half) * unit))
    (hLabels : ∀ i, boundedRateLabels half limit d (trees i)) (hSwing : d * limit ≤ 2 * half) :
    let leafLen := 4 * ((2 * half) * unit)
    let N := leafLen * (2 * half) ^ d
    sourcePopRank (sourceLeafCommand (generatedPopTable half unit d trees) queryBase leafLen)
      i queryBase N = N / 2 := by
  let leafLen := 4 * ((2 * half) * unit)
  let n := (2 * half) ^ d
  let counts := generatedPopTable half unit d trees
  have hCounts (j : Nat) : counts j i ≤ leafLen := by
    have hThird := (generated_leaf_pop_quarters half unit d limit (trees i)
      (hLabels i) hSwing j).2
    change generatedLeafPop half unit d (trees i) j ≤ 4 * ((2 * half) * unit)
    omega
  have hPopulation : (prefixLeafPopSum counts i n : Int) =
      ((leafLen * n / 2 : Nat) : Int) := by
    rw [prefix_leaf_sum_list, nat_list_sum_cast, List.map_ofFn]
    change (List.ofFn (fun j : Fin ((2 * half) ^ d) =>
      (generatedPopTable half unit d trees j.val i : Int))).sum =
        ((leafLen * n / 2 : Nat) : Int)
    rw [generated_prefix_leaf_entries half unit d limit trees i (hLabels i) hSwing]
    have hHalf := root_population_is_half half unit d (trees i)
    have hAlign : (4 * (2 * half)) * unit = leafLen := by
      dsimp only [leafLen]
      ac_rfl
    rwa [hAlign] at hHalf
  change sourcePopRank (sourceLeafCommand counts queryBase leafLen) i queryBase (leafLen * n) =
    leafLen * n / 2
  rw [Nat.mul_comm leafLen n, source_pop_rank_at_leaf_boundary counts i queryBase leafLen n hLeaf hCounts]
  have hNat : prefixLeafPopSum counts i n = leafLen * n / 2 := by omega
  exact hNat.trans (congrArg (fun z : Nat => z / 2) (Nat.mul_comm leafLen n))

theorem source_pop_rank_monotone {κ : Nat} (source : Nat → QueryTuple κ) (i : Fin κ)
    (queryBase a b : Nat) (h : a ≤ b) : sourcePopRank source i queryBase a ≤ sourcePopRank source i queryBase b := by
  induction b generalizing a with
  | zero =>
    have he : a = 0 := Nat.eq_zero_of_le_zero h
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a = b + 1
    · subst a
      exact Nat.le_refl _
    · have hb : a ≤ b := by omega
      exact Nat.le_trans (ih a hb) (Nat.le_add_right _ _)

/-- The exact original complete canonical sample supplies N/2 actual
pops on each original store during the N-slot query period. -/
theorem original_paper_canonical_source_pops_half
    {κ half depth r : Nat} (N unit : Nat)
    (sample : LabelTreeSample half (Fin κ → Fin r) depth)
    (i : Fin κ) (leafPos : 0 < 4 * ((2 * half) * unit))
    (extent : (4 * ((2 * half) * unit)) * (2 * half) ^ depth = N)
    (swing : depth * r ≤ 2 * half) :
    sourcePopRank (sourceLeafCommand (samplePopTable unit sample) N (4 * ((2 * half) * unit)))
      i N N = N / 2 := by
  have physical := generated_root_source_pops_half half unit depth r N
    (fun j => labelTreeToRates half (fun z => (z j).val) depth sample) i leafPos
    (fun j => complete_sample_labels_bounded sample j) swing
  have sameSample : samplePopTable unit sample =
      generatedPopTable half unit depth (fun j => labelTreeToRates half (fun z => (z j).val) depth sample) :=
    rfl
  rw [sameSample]
  simpa only [extent] using physical

/-- Even the last original query prefix leaves actual data on every
store. This proves the physical nonempty prerequisite for pop/test on
the full canonical query, not just its selected decoder positions. -/
theorem original_paper_canonical_query_stack_nonempty
    {κ half depth r : Nat} (N unit : Nat)
    (sample : LabelTreeSample half (Fin κ → Fin r) depth) (words : Fin κ → Fin N → Bool)
    (i : Fin κ) (used : Nat) (usedFits : used ≤ N) (nPos : 0 < N)
    (leafPos : 0 < 4 * ((2 * half) * unit))
    (extent : (4 * ((2 * half) * unit)) * (2 * half) ^ depth = N)
    (swing : depth * r ≤ 2 * half) :
    logicalQueryStack (sourceLeafCommand (samplePopTable unit sample) N (4 * ((2 * half) * unit)))
      i N (List.ofFn (words i)) used ≠ [] := by
  let query := sourceLeafCommand (samplePopTable unit sample) N (4 * ((2 * half) * unit))
  have total : sourcePopRank query i N N = N / 2 :=
    original_paper_canonical_source_pops_half N unit sample i leafPos extent swing
  have before := source_pop_rank_monotone query i N used N usedFits
  rw [total] at before
  have enough : sourcePopRank query i N used < N :=
    Nat.lt_of_le_of_lt before (Nat.div_lt_self nPos (by decide))
  intro empty
  have suffix : logicalQueryStack query i N (List.ofFn (words i)) used =
      (List.ofFn (words i)).drop (sourcePopRank query i N used) :=
    logical_query_stack_drop query i N (List.ofFn (words i)) used
  have vanished : (List.ofFn (words i)).drop (sourcePopRank query i N used) = [] :=
    suffix.symm.trans empty
  have length := congrArg List.length vanished
  have impossible : N - sourcePopRank query i N used = 0 := by
    simpa only [List.length_drop, List.length_ofFn, List.length_nil] using length
  omega

end TwoTapes.StagedDecoder
