module

public import TrailingOriginalPaperCanonicalSourcePopCount
public import TrailingOriginalVirtualStorePostMoveReport

@[expose] public section

/-! On the original finite store word, the literal stack at each
pre-action stage is the reverse-load suffix or the actual surviving
query suffix. No oracle or successful-run assumption is used. -/

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows

def originalPaperWordStackAt {κ N : Nat}
    (words : Fin κ → Fin N → Bool) (query : Nat → QueryTuple κ)
    (i : Fin κ) (n : Nat) : List Bool :=
  if n < N then (List.ofFn (words i)).drop (N-n)
  else logicalQueryStack query i N (List.ofFn (words i)) (min (n-N) N)

private theorem paper_stack_at_loading {κ N : Nat} (words : Fin κ → Fin N → Bool)
    (query : Nat → QueryTuple κ) (i : Fin κ) {n : Nat} (within : n ≤ N) :
    originalPaperWordStackAt words query i n = (List.ofFn (words i)).drop (N-n) := by
  by_cases earlier : n < N
  · simp only [originalPaperWordStackAt, ite_eq_left earlier]
  · have exactCut : n = N := by omega
    subst n
    simp [originalPaperWordStackAt, logicalQueryStack, reverse_loaded_stack_top_order]

private theorem paper_stack_after_loading {κ N : Nat} (words : Fin κ → Fin N → Bool)
    (query : Nat → QueryTuple κ) (i : Fin κ) {n : Nat} (after : N ≤ n) :
    originalPaperWordStackAt words query i n =
      logicalQueryStack query i N (List.ofFn (words i)) (min (n-N) N) := by
  simp only [originalPaperWordStackAt, ite_eq_right (Nat.not_lt.mpr after)]

private theorem paper_source_push_command {κ N : Nat} (T n : Nat)
    (words : Fin κ → Fin N → Bool) (query : Nat → QueryTuple κ)
    (inside : n < T) (loading : n < N) :
    paperBinaryStoreCommands N T words query n =
      some (fun i => StoreOp.push (words i ⟨N-(n+1), by omega⟩)) := by
  simp only [paperBinaryStoreCommands, ite_eq_left inside, dite_eq_left loading]

private theorem paper_source_query_command {κ N : Nat} (T n : Nat)
    (words : Fin κ → Fin N → Bool) (query : Nat → QueryTuple κ)
    (inside : n < T) (after : N ≤ n) (querying : n < N+N) :
    paperBinaryStoreCommands N T words query n = some (queryStoreTuple (query n)) := by
  simp only [paperBinaryStoreCommands, ite_eq_left inside, dite_eq_right (Nat.not_lt.mpr after),
    ite_eq_left querying]

private theorem paper_source_padding_command {κ N : Nat} (T n : Nat)
    (words : Fin κ → Fin N → Bool) (query : Nat → QueryTuple κ)
    (inside : n < T) (after : N ≤ n) (padding : N+N ≤ n) :
    paperBinaryStoreCommands N T words query n = some (fun _ => StoreOp.test) := by
  simp only [paperBinaryStoreCommands, ite_eq_left inside, dite_eq_right (Nat.not_lt.mpr after),
    ite_eq_right (Nat.not_lt.mpr padding)]

/-- The original tape frame begins with the actual empty stores. -/
theorem original_paper_word_stack_starts_empty {κ N : Nat} (words : Fin κ → Fin N → Bool)
    (query : Nat → QueryTuple κ) (i : Fin κ) : originalPaperWordStackAt words query i 0 = [] := by
  rw [paper_stack_at_loading words query i (Nat.zero_le N), Nat.sub_zero]
  have size : (List.ofFn (words i)).length = N := List.length_ofFn
  exact List.drop_of_length_le (Nat.le_of_eq size)

/-- The single actual scheduled command advances the literal
pre-action stack model to its exact next-stage state. -/
theorem original_paper_word_stack_actual_update {κ N : Nat} (T n : Nat)
    (words : Fin κ → Fin N → Bool) (query : Nat → QueryTuple κ)
    (commands : StoreTuple κ) (inside : n < T)
    (actual : paperBinaryStoreCommands N T words query n = some commands) (i : Fin κ) :
    originalPaperWordStackAt words query i (n+1) =
      originalVirtualStoreStackNext (commands i) (originalPaperWordStackAt words query i n) := by
  by_cases loading : n < N
  · have pushed := Option.some.inj (actual.symm.trans
      (paper_source_push_command T n words query inside loading))
    rw [paper_stack_at_loading words query i (Nat.succ_le_of_lt loading),
      paper_stack_at_loading words query i (Nat.le_of_lt loading), pushed]
    have hi : N-(n+1) < (List.ofFn (words i)).length := by
      rw [List.length_ofFn]
      omega
    have cut : (N-(n+1))+1 = N-n := by omega
    simpa only [List.getElem_ofFn, cut, originalVirtualStoreStackNext] using
      (List.drop_eq_getElem_cons hi)
  · have after : N ≤ n := Nat.le_of_not_gt loading
    have later : N ≤ n+1 := Nat.le_trans after (Nat.le_succ _)
    rw [paper_stack_after_loading words query i later,
      paper_stack_after_loading words query i after]
    by_cases querying : n < N+N
    · have cmd := Option.some.inj (actual.symm.trans
        (paper_source_query_command T n words query inside after querying))
      have hereMin : min (n-N) N = n-N := Nat.min_eq_left (by omega)
      have stepMin : min (n+1-N) N = n+1-N := Nat.min_eq_left (by omega)
      have cut : n+1-N = (n-N)+1 := by omega
      have old : N+(n-N) = n := by omega
      rw [hereMin, stepMin, cut, logicalQueryStack, old, cmd]
      cases op : query n i <;> simp [queryStoreTuple, queryStoreOp, op, originalVirtualStoreStackNext]
    · have padding : N+N ≤ n := Nat.le_of_not_gt querying
      have cmd := Option.some.inj (actual.symm.trans
        (paper_source_padding_command T n words query inside after padding))
      have hereMin : min (n-N) N = N := Nat.min_eq_right (by omega)
      have stepMin : min (n+1-N) N = N := Nat.min_eq_right (by omega)
      simp only [hereMin, stepMin, cmd, originalVirtualStoreStackNext]

/-- No canonical command ever asks for a pop/test from an empty
store, through the last trailing test of the actual word. -/
theorem original_paper_canonical_word_actual_ready
    {κ half depth r N : Nat} (T n unit : Nat)
    (sample : LabelTreeSample half (Fin κ → Fin r) depth) (words : Fin κ → Fin N → Bool)
    (nPos : 0 < N) (leafPos : 0 < 4 * ((2 * half) * unit))
    (extent : (4 * ((2 * half) * unit)) * (2 * half) ^ depth = N)
    (swing : depth * r ≤ 2 * half)
    (commands : StoreTuple κ) (inside : n < T)
    (actual : paperBinaryStoreCommands N T words
      (sourceLeafCommand (samplePopTable unit sample) N (4 * ((2 * half) * unit))) n = some commands) :
    let query := sourceLeafCommand (samplePopTable unit sample) N (4 * ((2 * half) * unit))
    ∀ i, (commands i = .pop ∨ commands i = .test) →
      originalPaperWordStackAt words query i n ≠ [] := by
  intro query i reads
  by_cases loading : n < N
  · have cmd := Option.some.inj (actual.symm.trans
        (paper_source_push_command T n words query inside loading))
    have push : commands i = StoreOp.push (words i ⟨N-(n+1), by omega⟩) :=
      congrArg (fun f => f i) cmd
    rcases reads with wantsPop | wantsTest
    · cases (push.symm.trans wantsPop)
    · cases (push.symm.trans wantsTest)
  · have after : N ≤ n := Nat.le_of_not_gt loading
    rw [paper_stack_after_loading words query i after]
    exact original_paper_canonical_query_stack_nonempty N unit sample words i
      (min (n-N) N) (Nat.min_le_right _ _) nPos leafPos extent swing

end TwoTapes.StagedDecoder
