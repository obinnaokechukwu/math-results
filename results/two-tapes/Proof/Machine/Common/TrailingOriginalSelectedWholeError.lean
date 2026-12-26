module

public import TrailingOriginalWholeProbeReply

@[expose] public section

/-! Original paper source and same-run selected whole-tuple errors, without the unrelated decoder cone. -/

namespace TwoTapes.StagedDecoder

inductive QueryCommand where
  | pop
  | test
  deriving DecidableEq

abbrev QueryTuple (κ : Nat) := Fin κ → QueryCommand

def leafSlotTuple {κ : Nat} (slot : Nat) (r : Fin κ → Nat) : QueryTuple κ :=
  fun i => if slot < r i then .pop else .test

/-- The paper schedule on any query ordinal. This spec is used only at
and after queryBase, not at the initial loading commands. -/
def sourceLeafCommand {κ : Nat} (globalCounts : Nat → Fin κ → Nat)
    (queryBase leafLen ordinal : Nat) : QueryTuple κ :=
  let queryIndex := ordinal - queryBase
  leafSlotTuple (queryIndex % leafLen) (globalCounts (queryIndex / leafLen))

/-- With leaf length 4q, stage index of the k-th initial-quarter slot (zero-based). -/
def quarterStage (q k : Nat) : Nat := k / q * (4 * q) + k % q

def selectedStage (q ν : Nat) (k : Fin ν) : Nat := quarterStage q k.val

theorem selectedStage_in_window (q ν : Nat) (k : Fin ν) :
    selectedStage q ν k < 4 * ν := by
  have hd := Nat.div_add_mod' k.val q
  have hm : k.val / q * (4 * q) = 4 * (k.val / q * q) := by ac_rfl
  have hk := k.isLt
  unfold selectedStage quarterStage
  rw [hm]
  omega

inductive StoreOp where
  | push (bit : Bool)
  | pop
  | test
  deriving DecidableEq

abbrev StoreTuple (κ : Nat) := Fin κ → StoreOp

def queryStoreOp : QueryCommand → StoreOp
  | .pop => .pop
  | .test => .test

def queryStoreTuple {κ : Nat} (q : QueryTuple κ) : StoreTuple κ :=
  fun i => queryStoreOp (q i)

/-- The manuscript's exact command word: N reverse-order pushes of
all stores, N generated query tuples, then tests to stage T. The
scheduler consults no data-word bit during the query phase. -/
def paperBinaryStoreCommands {κ : Nat} (N T : Nat) (words : Fin κ → Fin N → Bool)
    (query : Nat → QueryTuple κ) : CommandSchedule (StoreTuple κ) :=
  fun o =>
    if o < T then
      if hLoad : o < N then
        some (fun i => .push (words i ⟨N - (o + 1), by omega⟩))
      else
        if o < N + N then some (queryStoreTuple (query o))
        else some (fun _ => .test)
    else none

/-- The source pushes the word in reverse order; the top of the stack
is the head of this list representation. -/
def reverseLoadedStack (word : List Bool) : List Bool :=
  word.reverse.foldl (fun stack bit => bit :: stack) []

def logicalQueryStack {κ : Nat} (source : Nat → QueryTuple κ) (i : Fin κ)
    (queryBase : Nat) (word : List Bool) : Nat → List Bool
  | 0 => reverseLoadedStack word
  | j + 1 =>
    if source (queryBase + j) i = .pop then (logicalQueryStack source i queryBase word j).tail
    else logicalQueryStack source i queryBase word j

/-- Only real pop bits are used by the decoder argument. Tests are not
used here to infer data, and an empty stack is not made to yield a bit. -/
def trueStagePopBit {κ : Nat} (source : Nat → QueryTuple κ) (i : Fin κ)
    (queryBase : Nat) (word : List Bool) (j : Nat) : Option Bool :=
  if source (queryBase + j) i = .pop then (logicalQueryStack source i queryBase word j).head?
  else none

noncomputable def tupleErrorCount {ν κ : Nat} (got wanted : Fin ν → Fin κ → Bool) : Nat := by
  classical
  exact (List.ofFn fun k => if got k = wanted k then 0 else 1).sum

def sourceTrueSelectedTuple {κ : Nat} (q ν : Nat)
    (source : Nat → QueryTuple κ) (queryBase first : Nat) (words : Fin κ → List Bool) :
    Fin ν → Fin κ → Bool :=
  fun k i =>
    (trueStagePopBit source i queryBase (words i) (first - queryBase + selectedStage q ν k)).getD false

end TwoTapes.StagedDecoder

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

/-- The first ν initial-quarter output positions at child start 'lo'.
This is not an offset into any logical store's data window. -/
def trailingSelectedAbsoluteOrdinal (lo q ν : Nat) (k : Fin ν) : Nat :=
  lo + selectedStage q ν k

/-- Read the actual selected old reply ordinals from the whole original
trace; the total default is never used on the authentic before-first
child proved below. -/
def beforeQueryActualWholeTuples {p κ : Nat} (lo q ν : Nat)
    (rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))) : Fin ν → Fin κ → Bool :=
  fun rank =>
    (trailingAbsoluteReplyAt rows (trailingSelectedAbsoluteOrdinal lo q ν rank)).getD (fun _ => false)

/-- On one genuine successful original whole run, every selected
designated probe at the same cap and same coins sees exactly the
whole trace's tuple. Thus the actual empirical accuracy count is
exactly a sum of real finite wrong-probe indicators, without any
independence among those probes and without resolving noncompletion. -/
theorem trailing_actual_selected_tuple_error_count_is_probe_sum
    {p κ N : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q ν lo : Nat) (span : lo + 4 * ν ≤ T)
    (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat)
    (initial : ReplayState p Q Sym) (startsAtZero : initial.header.ordinal = 0)
    {last : TrailingState p Q Sym (StoreTuple κ)}
    {rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (observed : runTrailingToReply M (paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q)))
      coins T K (trailingInitial initial) = some (last,rows)) :
    let query := sourceLeafCommand global N (4 * q)
    let source := paperBinaryStoreCommands N T words query
    let truth := sourceTrueSelectedTuple q ν query N lo (fun i => List.ofFn (words i))
    tupleErrorCount (beforeQueryActualWholeTuples lo q ν rows) truth =
      (List.ofFn (fun k : Fin ν => @ite Nat
        (trailingDesignatedProbeWrong M source coins (trailingSelectedAbsoluteOrdinal lo q ν k) K
          (trailingInitial initial) (truth k))
        (Classical.propDecidable _) 1 0)).sum := by
  intro query source truth
  classical
  unfold tupleErrorCount
  apply congrArg List.sum
  apply congrArg (fun f : Fin ν → Nat => List.ofFn f)
  funext k
  let ordinal := trailingSelectedAbsoluteOrdinal lo q ν k
  have stays : ordinal < T :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (selectedStage_in_window q ν k) lo) span
  have began : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.ordinal ≤ ordinal := by
    change initial.header.ordinal ≤ ordinal
    rw [startsAtZero]
    exact Nat.zero_le _
  obtain ⟨reply,probe,whole⟩ := trailing_original_whole_probe_same_designated_reply M source coins ordinal T K
    ⟨began,stays⟩ observed
  have got : beforeQueryActualWholeTuples lo q ν rows k = reply := by
    change (trailingAbsoluteReplyAt rows ordinal).getD (fun _ => false) = reply
    rw [whole] <;> rfl
  have wrong : trailingDesignatedProbeWrong M source coins ordinal K (trailingInitial initial) (truth k) ↔
      reply ≠ truth k := by
    constructor
    · rintro ⟨other,seen,different⟩
      have same : reply = other := Option.some.inj (probe.symm.trans seen)
      exact fun equal => different (same.symm.trans equal)
    · intro different
      exact ⟨reply,probe,different⟩
  rw [got]
  change (if reply = truth k then 0 else 1) = (if
    trailingDesignatedProbeWrong M source coins ordinal K (trailingInitial initial) (truth k)
    then 1 else 0)
  by_cases okay : reply = truth k
  · have noWrong : ¬ trailingDesignatedProbeWrong M source coins ordinal K (trailingInitial initial) (truth k) :=
      fun bad => (wrong.mp bad) okay
    simp only [ite_eq_left okay,ite_eq_right noWrong]
  · have yesWrong : trailingDesignatedProbeWrong M source coins ordinal K (trailingInitial initial) (truth k) :=
      wrong.mpr okay
    simp only [ite_eq_right okay,ite_eq_left yesWrong]

end TwoTapes.TrailingInput
