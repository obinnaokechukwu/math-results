module

public import TrailingOriginalPaperCanonicalWordStackSchedule

@[expose] public section

/-! Original canonical virtual steps from the actual blank start. The
reported tuple is scanned once, at the genuine successor, not obtained
from a new tape or a default failed result. -/

namespace TwoTapes.StagedDecoder

open TwoTapes.BalancedRateWindows

private theorem paper_virtual_decode_one_extension {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (n : Nat) {start finish next : ReplayState p Q Sym} {rs : List (Option Reply)}
    {reply : Option Reply}
    (before : decode M source coins n start = some (finish,rs))
    (step : decodeStep M source coins finish = some (next,reply)) :
    decode M source coins (n+1) start = some (next,rs ++ [reply]) := by
  induction n generalizing start finish rs with
  | zero =>
    have same : (start, ([] : List (Option Reply))) = (finish,rs) := Option.some.inj before
    have stateEq : start = finish := congrArg Prod.fst same
    have rowsEq : ([] : List (Option Reply)) = rs := congrArg Prod.snd same
    subst finish
    subst rs
    have single := congrArg
      (fun out : Option (ReplayState p Q Sym × Option Reply) =>
        out.bind (fun (s,a) => some (s,[a]))) step
    exact single
  | succ n ih =>
    cases first : decodeStep M source coins start with
    | none =>
        have stopped : decode M source coins (n+1) start = none :=
          congrArg
            (fun out : Option (ReplayState p Q Sym × Option Reply) =>
              out.bind (fun (s,a) =>
                (decode M source coins n s).bind (fun (u, rows) => some (u,a :: rows)))) first
        have impossible : (none : Option (ReplayState p Q Sym × List (Option Reply))) =
            some (finish,rs) := stopped.symm.trans before
        cases impossible
    | some took =>
        obtain ⟨mid, firstReply⟩ := took
        let prepend : Option (ReplayState p Q Sym × List (Option Reply)) →
            Option (ReplayState p Q Sym × List (Option Reply)) :=
          fun out => out.bind (fun (s,rows) => some (s,firstReply :: rows))
        have splitAt (j : Nat) :
            decode M source coins (j+1) start = prepend (decode M source coins j mid) :=
          congrArg
            (fun out : Option (ReplayState p Q Sym × Option Reply) =>
              out.bind (fun (s,a) =>
                (decode M source coins j s).bind (fun (u,rows) => some (u,a :: rows)))) first
        cases tail : decode M source coins n mid with
        | none =>
            have stopped : decode M source coins (n+1) start = none :=
              (splitAt n).trans (congrArg prepend tail)
            have impossible : (none : Option (ReplayState p Q Sym × List (Option Reply))) =
                some (finish,rs) := stopped.symm.trans before
            cases impossible
        | some tailResult =>
            obtain ⟨u, tailRows⟩ := tailResult
            have observed : decode M source coins (n+1) start = some (u,firstReply :: tailRows) :=
              (splitAt n).trans (congrArg prepend tail)
            have out : (u,firstReply :: tailRows) = (finish,rs) := Option.some.inj (observed.symm.trans before)
            have stateEq : u = finish := congrArg Prod.fst out
            have rowsEq : firstReply :: tailRows = rs := congrArg Prod.snd out
            subst finish
            subst rs
            have extended := ih (start := mid) (finish := u) (rs := tailRows) tail step
            exact (splitAt (n+1)).trans (congrArg prepend extended)

private theorem paper_original_store_command_exists {κ N : Nat}
    (T n : Nat) (words : Fin κ → Fin N → Bool) (query : Nat → QueryTuple κ)
    (inside : n < T) :
    ∃ command, paperBinaryStoreCommands N T words query n = some command := by
  unfold paperBinaryStoreCommands
  rw [ite_eq_left inside]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

/-- Every actual prefix of the original canonical finite command
word is reached from its original blank virtual tapes, with its exact
logical stacks under the genuine physical heads. -/
theorem original_paper_virtual_canonical_prefix
    {κ half depth r N : Nat} {Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (dummy blank : Γ)
    (T unit : Nat) (sample : LabelTreeSample half (Fin κ → Fin r) depth)
    (words : Fin κ → Fin N → Bool) (coins : CoinTable)
    (positive : 0 < N) (leafPos : 0 < 4 * ((2 * half) * unit))
    (extent : (4 * ((2 * half) * unit)) * (2 * half) ^ depth = N)
    (swing : depth * r ≤ 2 * half) (n : Nat) (inside : n ≤ T) :
    let query := sourceLeafCommand (samplePopTable unit sample) N (4 * ((2 * half) * unit))
    let source := paperBinaryStoreCommands N T words query
    ∃ state, ∃ rows : List (Option Unit),
      decode (originalVirtualStoreMachine encode dummy) source coins n
        (originalVirtualStoreBlank (κ := κ) blank) = some (state,rows) ∧
      state.header.ordinal = n ∧ (∀ c, (state.tape c).isSome) ∧
      OriginalVirtualStoreTapeFrame encode state (fun i => originalPaperWordStackAt words query i n) := by
  intro query source
  induction n with
  | zero =>
      refine ⟨originalVirtualStoreBlank (κ := κ) blank, [], rfl, rfl, ?_, ?_⟩
      · intro c
        rfl
      · have empty : (fun i => originalPaperWordStackAt words query i 0) =
            (fun _ : Fin κ => []) :=
          funext (original_paper_word_stack_starts_empty words query)
        rw [empty]
        exact original_virtual_store_blank_frame encode blank
  | succ n ih =>
      have earlier : n < T := Nat.lt_of_succ_le inside
      obtain ⟨old, rows, observedPrefix, ord, total, frame⟩ := ih (Nat.le_of_lt earlier)
      obtain ⟨cmd, sourceAt⟩ := paper_original_store_command_exists T n words query earlier
      have atOld : source old.header.ordinal = some cmd := by
        rw [ord]
        exact sourceAt
      have ready := original_paper_canonical_word_actual_ready T n unit sample words
        positive leafPos extent swing cmd earlier sourceAt
      obtain ⟨state, report, actual, advance, totalNext, nextFrame, scan, converts⟩ :=
        original_paper_virtual_store_one_post_move_report encode distinct dummy T words query coins
          old (fun i => originalPaperWordStackAt words query i n) cmd atOld total frame ready
      have ordNext : state.header.ordinal = n+1 := advance.trans (congrArg (fun a : Nat => a+1) ord)
      have stacks : (fun i => originalPaperWordStackAt words query i (n+1)) =
          (fun i => originalVirtualStoreStackNext (cmd i) (originalPaperWordStackAt words query i n)) :=
        funext (original_paper_word_stack_actual_update T n words query cmd earlier sourceAt)
      refine ⟨state, rows ++ [some ()], ?_, ordNext, totalNext, ?_⟩
      · exact paper_virtual_decode_one_extension _ source coins n observedPrefix actual
      · rw [stacks]
        exact nextFrame

/-- At each original canonical stage the actual prefix and the
actual successor contain the one true complete virtual scan. Its
whole-word converter agrees with the logical store reply of the same
actual command and canonical prefix stack. -/
theorem original_paper_virtual_canonical_single_report
    {κ half depth r N : Nat} {Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (dummy blank : Γ)
    (T unit : Nat) (sample : LabelTreeSample half (Fin κ → Fin r) depth)
    (words : Fin κ → Fin N → Bool) (coins : CoinTable)
    (positive : 0 < N) (leafPos : 0 < 4 * ((2 * half) * unit))
    (extent : (4 * ((2 * half) * unit)) * (2 * half) ^ depth = N)
    (swing : depth * r ≤ 2 * half) (n : Nat) (inside : n < T) :
    let query := sourceLeafCommand (samplePopTable unit sample) N (4 * ((2 * half) * unit))
    let source := paperBinaryStoreCommands N T words query
    ∃ old next command report, ∃ rows : List (Option Unit),
      decode (originalVirtualStoreMachine encode dummy) source coins n
        (originalVirtualStoreBlank (κ := κ) blank) = some (old,rows) ∧
      source n = some command ∧
      decodeStep (originalVirtualStoreMachine encode dummy) source coins old = some (next, some ()) ∧
      decode (originalVirtualStoreMachine encode dummy) source coins (n+1)
        (originalVirtualStoreBlank (κ := κ) blank) = some (next,rows ++ [some ()]) ∧
      scannedSymbols next = some report ∧
      originalVirtualStoreReportReply encode command report =
        (fun i => originalVirtualStoreLogicalReply (command i) (originalPaperWordStackAt words query i n)) := by
  intro query source
  obtain ⟨old, rows, observedPrefix, ordinal, total, frame⟩ :=
    original_paper_virtual_canonical_prefix encode distinct dummy blank T unit sample words coins
      positive leafPos extent swing n (Nat.le_of_lt inside)
  obtain ⟨cmd, atN⟩ := paper_original_store_command_exists T n words query inside
  have scheduled : source old.header.ordinal = some cmd := by
    rw [ordinal]
    exact atN
  have ready := original_paper_canonical_word_actual_ready T n unit sample words
    positive leafPos extent swing cmd inside atN
  obtain ⟨next, report, actual, nextOrdinal, nextTotal, nextFrame, scan, value⟩ :=
    original_paper_virtual_store_one_post_move_report encode distinct dummy T words query coins
      old (fun i => originalPaperWordStackAt words query i n) cmd scheduled total frame ready
  have reachedNext := paper_virtual_decode_one_extension
    (originalVirtualStoreMachine encode dummy) source coins n observedPrefix actual
  exact ⟨old, next, cmd, report, rows, observedPrefix, atN, actual, reachedNext, scan, value⟩

end TwoTapes.StagedDecoder
