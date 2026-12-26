module

public import StagedDecoderReplay

@[expose] public section

/-! Appendix B's read-only input cursor, separated from the reply ordinal. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

structure LatchedInput (Cmd : Type) where
  position : Nat
  symbol : Cmd

structure TrailingState (p : Nat) (Q Sym Cmd : Type) where
  work : ReplayState p Q Sym
  cursor : Nat
  latch : Option (LatchedInput Cmd)

/-- A real start needs no previously consulted input symbol. The work
state, including its coin-row and reply counters, is kept verbatim. -/
def trailingInitial {p : Nat} {Q Sym Cmd : Type} (work : ReplayState p Q Sym) :
    TrailingState p Q Sym Cmd :=
  ⟨work, 0, none⟩

inductive FirstRequest where
  | neither
  | consult
  | coin

structure TrailingAction (p : Nat) (Q Sym Reply : Type) where
  work : Action p Q Sym Reply
  moveInputRight : Bool

/-- The controller sees a finite old symbol latch, not the numeric
cursor or an unconsulted input symbol. Its first request uses only that
latch, control and the currently scanned work symbols. The second
request may use a newly consulted symbol or a newly consumed coin.
The final action receives the old latch and optional fresh symbol
separately. -/
structure TrailingMachine (p : Nat) (Q Cmd Sym Reply : Type) where
  firstRequest : Q → Option Cmd → (Fin p → Sym) → FirstRequest
  coinAfterConsult : Q → Option Cmd → Cmd → (Fin p → Sym) → Bool
  consultAfterCoin : Q → Option Cmd → (Fin p → Sym) → Bool → Bool
  transition : Q → Option Cmd → Option Cmd → (Fin p → Sym) → Option Bool → TrailingAction p Q Sym Reply

structure TrailingSample (Cmd : Type) where
  fresh : Option (LatchedInput Cmd)
  coin : Option Bool

structure TrailingReport (p : Nat) (Cmd Reply : Type) where
  cursorBefore : Nat
  workHeadsBefore : Fin p → Int
  ordinalBefore : Nat
  coinAddress : Option (Nat × Nat)
  consulted : Option (LatchedInput Cmd)
  reply : Option Reply

/-- Indexing starts at zero. At ordinal r exactly r replies have
already been printed; only positions at most r can be consulted. A
reply printed later in this tick cannot authorize the current read. -/
def checkedConsult {Cmd : Type} (source : CommandSchedule Cmd)
    (cursor ordinal : Nat) : Option (LatchedInput Cmd) :=
  if cursor ≤ ordinal then (source cursor).map (fun symbol => ⟨cursor, symbol⟩)
  else none

/-- Either order of one actual consultation and one actual coin read
is allowed. No branch that omits consultation calls the source. -/
def collectTrailingSample {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (s : TrailingState p Q Sym Cmd) (xs : Fin p → Sym) : Option (TrailingSample Cmd) :=
  let h := s.work.header
  let old := s.latch.map (fun x => x.symbol)
  match M.firstRequest h.control old xs with
  | .neither => some ⟨none, none⟩
  | .consult => do
      let seen ← checkedConsult source s.cursor h.ordinal
      let used := if M.coinAfterConsult h.control old seen.symbol xs then
        some (coins h.ordinal h.nextCoin)
        else none
      return ⟨some seen, used⟩
  | .coin =>
      let bit := coins h.ordinal h.nextCoin
      if M.consultAfterCoin h.control old xs bit then do
        let seen ← checkedConsult source s.cursor h.ordinal
        return ⟨some seen, some bit⟩
      else some ⟨none, some bit⟩

/-- A work transition uses the existing pre-move scan/write primitive.
The primitive is replayed on the already selected action and cached
bit, rather than making a second consultation of the original table.
The input head can stay or move one step right and cannot write.
When no input is consulted the actual prior latch is preserved. -/
def trailingStep {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (s : TrailingState p Q Sym Cmd) :
    Option (TrailingState p Q Sym Cmd × TrailingReport p Cmd Reply) := do
  let xs ← scannedSymbols s.work
  let sample ← collectTrailingSample M source coins s xs
  let h := s.work.header
  let old := s.latch.map (fun x => x.symbol)
  let fresh := sample.fresh.map (fun x => x.symbol)
  let a := M.transition h.control old fresh xs sample.coin
  let fixed : Machine p Q Unit Sym Reply :=
    { requestsCoin := fun _ _ _ => sample.coin.isSome
      transition := fun _ _ _ _ => a.work }
  let next := advance fixed (fun _ _ => sample.coin.getD false) s.work () xs
  let cursor := if a.moveInputRight then s.cursor + 1 else s.cursor
  let latch := match sample.fresh with
    | none => s.latch
    | some seen => some seen
  let coinAddress := if sample.coin.isSome then some (h.ordinal, h.nextCoin) else none
  return (⟨next.1, cursor, latch⟩, ⟨s.cursor, h.heads, h.ordinal, coinAddress, sample.fresh, next.2⟩)

/-- Return at the first requested output boundary, not after extra
ticks that might consult the next input. A missing work read, an invalid
consultation, or insufficient fuel returns none. -/
def runTrailingToReply {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (cut : Nat) :
    Nat → TrailingState p Q Sym Cmd →
      Option (TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply))
  | 0, s => if s.work.header.ordinal = cut then some (s, []) else none
  | fuel + 1, s =>
      if s.work.header.ordinal = cut then some (s, [])
      else if s.work.header.ordinal < cut then do
        let (next, report) ← trailingStep M source coins s
        let (finish, reports) ← runTrailingToReply M source coins cut fuel next
        return (finish, report :: reports)
      else none

/-- Up to and including the first arrival at reply cut, only source
positions strictly below cut can be consulted. Hence a common original
input prefix and one shared incoming state and coin table determine the
same actual cut observation, including cursor, latch, work state,
consultations, coin addresses and replies. -/
theorem trailing_first_reply_cut_input_noninterference
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply)
    (left right : CommandSchedule Cmd) (coins : CoinTable) (cut fuel : Nat)
    (initial : TrailingState p Q Sym Cmd)
    (samePrefix : ∀ j : Nat, j < cut → left j = right j) :
    runTrailingToReply M left coins cut fuel initial =
      runTrailingToReply M right coins cut fuel initial := by
  have oneStep (current : TrailingState p Q Sym Cmd) (beforeCut : current.work.header.ordinal < cut) :
      trailingStep M left coins current = trailingStep M right coins current := by
    have consultEq :
        checkedConsult left current.cursor current.work.header.ordinal =
          checkedConsult right current.cursor current.work.header.ordinal := by
      by_cases legal : current.cursor ≤ current.work.header.ordinal
      · have inside : current.cursor < cut := Nat.lt_of_le_of_lt legal beforeCut
        simp only [checkedConsult, ite_eq_left legal, samePrefix current.cursor inside]
      · simp only [checkedConsult, ite_eq_right legal]
    have sampleEq (xs : Fin p → Sym) :
        collectTrailingSample M left coins current xs =
          collectTrailingSample M right coins current xs := by
      simp [collectTrailingSample, consultEq]
    cases workRead : scannedSymbols current.work with
    | none => simp [trailingStep, workRead]
    | some xs => simp [trailingStep, workRead, sampleEq xs]
  induction fuel generalizing initial with
  | zero => rfl
  | succ fuel ih =>
    by_cases atCut : initial.work.header.ordinal = cut
    · simp [runTrailingToReply, atCut]
    · by_cases beforeCut : initial.work.header.ordinal < cut
      · have hStep := oneStep initial beforeCut
        cases rightStep : trailingStep M right coins initial with
        | none =>
          have leftStep : trailingStep M left coins initial = none := hStep.trans rightStep
          simp [runTrailingToReply, atCut, beforeCut, leftStep, rightStep]
        | some observed =>
          obtain ⟨next, report⟩ := observed
          have leftStep : trailingStep M left coins initial = some (next, report) :=
            hStep.trans rightStep
          simp [runTrailingToReply, atCut, beforeCut, leftStep, rightStep, ih next]
      · simp [runTrailingToReply, atCut, beforeCut]

end TwoTapes.TrailingInput
