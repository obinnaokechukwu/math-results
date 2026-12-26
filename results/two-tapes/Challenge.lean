module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! The standalone statement uses only actual finite-control transition tables,
unit moves, before-move reports and a literal chronological coin stream.
Every selected definition is copied from its corresponding mathematical model,
not from a simulation proof or an allocator. -/

namespace TwoTapes.StagedDecoder


/-- A work tape number and an integer cell address. -/
abbrev Cell (p : Nat) := Fin p × Int

/-- The current physical contents, with optional missing reads in the replay semantics. -/
abbrev TapeView (p : Nat) (Sym : Type) := Cell p → Option Sym

/-- An external, possibly finite input schedule indexed by its command ordinal. -/
abbrev CommandSchedule (Cmd : Type) := Nat → Option Cmd

/-- The original addressed coin table; the deterministic upper bound is independent of it. -/
abbrev CoinTable := Nat → Nat → Bool

/-- One primitive head move, left, stationary, or right. -/
inductive Motion where
  | left | stay | right

/-- The signed integer displacement of a unit move. -/
def Motion.offset : Motion → Int
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Current finite control, physical head positions, emitted-report ordinal, and local coin counter. -/
structure Header (p : Nat) (Q : Type) where
  control : Q
  heads : Fin p → Int
  ordinal : Nat
  nextCoin : Nat

/-- Complete physical work-tape contents and the current finite-machine header. -/
structure ReplayState (p : Nat) (Q Sym : Type) where
  header : Header p Q
  tape : TapeView p Sym

/-- One row of a finite multitape transition table: write, move, and optional reply. -/
structure Action (p : Nat) (Q Sym Reply : Type) where
  control : Q
  write : Fin p → Sym
  move : Fin p → Motion
  reply : Option Reply

/-- A finite-control transition function seeing only the held command and scanned symbols, with optional coin request. -/
structure Machine (p : Nat) (Q Cmd Sym Reply : Type) where
  requestsCoin : Q → Cmd → (Fin p → Sym) → Bool
  transition : Q → Cmd → (Fin p → Sym) → Option Bool → Action p Q Sym Reply

/-- Read exactly one current symbol per head, failing on absent reads. -/
def scannedSymbols {p : Nat} {Q Sym : Type} (s : ReplayState p Q Sym) :
    Option (Fin p → Sym) :=
  if h : ∀ i, (s.tape (i, s.header.heads i)).isSome then
    some (fun i => (s.tape (i, s.header.heads i)).get (h i))
  else none

/-- Apply one actual transition, replacing only the scanned cells and moving their heads by unit displacements. -/
def advance {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (coins : CoinTable)
    (s : ReplayState p Q Sym) (cmd : Cmd) (xs : Fin p → Sym) :
    ReplayState p Q Sym × Option Reply :=
  let h := s.header
  let req := M.requestsCoin h.control cmd xs
  let use := if req then some (coins h.ordinal h.nextCoin) else none
  let a := M.transition h.control cmd xs use
  (⟨{ control := a.control
      heads := fun i => h.heads i + (a.move i).offset
      ordinal := if a.reply.isSome then h.ordinal + 1 else h.ordinal
      nextCoin := if a.reply.isSome then 0 else if req then h.nextCoin + 1 else h.nextCoin },
    fun c => if c.2 = h.heads c.1 then some (a.write c.1) else s.tape c⟩, a.reply)

/-- Consume the next source command and perform one actual virtual or staged transition. -/
def decodeStep {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (cmds : CommandSchedule Cmd)
    (coins : CoinTable) (s : ReplayState p Q Sym) :
    Option (ReplayState p Q Sym × Option Reply) := do
  let cmd ← cmds s.header.ordinal
  let xs ← scannedSymbols s
  return advance M coins s cmd xs

/-- Chronological replay for a specified number of transitions. -/
def decode {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (cmds : CommandSchedule Cmd) (coins : CoinTable) :
    Nat → ReplayState p Q Sym → Option (ReplayState p Q Sym × List (Option Reply))
  | 0, s => some (s, [])
  | n + 1, s => do
    let (s', out) ← decodeStep M cmds coins s
    let (sf, later) ← decode M cmds coins n s'
    return (sf, out :: later)

/-- All virtual tape positions initially hold the given blank. -/
def originalVirtualStoreBlank {κ : Nat} {Sym : Type} (blank : Sym) :
    ReplayState κ Unit Sym :=
  ⟨⟨(), fun _ => 0, 0, 0⟩, fun _ => some blank⟩

/-- A binary stack push, pop, or nonconsuming test. -/
inductive StoreOp where
  | push (bit : Bool)
  | pop
  | test
  deriving DecidableEq

/-- One store command for each independently operated binary stack. -/
abbrev StoreTuple (κ : Nat) := Fin κ → StoreOp

/-- The next logical binary stack after its command. -/
def originalVirtualStoreStackNext : StoreOp → List Bool → List Bool
  | .push b, stack => b :: stack
  | .pop, stack => stack.tail
  | .test, stack => stack

/-- The correct logical Boolean reply for a store command and prior stack. -/
def originalVirtualStoreLogicalReply : StoreOp → List Bool → Bool
  | .push b, _ => b
  | .pop, stack => stack.head?.getD false
  | .test, stack => !stack.isEmpty

end TwoTapes.StagedDecoder

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder MeasureTheory
open scoped ENNReal

/-- A consulted command and its position; the machine never sees an unconsulted symbol. -/
structure LatchedInput (Cmd : Type) where
  position : Nat
  symbol : Cmd

/-- Work configuration plus a one-way input cursor and one finite symbol latch. -/
structure TrailingState (p : Nat) (Q Sym Cmd : Type) where
  work : ReplayState p Q Sym
  cursor : Nat
  latch : Option (LatchedInput Cmd)

/-- Input cursor zero and empty latch at the start. -/
def trailingInitial {p : Nat} {Q Sym Cmd : Type} (work : ReplayState p Q Sym) :
    TrailingState p Q Sym Cmd :=
  ⟨work, 0, none⟩

/-- The first optional external operation of a tick. -/
inductive FirstRequest where
  | neither
  | consult
  | coin

/-- Work transition and whether the external input cursor advances. -/
structure TrailingAction (p : Nat) (Q Sym Reply : Type) where
  work : Action p Q Sym Reply
  moveInputRight : Bool

/-- Ordinary trailing-input finite machine: its row sees the finite old latch, optional fresh command and scanned symbols. -/
structure TrailingMachine (p : Nat) (Q Cmd Sym Reply : Type) where
  firstRequest : Q → Option Cmd → (Fin p → Sym) → FirstRequest
  coinAfterConsult : Q → Option Cmd → Cmd → (Fin p → Sym) → Bool
  consultAfterCoin : Q → Option Cmd → (Fin p → Sym) → Bool → Bool
  transition : Q → Option Cmd → Option Cmd → (Fin p → Sym) → Option Bool → TrailingAction p Q Sym Reply

/-- The optional fresh input symbol and optional coin requested at a tick. -/
structure TrailingSample (Cmd : Type) where
  fresh : Option (LatchedInput Cmd)
  coin : Option Bool

/-- Literal recorded transition event, including observed work heads, consulted position and emitted reply. -/
structure TrailingReport (p : Nat) (Cmd Reply : Type) where
  cursorBefore : Nat
  workHeadsBefore : Fin p → Int
  ordinalBefore : Nat
  coinAddress : Option (Nat × Nat)
  consulted : Option (LatchedInput Cmd)
  reply : Option Reply

/-- Consult only a position already authorized by the reply ordinal. -/
def checkedConsult {Cmd : Type} (source : CommandSchedule Cmd)
    (cursor ordinal : Nat) : Option (LatchedInput Cmd) :=
  if cursor ≤ ordinal then (source cursor).map (fun symbol => ⟨cursor, symbol⟩)
  else none

/-- Collect at most one actual consultation and one actual coin in the row-specified order. -/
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

/-- One actual work transition plus legal cursor/latch update and observed event. -/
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

/-- Replay to the first named reply boundary within the given fuel. -/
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

/-- Whether the next actual tick attempts a coin before its value is seen. -/
def trailingAttemptsCoin {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (s : TrailingState p Q Sym Cmd) : Bool :=
  match scannedSymbols s.work with
  | none => false
  | some xs =>
      let h := s.work.header
      let old := s.latch.map (fun x => x.symbol)
      match M.firstRequest h.control old xs with
      | .neither => false
      | .consult =>
          match checkedConsult source s.cursor h.ordinal with
          | none => false
          | some seen => M.coinAfterConsult h.control old seen.symbol xs
      | .coin => true

/-- A successful reached state and its literal events, or failed replay. -/
abbrev AttemptOutcome (p : Nat) (Q Cmd Sym Reply : Type) :=
  Option (TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply))

/-- Replay with an infinite private coin stream consumed sequentially only on actual requests. -/
def runTrailingSerialToReply {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (stream : Nat → Bool) (cut : Nat) :
    Nat → Nat → TrailingState p Q Sym Cmd → AttemptOutcome p Q Cmd Sym Reply
  | 0, _, s => if s.work.header.ordinal = cut then some (s, []) else none
  | k+1, i, s =>
      if s.work.header.ordinal = cut then some (s, [])
      else if s.work.header.ordinal < cut then
        let ask := trailingAttemptsCoin M source s
        let b := if ask then stream i else false
        match trailingStep M source (fun _ _ => b) s with
        | none => none
        | some (u, report) =>
            (runTrailingSerialToReply M source stream cut k
              (if ask then i+1 else i) u).map (fun (finish, rs) => (finish, report :: rs))
      else none

/-- Look up the emitted reply by its old reply ordinal, ignoring silent ticks. -/
def trailingAbsoluteReplyAt {p : Nat} {Cmd Reply : Type}
    (rows : List (TrailingReport p Cmd Reply)) (ordinal : Nat) : Option Reply :=
  rows.findSome? (fun report => if report.ordinalBefore = ordinal then report.reply else none)

/-- The designated real whole reply at the actual first boundary with bounded fuel. -/
def trailingSerialLiteralAbsoluteReplyAtCap
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (stream : Nat → Bool) (d K : Nat) (start : TrailingState p Q Sym Cmd) : Option Reply :=
  (runTrailingSerialToReply M source stream (d+1) K 0 start).bind
    (fun out => trailingAbsoluteReplyAt out.2 d)

/-- One replacement and signed unit move for each independently headed source tape. -/
abbrev OriginalPaperParallelAction (κ : Nat) (Γ : Type) := Fin κ → Γ × Motion

/-- Finite online pre-report controller with work transitions and finite-control command acceptance. -/
structure OriginalPaperPreWorkProgram (p κ : Nat) (Q Sym Γ : Type) where
  asks : Q → (Fin p → Sym) → Bool
  workTick : Q → (Fin p → Sym) → Option Bool → Action p Q Sym (Fin κ → Γ)
  accept : Q → OriginalPaperParallelAction κ Γ → Q

/-- The controller works or accepts input after having emitted a pre-move reply. -/
inductive OriginalPaperPreDriverPhase (Q : Type) where
  | working (q : Q)
  | inputReady (q : Q)

/-- Change only the current finite control, leaving the actual work configuration untouched. -/
def originalPaperPhysicalLift {p : Nat} {Q R Sym : Type}
    (control : Q → R) (s : ReplayState p Q Sym) : ReplayState p R Sym :=
  ⟨⟨control s.header.control, s.header.heads, s.header.ordinal, s.header.nextCoin⟩, s.tape⟩

/-- Translate a Boolean coin-request flag to an external request. -/
def originalPaperPortCoinRequest (ask : Bool) : FirstRequest :=
  if ask then .coin else .neither

/-- Lift one actual work instruction to the report/input-phase protocol. -/
def originalPaperPreWorkLift {p κ : Nat} {Q Sym Γ : Type}
    (raw : Action p Q Sym (Fin κ → Γ)) :
    TrailingAction p (OriginalPaperPreDriverPhase Q) Sym (Fin κ → Γ) :=
  let q := match raw.reply with
    | none => OriginalPaperPreDriverPhase.working raw.control
    | some _ => OriginalPaperPreDriverPhase.inputReady raw.control
  ⟨⟨q, raw.write, raw.move, raw.reply⟩, false⟩

/-- Literal pre-report protocol with a stationary command intake only after a reply. -/
def originalPaperPreDriver {p κ : Nat} {Q Sym Γ : Type}
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) :
    TrailingMachine p (OriginalPaperPreDriverPhase Q)
      (OriginalPaperParallelAction κ Γ) Sym (Fin κ → Γ) where
  firstRequest := fun state _ xs => match state with
    | .working q => originalPaperPortCoinRequest (program.asks q xs)
    | .inputReady _ => .consult
  coinAfterConsult := fun _ _ _ _ => false
  consultAfterCoin := fun _ _ _ _ => false
  transition := fun state _ fresh xs bit => match state with
    | .working q => originalPaperPreWorkLift (program.workTick q xs bit)
    | .inputReady q => match fresh with
      | none => ⟨⟨.inputReady q, xs, fun _ => .stay, none⟩, false⟩
      | some action => ⟨⟨.working (program.accept q action), xs, fun _ => .stay, none⟩, true⟩

/-- State of the original pre-report finite driver. -/
abbrev OriginalPaperPhysicalRawState (p κ : Nat) (Q Sym Γ : Type) :=
  TrailingState p (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction κ Γ)

/-- Ordinary staged work machine on the specified number of physical tapes. -/
abbrev OriginalPaperOrdinaryPreMachine (p κ : Nat) (Q Sym Γ : Type) :=
  Machine p Q (Option (OriginalPaperParallelAction κ Γ)) Sym (Fin κ → Γ)

/-- Finite original control and at most one held parallel command. -/
abbrev OriginalPaperOrdinaryHeldControl (κ : Nat) (Q Γ : Type) :=
  Q × Option (OriginalPaperParallelAction κ Γ)

/-- All physical tapes are initially blank, all heads at zero. -/
def originalPaperOrdinaryBlank {p : Nat} {Q Sym : Type} (q : Q) (blank : Sym) :
    ReplayState p Q Sym :=
  ⟨⟨q, fun _ => 0, 0, 0⟩, fun _ => some blank⟩

/-- Run the actual ordinary transition table with the finite pre-report protocol. -/
def originalPaperOrdinaryLiteralPreDriver
    {p κ : Nat} {Q Sym Γ : Type} (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) :
    TrailingMachine p (OriginalPaperPreDriverPhase (OriginalPaperOrdinaryHeldControl κ Q Γ))
      (OriginalPaperParallelAction κ Γ) Sym (Fin κ → Γ) where
  firstRequest := fun tag _ xs => match tag with
    | .working state => if M.requestsCoin state.1 state.2 xs then .coin else .neither
    | .inputReady _ => .consult
  coinAfterConsult := fun _ _ _ _ => false
  consultAfterCoin := fun _ _ _ _ => false
  transition := fun tag _ fresh xs bit => match tag with
    | .working state =>
        let actual := M.transition state.1 state.2 xs bit
        let next := match actual.reply with
          | none => OriginalPaperPreDriverPhase.working (actual.control,state.2)
          | some _ => OriginalPaperPreDriverPhase.inputReady (actual.control,state.2)
        ⟨⟨next,actual.write,actual.move,actual.reply⟩,false⟩
    | .inputReady state => match fresh with
        | none => ⟨⟨.inputReady state,xs,fun _ => .stay,none⟩,false⟩
        | some act => ⟨⟨.working (state.1,some act),xs,fun _ => .stay,none⟩,true⟩

/-- Start the ordinary driver with no held source command. -/
def originalPaperOrdinaryLiteralStart {p κ : Nat} {Q Sym Γ : Type}
    (initial : ReplayState p Q Sym) :
    OriginalPaperPhysicalRawState p κ (OriginalPaperOrdinaryHeldControl κ Q Γ) Sym Γ :=
  trailingInitial (originalPaperPhysicalLift (fun q => .working (q,none)) initial)

/-- The virtual machine carrying out exactly the supplied parallel writes and moves. -/
def originalPaperLiteralParallelVirtualMachine (κ : Nat) (Γ : Type) :
    Machine κ Unit (OriginalPaperParallelAction κ Γ) Γ Unit where
  requestsCoin := fun _ _ _ => false
  transition := fun _ actions _ _ =>
    ⟨(), fun i => (actions i).1, fun i => (actions i).2, some ()⟩

/-- The actual designated physical reply equals the correct whole virtual pre-report. -/
def OriginalPaperOrdinaryPreReportEvent
    {p κ : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (virtualBlank : Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction κ Γ)) (initial : ReplayState p Q Sym)
    (r L : Nat) (stream : Nat → Bool) : Prop :=
  ∃ expected : Fin κ → Γ,
    (decode (originalPaperLiteralParallelVirtualMachine κ Γ) actions
      (fun _ _ => false) r (originalVirtualStoreBlank (κ := κ) virtualBlank)).bind
        (fun out => scannedSymbols out.1) = some expected ∧
    trailingSerialLiteralAbsoluteReplyAtCap (originalPaperOrdinaryLiteralPreDriver M)
      actions stream r L (originalPaperOrdinaryLiteralStart initial) = some expected

/-- Count actual charged work rows, excluding only stationary command-intake rows. -/
def originalPaperPhysicalWorkClock {p : Nat} {Cmd Reply : Type} :
    List (TrailingReport p Cmd Reply) → Nat
  | [] => 0
  | r :: rest => (if r.consulted.isSome then 0 else 1) + originalPaperPhysicalWorkClock rest

/-- Give exactly the finite command word, returning no later commands. -/
def originalPaperScheduleOfFiniteActionWord {κ U : Nat} {Γ : Type}
    (word : Fin U → OriginalPaperParallelAction κ Γ) :
    CommandSchedule (OriginalPaperParallelAction κ Γ) :=
  fun i => if h : i < U then some (word ⟨i,h⟩) else none

/-- The actual chronological execution reaches the requested reports within the paid work budget. -/
def OriginalPaperOrdinaryActionWorkSuccess
    {p κ : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction κ Γ)) (stream : Nat → Bool)
    (initial : ReplayState p Q Sym) (reports offset budget : Nat) : Prop :=
  ∃ fuel finish rows,
    runTrailingSerialToReply (originalPaperOrdinaryLiteralPreDriver M)
      actions stream reports fuel offset (originalPaperOrdinaryLiteralStart initial) =
      some (finish,rows) ∧
    originalPaperPhysicalWorkClock rows ≤ budget

/-- Least successful work budget in extended nonnegative reals; infinity on noncompletion. -/
noncomputable def originalOrdinaryExtendedActionWork
    {p arity : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (actions : CommandSchedule (OriginalPaperParallelAction arity Γ))
    (initial : ReplayState p Q Sym) (reports offset : Nat) (x : Nat → Bool) : ℝ≥0∞ := by
  classical
  exact if done : ∃ k, OriginalPaperOrdinaryActionWorkSuccess M actions x initial reports offset k
    then (Nat.find done : ℝ≥0∞) else ⊤

/-- Every designated whole pre-report is correct on one common private stream. -/
def originalOrdinaryWholePreReports
    {p arity U : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (virtualBlank : Γ)
    (word : Fin U → OriginalPaperParallelAction arity Γ)
    (initial : ReplayState p Q Sym) (x : Nat → Bool) : Prop :=
  ∀ r : Fin U, ∃ L, OriginalPaperOrdinaryPreReportEvent M virtualBlank
    (originalPaperScheduleOfFiniteActionWord word) initial r.val L x

/-- Actual real logarithm to base two. -/
noncomputable def originalPaperRealBaseTwoLog (t : ℝ) : ℝ :=
  Real.log t / Real.log 2

/-- The exact manuscript shifted rate t log₂(t+2)/log₂(log₂(t+4)). -/
noncomputable def originalPaperRealRoundRate (u : ℝ) : ℝ :=
  u * originalPaperRealBaseTwoLog (u+2) /
    originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog (u+4))

/-- Eventual epsilon definition of the displayed simulator rate being little-o of the larger integer bound. -/
def TexHierarchyRateLittleOMaterial (f g : Nat→Nat):Prop:=
  ∀ ε : ℝ,0<ε→∃ N : Nat,∀ n≥N,originalPaperRealRoundRate (f n:ℝ)≤ε*(g n:ℝ)

end TwoTapes.TrailingInput

namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder TwoTapes.TrailingInput

/-- An ordinary deterministic multitape write/move/control instruction. -/
structure TexHierarchyOrdinaryInstructionMaterial (p : Nat) (Q Sym : Type) where
  state : Q
  write : Fin p→Sym
  move : Fin p→TwoTapes.StagedDecoder.Motion

/-- The finite deterministic transition function sees only finite control and scanned symbols. -/
abbrev TexHierarchyOrdinaryTableMaterial (p : Nat) (Q Sym : Type):=
  Q→(Fin p→Sym)→TexHierarchyOrdinaryInstructionMaterial p Q Sym

/-- Full ordinary work-tape contents and one head per tape. -/
structure TexHierarchyOrdinaryConfigurationMaterial (p : Nat) (Q Sym : Type) where
  state : Q
  heads : Fin p→Int
  tape : Cell p→Sym

/-- Current tuple of symbols scanned by the ordinary physical heads. -/
def texHierarchyOrdinaryScanMaterial {p : Nat} {Q Sym : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):Fin p→Sym:=
  fun i=>c.tape (i,c.heads i)

/-- Exactly one ordinary deterministic work tick. -/
def texHierarchyOrdinaryStepMaterial {p : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    TexHierarchyOrdinaryConfigurationMaterial p Q Sym:=
  let r:=T c.state (texHierarchyOrdinaryScanMaterial c)
  ⟨r.state,fun i=>c.heads i+(r.move i).offset,
    fun z=>if z.2=c.heads z.1 then r.write z.1 else c.tape z⟩

/-- Iterated actual primitive deterministic steps. -/
def texHierarchyPrimitiveRunMaterial {X : Type} (step : X→X):Nat→X→X
  | 0,c=>c
  | t+1,c=>texHierarchyPrimitiveRunMaterial step t (step c)

/-- An alphabet with an explicit bijection to a finite ordinal. -/
class TexHierarchyPhysicalFiniteCodeMaterial (α : Type) where
  width : Nat
  equiv : α≃Fin width

/-- An ordinary fixed multitape machine with finite state/alphabet, one binary input tape and verdict function. -/
structure TexHierarchyOrdinaryDeciderMaterial where
  p : Nat
  Q : Type
  Γ : Type
  stateCode : TexHierarchyPhysicalFiniteCodeMaterial Q
  symbolCode : TexHierarchyPhysicalFiniteCodeMaterial Γ
  input : Fin p
  table : TexHierarchyOrdinaryTableMaterial p Q Γ
  entry : Q
  blank : Γ
  zero : Γ
  one : Γ
  zeroNeOne : zero≠one
  blankNeZero : blank≠zero
  blankNeOne : blank≠one
  answer : Q → Option Bool

/-- Cold ordinary configuration with binary input on the selected tape and other cells blank. -/
def texHierarchyOrdinaryDeciderColdMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool):
    TexHierarchyOrdinaryConfigurationMaterial D.p D.Q D.Γ:=
  ⟨D.entry,fun _=>0,fun z=>if z.1=D.input∧0≤z.2 then
      match bits[z.2.toNat]? with | none=>D.blank | some b=>if b then D.one else D.zero
    else D.blank⟩

/-- First actual halting time and returned Boolean verdict. -/
def TexHierarchyOrdinaryFirstHaltMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool) (t : Nat) (b : Bool):Prop:=
  (∀ i<t,D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) i
    (texHierarchyOrdinaryDeciderColdMaterial D bits)).state=none) ∧
  D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) t
    (texHierarchyOrdinaryDeciderColdMaterial D bits)).state=some b

/-- Unrestricted finite-tape deterministic time class with total correctness and eventual uniform bound. -/
def TexHierarchyOrdinaryDTMaterial (f : Nat → Nat) (L : List Bool → Bool):Prop:=
  ∃ D : TexHierarchyOrdinaryDeciderMaterial,∃ C N : Nat,
    (∀ bits,∃ t,TexHierarchyOrdinaryFirstHaltMaterial D bits t (L bits)) ∧
    (∀ bits,N≤bits.length→∃ t≤C*f bits.length,TexHierarchyOrdinaryFirstHaltMaterial D bits t (L bits))

/-- Cold ordinary configuration with unary input of length n. -/
def texHierarchyPhysicalZeroUnaryMaterial {p : Nat} {Q Γ : Type}
    (gp : 0<p) (entry : Q) (mark blank : Γ) (n : Nat):
    TexHierarchyOrdinaryConfigurationMaterial p Q Γ:=
  ⟨entry,fun _=>0,fun z=>if z.1=⟨0,gp⟩∧0≤z.2∧z.2<Int.ofNat n then mark else blank⟩

/-- The actual clock first halts with g(n) marks and a following blank on its output tape. -/
def TexHierarchyPhysicalConventionalClockPaidMaterial {p : Nat} {Q Γ : Type}
    (gp : 0<p) (T : TexHierarchyOrdinaryTableMaterial p Q Γ) (entry stop : Q)
    (output : Fin p) (mark blank : Γ) (g : Nat→Nat) (n paid : Nat):Prop:=
  let seed:=texHierarchyPhysicalZeroUnaryMaterial gp entry mark blank n
  let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid seed
  out.state=stop ∧
  (∀ i≤g n,out.tape (output,Int.ofNat i)=if i<g n then mark else blank) ∧
  (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state≠stop)

/-- A fixed ordinary unary clock constructor total on positive inputs and eventually O(g(n)). -/
structure TexHierarchyPhysicalEventualConventionalClockMaterial (p : Nat) (Q Γ : Type)
    (g : Nat → Nat) (gp : 0<p) where
  table : TexHierarchyOrdinaryTableMaterial p Q Γ
  entry : Q
  stop : Q
  output : Fin p
  mark : Γ
  blank : Γ
  apart : mark≠blank
  total : ∀ n,0<n → ∃ paid,TexHierarchyPhysicalConventionalClockPaidMaterial gp table entry stop output mark blank g n paid
  eventual : ∃ K N : Nat,∀ n,0<n → N≤n → ∃ paid≤K*g n,
    TexHierarchyPhysicalConventionalClockPaidMaterial gp table entry stop output mark blank g n paid

/-- The ordinary deterministic time class with a real-valued time bound. -/
def TexHierarchyOrdinaryRealDTMaterial (f : Nat→ℝ) (L : List Bool→Bool):Prop:=
  ∃ D : TexHierarchyOrdinaryDeciderMaterial,∃ C : ℝ,∃ N : Nat,0≤C ∧
    (∀ bits,∃ t,TexHierarchyOrdinaryFirstHaltMaterial D bits t (L bits)) ∧
    (∀ bits,N≤bits.length → ∃ t : Nat,(t:ℝ)≤C*f bits.length ∧ TexHierarchyOrdinaryFirstHaltMaterial D bits t (L bits))

/-- The explicit larger real-log rate in the manuscript hierarchy corollary. -/
noncomputable def texHierarchyExplicitRealClockMaterial (n : Nat):ℝ:=
  (n:ℝ)*originalPaperRealBaseTwoLog ((n:ℝ)+2)/
    Real.sqrt (originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog ((n:ℝ)+4)))

end TwoTapes.Physical.Preparation

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder MeasureTheory
open scoped ENNReal

/-- A probability measure on infinite private fair-coin streams is determined
by the mass of every literal finite-prefix cylinder. The all-zero-length
cylinder also fixes its total mass to one. -/
def FairCoinLaw (μ : Measure (Nat→Bool)) : Prop :=
  ∀ s : Nat→Bool, ∀ n : Nat,
    μ {x | ∀ i<n, x i=s i}=ENNReal.ofReal ((mkRat 1 (2^n) : Rat):ℝ)

/-- The fair-prefix requirements are jointly attainable by a countably
additive measure on the ordinary product measurable space. -/
theorem fairCoinLaw_exists : ∃ μ : Measure (Nat→Bool), FairCoinLaw μ := by
  sorry

theorem online_randomized_pointwise_lower
    {p arity : Nat} {Q Sym Γ : Type} [Finite Q] [Finite Sym] [Finite Γ]
    [DecidableEq Γ]
    (more : p < arity) (pTwo : 2 ≤ p)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (blank : Γ)
    (initialState : Q) (physicalBlank : Sym)
    (μ : Measure (Nat→Bool)) (fair : FairCoinLaw μ)
    (ψ : ℝ) (positive : 0 < ψ)
    (pointwiseSuccess : ∀ (U : Nat) (word : Fin U → OriginalPaperParallelAction arity Γ)
      (i : Fin U),
      ENNReal.ofReal ((1 : ℝ)/2 + ψ) ≤ μ {x | ∃ L,
        OriginalPaperOrdinaryPreReportEvent M blank
          (originalPaperScheduleOfFiniteActionWord word)
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) i.val L x}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → OriginalPaperParallelAction arity Γ,
        (∀ i : Fin U, i.val + 1 = U → word i = (fun _ => (blank,.stay))) ∧
        let elapsed := originalOrdinaryExtendedActionWork M
          (originalPaperScheduleOfFiniteActionWord word)
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) U 0
        Measurable elapsed ∧
          ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ) / (8*(A : ℝ))) ≤
            MeasureTheory.lintegral μ elapsed := by
  sorry

theorem online_randomized_whole_transcript_lower
    {p arity : Nat} {Q Sym Γ : Type} [Finite Q] [Finite Sym] [Finite Γ]
    [DecidableEq Γ]
    (more : p < arity) (pTwo : 2 ≤ p)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (blank : Γ)
    (initialState : Q) (physicalBlank : Sym)
    (μ : Measure (Nat→Bool)) (fair : FairCoinLaw μ)
    (ψ : ℝ) (positive : 0 < ψ)
    (wholeSuccess : ∀ (U : Nat) (word : Fin U → OriginalPaperParallelAction arity Γ),
      ENNReal.ofReal ψ ≤
        μ {x | originalOrdinaryWholePreReports M blank word
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) x}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → OriginalPaperParallelAction arity Γ,
        (∀ i : Fin U, i.val + 1 = U → word i = (fun _ => (blank,.stay))) ∧
        let elapsed := originalOrdinaryExtendedActionWork M
          (originalPaperScheduleOfFiniteActionWord word)
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) U 0
        Measurable elapsed ∧
          ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ) / (8*(A : ℝ))) ≤
            MeasureTheory.lintegral μ elapsed := by
  sorry

end TwoTapes.TrailingInput

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Strict deterministic time hierarchy with no fixed global tape count,
under the exact shifted real-log little-o hypothesis and an ordinary
finite physical unary clock constructor. -/
theorem unrestricted_tape_time_hierarchy {p : Nat} {Q Γ : Type}
    [DecidableEq Q] [DecidableEq Γ]
    [TexHierarchyPhysicalFiniteCodeMaterial Q] [TexHierarchyPhysicalFiniteCodeMaterial Γ]
    (f g : Nat→Nat) (atLeastInput : ∀ n,n≤f n) (gAtLeast : ∀ n,n≤g n)
    (little : TexHierarchyRateLittleOMaterial f g)
    (gp : 0<p) (clock : TexHierarchyPhysicalEventualConventionalClockMaterial p Q Γ g gp):
    (∀ L,TexHierarchyOrdinaryDTMaterial f L→TexHierarchyOrdinaryDTMaterial g L) ∧
      ∃ L,TexHierarchyOrdinaryDTMaterial g L ∧ ¬TexHierarchyOrdinaryDTMaterial f L := by
  sorry

/-- In particular the displayed real-log clock strictly separates linear
ordinary deterministic time from the larger ordinary deterministic time
class, by a language decided by a fixed finite multitape machine. -/
theorem explicit_real_tape_time_hierarchy :
    (∀ L,TexHierarchyOrdinaryDTMaterial (fun n=>n) L→
      TexHierarchyOrdinaryRealDTMaterial texHierarchyExplicitRealClockMaterial L) ∧
    ∃ L,TexHierarchyOrdinaryRealDTMaterial texHierarchyExplicitRealClockMaterial L ∧
      ¬TexHierarchyOrdinaryDTMaterial (fun n=>n) L := by
  sorry

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Chronological exact-length replay of actual physical ticks, without silently stopping at a reply. -/
def texUnitOriginalRunWork {p : Nat} {Q Cmd Sym Reply : Type}
    (D : TrailingMachine p Q Cmd Sym Reply)
    (source : TwoTapes.StagedDecoder.CommandSchedule Cmd) (coins : TwoTapes.StagedDecoder.CoinTable) :
    Nat → TrailingState p Q Sym Cmd →
      Option (TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply))
  | 0,s => some (s,[])
  | n+1,s => do
    let (mid,out) ← trailingStep D source coins s
    let (last,tail) ← texUnitOriginalRunWork D source coins n mid
    return (last,out::tail)

/-- Entire virtual tape contents and one integer head per virtual tape. -/
structure TexActualVirtualRecordMaterial (k g : Nat) where
  data : Fin k→Int→Fin g
  head : Fin k→Int

/-- Read the whole virtual tuple before any write or move. -/
def texActualVirtualPreReport {k g : Nat} (v : TexActualVirtualRecordMaterial k g) :
    Fin k→Fin g := fun j=>v.data j (v.head j)

/-- Apply the same virtual command to the old scanned cells and move their respective heads. -/
def texActualVirtualRound {k g : Nat} (v : TexActualVirtualRecordMaterial k g)
    (cmd : OriginalPaperParallelAction k (Fin g)) : TexActualVirtualRecordMaterial k g :=
  ⟨fun j z=>if z=v.head j then (cmd j).1 else v.data j z,
    fun j=>v.head j+(cmd j).2.offset⟩

/-- The actual contiguous virtual command interval and its successive pre-reports. -/
def texActualVirtualRun {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) :
    Nat→Nat→TexActualVirtualRecordMaterial k g→
      Option (TexActualVirtualRecordMaterial k g × List (Fin k→Fin g))
  | 0, _, v => some (v,[])
  | n+1, start, v =>
    match source start with
    | none => none
    | some cmd =>
      (texActualVirtualRun source n (start+1) (texActualVirtualRound v cmd)).map
        (fun (last,rows)=> (last,texActualVirtualPreReport v :: rows))

/-- A report, a command intake, or an invalid simultaneous occurrence. -/
inductive TexActualVirtualRoundEvent (k g : Nat) where
  | report (symbols : Fin k→Fin g)
  | intake (command : LatchedInput (OriginalPaperParallelAction k (Fin g)))
  | bad

/-- Decode the literal physical row as a report, intake, invalid coincidence, or silent work. -/
def texActualPhysicalRoundEvents {p k g : Nat}
    (row : TrailingReport p (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)) :
    List (TexActualVirtualRoundEvent k g) :=
  match row.reply,row.consulted with
  | none,none => []
  | some reply,none => [.report reply]
  | none,some input => [.intake input]
  | some _,some _ => [.bad]

/-- Concatenate observable events from actual physical rows in chronological order. -/
def texActualPhysicalEventTrace {p k g : Nat}
    (rows : List (TrailingReport p (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))) :
    List (TexActualVirtualRoundEvent k g) :=
  rows.flatMap texActualPhysicalRoundEvents

/-- Count actual intakes, including any invalid simultaneous intake. -/
def texActualEventIntakeCount {k g : Nat} : List (TexActualVirtualRoundEvent k g)→Nat
  | [] => 0
  | e::es =>
    (match e with | .report _=>0 | .intake _=>1 | .bad=>1)+texActualEventIntakeCount es

/-- Count actual replies, including any invalid simultaneous reply. -/
def texActualEventReplyCount {k g : Nat} : List (TexActualVirtualRoundEvent k g)→Nat
  | [] => 0
  | e::es =>
    (match e with | .report _=>1 | .intake _=>0 | .bad=>1)+texActualEventReplyCount es

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

theorem online_two_tape_reduction
    (k g : Nat) (kPos : 0<k) (gPos : 0<g):
    ∃ (Q Sym : Type) (states symbols arena : Nat)
      (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
      (startMode : Q) (inputLetter : Fin g → Sym) (coldLetter : Sym) (blank : Fin g),
    Nonempty (OriginalPaperPreDriverPhase Q≃Fin states) ∧
    Nonempty (Sym≃Fin symbols) ∧
    Function.Injective inputLetter ∧ (∀ x,coldLetter≠inputLetter x) ∧
    (∀ st xs,P.asks st xs=false) ∧
    (∀ (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins other : CoinTable)
      (paid : Nat) (start : TrailingState 2 (OriginalPaperPreDriverPhase Q)
        (Sym) (OriginalPaperParallelAction k (Fin g))),
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=
        texUnitOriginalRunWork (originalPaperPreDriver P) source other paid start) ∧
    ∃ C : ℝ,0≤C ∧
    ∀ (ordinary : Int→Fin g) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
      (coins : CoinTable) (n : Nat),0<n →
      (∀ i<n,∃ cmd,source i=some cmd) →
      let start : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)):=
        ⟨⟨⟨.working startMode,fun i=>if i=0 then (0:Int) else 0,0,0⟩,
          fun z=>some (if z.1=0 then inputLetter (ordinary z.2) else coldLetter)⟩,0,none⟩
      let initial : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else blank,fun _=>0⟩
      ∃ paid mid before logicalMid past,
        texActualVirtualRun source n 0 initial=some (logicalMid,past) ∧
        before.filterMap TrailingReport.reply=past++[texActualVirtualPreReport logicalMid] ∧
        runTrailingToReply (originalPaperPreDriver P) source coins (n+1) paid start=some (mid,before) ∧
        texUnitOriginalRunWork (originalPaperPreDriver P) source coins before.length start=some (mid,before) ∧
        mid.cursor=n ∧ mid.work.header.ordinal=n+1 ∧
        (∃ m : Q,mid.work.header.control=.inputReady m) ∧
        texActualEventIntakeCount (texActualPhysicalEventTrace before)=n ∧
        texActualEventReplyCount (texActualPhysicalEventTrace before)=n+1 ∧
        (∀ r∈before,∀ seen,r.consulted=some seen→seen.position<n) ∧
        (before.length:ℝ)≤C*originalPaperRealRoundRate (n:ℝ) ∧
        (∀ row∈before,∀ i,-Int.ofNat ((4*arena)*n)≤row.workHeadsBefore i ∧
          row.workHeadsBefore i≤Int.ofNat ((4*arena)*n)) ∧
        (∀ i,-Int.ofNat ((2*arena)*(n+1))≤mid.work.header.heads i ∧
          mid.work.header.heads i≤Int.ofNat ((2*arena)*(n+1))) ∧
        ∃ count : Nat,count≤(16*arena+2)*n ∧ ∃ locate : Fin count→Cell 2,
          ∀ t≤before.length,∀ here rs,
            texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (here,rs) →
            ∀ i,∃ j,locate j=(i,here.work.header.heads i) := by
  sorry

end TwoTapes.Physical.Preparation

namespace FairPrefixMasks


/-- An infinite chronological Boolean coin stream. -/
abbrev CutStream := Nat → Bool

end FairPrefixMasks

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder FairPrefixMasks MeasureTheory
open scoped ENNReal

/-- Stack contents before the named command under the actual input schedule. -/
def originalTrailingStoreStackAt {κ : Nat}
    (source : CommandSchedule (StoreTuple κ)) (i : Fin κ) : Nat → List Bool
  | 0 => []
  | n+1 => match source n with
      | none => originalTrailingStoreStackAt source i n
      | some cmd => originalVirtualStoreStackNext (cmd i) (originalTrailingStoreStackAt source i n)

/-- Exactly T commands, with every pop and test performed on a nonempty stack. -/
def OriginalTrailingValidStoreSchedule {κ : Nat}
    (source : CommandSchedule (StoreTuple κ)) (T : Nat) : Prop :=
  (∀ n, n < T → (source n).isSome = true) ∧
  (∀ n, T ≤ n → source n = none) ∧
  ∀ n cmd, n < T → source n = some cmd →
    ∀ i, (cmd i = .pop ∨ cmd i = .test) →
      originalTrailingStoreStackAt source i n ≠ []

/-- Encode a finite store word as a terminating schedule. -/
def originalTrailingStoreScheduleOfWord {κ T : Nat}
    (word : Fin T → StoreTuple κ) : CommandSchedule (StoreTuple κ) :=
  fun i => if h : i < T then some (word ⟨i,h⟩) else none

/-- The chosen actual reply ordinal, input schedule, initial configuration and true whole reply. -/
structure SerialCorrectTest (p : Nat) (Q Cmd Sym Reply : Type) where
  source : CommandSchedule Cmd
  ordinal : Nat
  start : TrailingState p Q Sym Cmd
  truth : Reply

/-- The real observed designated reply equals its true value before the fuel cutoff. -/
def pureSerialObservedCorrectEvent {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply)
    (K : Nat) : CutStream → Prop :=
  fun x => trailingSerialLiteralAbsoluteReplyAtCap M t.source x t.ordinal K t.start = some t.truth

/-- Least successful physical serial fuel, or infinity on noncompletion. -/
noncomputable def originalTrailingExtendedSerialWork
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (x : Nat → Bool) : ℝ≥0∞ := by
  classical
  exact if done : ∃ k, runTrailingSerialToReply M source x cut k offset s ≠ none
    then (Nat.find done : ℝ≥0∞) else ⊤

/-- Check every emitted store reply against the exact valid source evolution in the reached trace. -/
noncomputable def originalTrailingWholeStoreAccept {p κ : Nat} {Q Sym : Type}
    (source : CommandSchedule (StoreTuple κ)) (T : Nat) :
    Option (TrailingState p Q Sym (StoreTuple κ) ×
      List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))) → Bool := by
  classical
  exact fun out => match out with
    | none => false
    | some (_,rows) => decide (∀ (d : Nat) (cmd : StoreTuple κ),
        d < T → source d = some cmd →
        trailingAbsoluteReplyAt rows d = some (fun i =>
          originalVirtualStoreLogicalReply (cmd i)
            (originalTrailingStoreStackAt source i d)))

/-- One actual completed whole store transcript at the literal fuel cutoff. -/
def originalTrailingWholeStoreAtCap {p κ : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (T K : Nat) (x : Nat → Bool) : Prop :=
  originalTrailingWholeStoreAccept source T
    (runTrailingSerialToReply M source x T K 0 (trailingInitial initial)) = true

end TwoTapes.TrailingInput

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder MeasureTheory
open scoped ENNReal

theorem binary_stores_pointwise_lower
    {p : Nat} {Q Sym : Type} [Finite Q] [Finite Sym]
    (M : TrailingMachine p Q (StoreTuple (p+1)) Sym (Fin (p+1) → Bool))
    (pTwo : 2 ≤ p) (initialState : Q) (blank : Sym)
    (μ : Measure (Nat→Bool)) (fair : FairCoinLaw μ)
    (ψ : ℝ) (positive : 0 < ψ)
    (correct :
      let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
      ∀ U (word : Fin U → StoreTuple (p+1)),
        let source := originalTrailingStoreScheduleOfWord word
        OriginalTrailingValidStoreSchedule source U →
        ∀ d cmd, d < U → source d = some cmd →
          ENNReal.ofReal ((1 : ℝ)/2+ψ) ≤ μ {bits | ∃ L,
            pureSerialObservedCorrectEvent M
              ⟨source,d,trailingInitial start,fun i =>
                originalVirtualStoreLogicalReply (cmd i)
                  (originalTrailingStoreStackAt source i d)⟩ L bits}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → StoreTuple (p+1),
        let source := originalTrailingStoreScheduleOfWord word
        let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
        OriginalTrailingValidStoreSchedule source U ∧
        let work := originalTrailingExtendedSerialWork M source U 0 (trailingInitial start)
        Measurable work ∧
        ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ)/(8*(A : ℝ))) ≤
          MeasureTheory.lintegral μ work := by
  sorry

theorem binary_stores_whole_transcript_lower
    {p : Nat} {Q Sym : Type} [Finite Q] [Finite Sym]
    (M : TrailingMachine p Q (StoreTuple (p+1)) Sym (Fin (p+1) → Bool))
    (pTwo : 2 ≤ p) (initialState : Q) (blank : Sym)
    (μ : Measure (Nat→Bool)) (fair : FairCoinLaw μ)
    (ψ : ℝ) (positive : 0 < ψ)
    (joint :
      let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
      ∀ U (word : Fin U → StoreTuple (p+1)),
        let source := originalTrailingStoreScheduleOfWord word
        OriginalTrailingValidStoreSchedule source U →
        ENNReal.ofReal ψ ≤ μ {bits | ∃ L,
          originalTrailingWholeStoreAtCap M source start U L bits}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → StoreTuple (p+1),
        let source := originalTrailingStoreScheduleOfWord word
        let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
        OriginalTrailingValidStoreSchedule source U ∧
        let work := originalTrailingExtendedSerialWork M source U 0 (trailingInitial start)
        Measurable work ∧
        ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ)/(8*(A : ℝ))) ≤
          MeasureTheory.lintegral μ work := by
  sorry

end TwoTapes.TrailingInput
