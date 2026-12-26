module

public import TrailingOriginalVirtualStorePostMoveReport

@[expose] public section

/-! Concrete Section 2/7 controllers on the same p physical tapes.
The arbitrary simulator data are ordinary finite-control instructions,
not certificates of a run, a successful report, or a cost bound. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

abbrev OriginalPaperParallelAction (κ : Nat) (Γ : Type) := Fin κ → Γ × Motion

/-- The pre-move port normal form. A work instruction is the actual
p-tape Action with an optional whole pre-report. Receiving a parallel
virtual action changes finite control only; the real driver below
implements receipt by a stationary read/rewrite work tick. -/
structure OriginalPaperPreWorkProgram (p κ : Nat) (Q Sym Γ : Type) where
  asks : Q → (Fin p → Sym) → Bool
  workTick : Q → (Fin p → Sym) → Option Bool → Action p Q Sym (Fin κ → Γ)
  accept : Q → OriginalPaperParallelAction κ Γ → Q

inductive OriginalPaperPreDriverPhase (Q : Type) where
  | working (q : Q)
  | inputReady (q : Q)

/-- The stored command is one finite input symbol, not an auxiliary
work tape or a transcript. The simulator's own Q is unchanged. -/
inductive OriginalPaperStorePortPhase (Q : Type) (κ : Nat) where
  | boot (q : Q)
  | inputReady (q : Q)
  | working (q : Q) (held : StoreTuple κ)

def originalPaperPhysicalLift {p : Nat} {Q R Sym : Type}
    (control : Q → R) (s : ReplayState p Q Sym) : ReplayState p R Sym :=
  ⟨⟨control s.header.control, s.header.heads, s.header.ordinal, s.header.nextCoin⟩, s.tape⟩

/-- Work actions are fixed off the command, not off any tape report. -/
def originalPaperCompiledVirtualAction {κ : Nat} {Γ : Type}
    (encode : Bool → Γ) (dummy : Γ) (cmd : StoreTuple κ) :
    OriginalPaperParallelAction κ Γ :=
  fun i => (originalVirtualStoreWrite encode dummy (cmd i), originalVirtualStoreMotion (cmd i))

/-- The reference receives the fixed compiled virtual action word. -/
def originalPaperCompiledPreSource {κ : Nat} {Γ : Type}
    (encode : Bool → Γ) (dummy : Γ) (source : CommandSchedule (StoreTuple κ)) :
    CommandSchedule (OriginalPaperParallelAction κ Γ) :=
  fun o => (source o).map (originalPaperCompiledVirtualAction encode dummy)

def originalPaperPortCoinRequest (ask : Bool) : FirstRequest :=
  if ask then .coin else .neither

def originalPaperPreWorkLift {p κ : Nat} {Q Sym Γ : Type}
    (raw : Action p Q Sym (Fin κ → Γ)) :
    TrailingAction p (OriginalPaperPreDriverPhase Q) Sym (Fin κ → Γ) :=
  let q := match raw.reply with
    | none => OriginalPaperPreDriverPhase.working raw.control
    | some _ => OriginalPaperPreDriverPhase.inputReady raw.control
  ⟨⟨q, raw.write, raw.move, raw.reply⟩, false⟩

def originalPaperStoreBootLift {p κ : Nat} {Q Sym Γ : Type}
    (raw : Action p Q Sym (Fin κ → Γ)) :
    TrailingAction p (OriginalPaperStorePortPhase Q κ) Sym (Fin κ → Bool) :=
  let q := match raw.reply with
    | none => OriginalPaperStorePortPhase.boot raw.control
    | some _ => OriginalPaperStorePortPhase.inputReady raw.control
  ⟨⟨q, raw.write, raw.move, none⟩, false⟩

def originalPaperStoreWorkLift {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (held : StoreTuple κ) (raw : Action p Q Sym (Fin κ → Γ)) :
    TrailingAction p (OriginalPaperStorePortPhase Q κ) Sym (Fin κ → Bool) :=
  match raw.reply with
  | none => ⟨⟨.working raw.control held, raw.write, raw.move, none⟩, false⟩
  | some report =>
    ⟨⟨.inputReady raw.control, raw.write, raw.move,
      some (originalVirtualStoreReportReply encode held report)⟩, true⟩

/-- Actual reference pre-move protocol on p work tapes. No outside
storage: the only act of receiving rewrites the p scanned cells with
their existing values and stays, allowing input to advance one place. -/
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

/-- The p-work-tape staged-store adapter. It emits nothing at initial
pre-report 0. A later raw report is converted on that very work
instruction using the single held command; no consultation occurs
until the next actual tick. -/
def originalPaperStorePreAdapter {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ) :
    TrailingMachine p (OriginalPaperStorePortPhase Q κ) (StoreTuple κ) Sym (Fin κ → Bool) where
  firstRequest := fun state _ xs => match state with
    | .boot q => originalPaperPortCoinRequest (program.asks q xs)
    | .inputReady _ => .consult
    | .working q _ => originalPaperPortCoinRequest (program.asks q xs)
  coinAfterConsult := fun _ _ _ _ => false
  consultAfterCoin := fun _ _ _ _ => false
  transition := fun state _ fresh xs bit => match state with
    | .boot q => originalPaperStoreBootLift (program.workTick q xs bit)
    | .inputReady q => match fresh with
      | none => ⟨⟨.inputReady q, xs, fun _ => .stay, none⟩, false⟩
      | some cmd =>
        ⟨⟨.working (program.accept q (originalPaperCompiledVirtualAction encode dummy cmd)) cmd,
          xs, fun _ => .stay, none⟩, false⟩
    | .working q cmd => originalPaperStoreWorkLift encode cmd (program.workTick q xs bit)

/-- On a work instruction both actual port controllers perform the
same physical writes and moves. During work neither asks to consult
input before or after any attempted coin. -/
theorem original_paper_port_actual_work_actions_agree
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (q : Q) (xs : Fin p → Sym) (bit : Option Bool) (held : StoreTuple κ)
    (prior : Option (StoreTuple κ)) (refPrior : Option (OriginalPaperParallelAction κ Γ)) :
    let R := originalPaperPreDriver program
    let S := originalPaperStorePreAdapter program encode dummy
    let raw := program.workTick q xs bit
    let refTick := R.transition (.working q) refPrior none xs bit
    let bootTick := S.transition (.boot q) prior none xs bit
    let storeTick := S.transition (.working q held) prior none xs bit
    (R.firstRequest (.working q) refPrior xs = S.firstRequest (.boot q) prior xs) ∧
    (R.firstRequest (.working q) refPrior xs = S.firstRequest (.working q held) prior xs) ∧
    (∀ b, R.consultAfterCoin (.working q) refPrior xs b = false ∧
      S.consultAfterCoin (.boot q) prior xs b = false ∧
      S.consultAfterCoin (.working q held) prior xs b = false) ∧
    refTick.work.write = raw.write ∧ refTick.work.move = raw.move ∧ refTick.work.reply = raw.reply ∧
    bootTick.work.write = raw.write ∧ bootTick.work.move = raw.move ∧ bootTick.work.reply = none ∧
    bootTick.moveInputRight = false ∧
    storeTick.work.write = raw.write ∧ storeTick.work.move = raw.move ∧
    storeTick.work.reply = raw.reply.map (originalVirtualStoreReportReply encode held) ∧
    storeTick.moveInputRight = raw.reply.isSome := by
  intro R S raw refTick bootTick storeTick
  refine ⟨rfl,rfl,(fun _ => ⟨rfl,rfl,rfl⟩),rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · change (originalPaperStoreWorkLift encode held raw).work.write = raw.write
    cases seen : raw.reply <;> simp [originalPaperStoreWorkLift, seen]
  · change (originalPaperStoreWorkLift encode held raw).work.move = raw.move
    cases seen : raw.reply <;> simp [originalPaperStoreWorkLift, seen]
  · change (originalPaperStoreWorkLift encode held raw).work.reply =
        raw.reply.map (originalVirtualStoreReportReply encode held)
    cases seen : raw.reply <;> simp [originalPaperStoreWorkLift, seen]
  · change (originalPaperStoreWorkLift encode held raw).moveInputRight = raw.reply.isSome
    cases seen : raw.reply <;> simp [originalPaperStoreWorkLift, seen]

/-- The actual intake control uses the identical compiled action on
both sides, without a coin, an output, or a change to a work symbol
or work-head position. The store input head stays until the reply. -/
theorem original_paper_port_actual_intake_actions_agree
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (q : Q) (xs : Fin p → Sym) (cmd : StoreTuple κ)
    (prior : Option (StoreTuple κ)) (refPrior : Option (OriginalPaperParallelAction κ Γ)) :
    let R := originalPaperPreDriver program
    let S := originalPaperStorePreAdapter program encode dummy
    let ac := originalPaperCompiledVirtualAction encode dummy cmd
    let r := R.transition (.inputReady q) refPrior (some ac) xs none
    let s := S.transition (.inputReady q) prior (some cmd) xs none
    R.firstRequest (.inputReady q) refPrior xs = .consult ∧
    S.firstRequest (.inputReady q) prior xs = .consult ∧
    R.coinAfterConsult (.inputReady q) refPrior ac xs = false ∧
    S.coinAfterConsult (.inputReady q) prior cmd xs = false ∧
    r.work.control = .working (program.accept q ac) ∧
    s.work.control = .working (program.accept q ac) cmd ∧
    r.work.write = xs ∧ s.work.write = xs ∧
    r.work.move = (fun _ => .stay) ∧ s.work.move = (fun _ => .stay) ∧
    r.work.reply = none ∧ s.work.reply = none ∧
    r.moveInputRight = true ∧ s.moveInputRight = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end TwoTapes.TrailingInput
