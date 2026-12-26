module

public import TrailingOriginalPaperPhysicalPrePort

@[expose] public section

/-! Ordinary paper pre-move presentation through the existing
physical Machine primitive: work inspects only the current physical
scan, finite held action and its genuine optional bit. Output retires
before a new action is available. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

abbrev OriginalPaperOrdinaryPreMachine (p κ : Nat) (Q Sym Γ : Type) :=
  Machine p Q (Option (OriginalPaperParallelAction κ Γ)) Sym (Fin κ → Γ)

abbrev OriginalPaperOrdinaryHeldControl (κ : Nat) (Q Γ : Type) :=
  Q × Option (OriginalPaperParallelAction κ Γ)

/-- The input controller holds only the last actual action in finite
control. A genuine work tick performs the original tape transition;
acceptance only replaces the held finite command. -/
def originalPaperOrdinaryPreProgram {p κ : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) :
    OriginalPaperPreWorkProgram p κ (OriginalPaperOrdinaryHeldControl κ Q Γ) Sym Γ where
  asks := fun state xs => M.requestsCoin state.1 state.2 xs
  workTick := fun state xs bit =>
    let a := M.transition state.1 state.2 xs bit
    ⟨(a.control,state.2),a.write,a.move,a.reply⟩
  accept := fun state cmd => (state.1, some cmd)

def originalPaperOrdinaryBlank {p : Nat} {Q Sym : Type} (q : Q) (blank : Sym) :
    ReplayState p Q Sym :=
  ⟨⟨q, fun _ => 0, 0, 0⟩, fun _ => some blank⟩

def originalPaperOrdinaryHold {p κ : Nat} {Q Sym Γ : Type}
    (held : Option (OriginalPaperParallelAction κ Γ)) (s : ReplayState p Q Sym) :
    ReplayState p (OriginalPaperOrdinaryHeldControl κ Q Γ) Sym :=
  originalPaperPhysicalLift (fun q => (q,held)) s

/-- The genuine usual-machine work instruction retains the same
physical writes, moves, report, and original q, with only one finite
already-held action kept between calls. -/
theorem original_paper_ordinary_pre_same_work_instruction
    {p κ : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ)
    (q : Q) (held : Option (OriginalPaperParallelAction κ Γ)) (xs : Fin p → Sym) (bit : Option Bool) :
    let a := M.transition q held xs bit
    let port := originalPaperOrdinaryPreProgram M
    let b := port.workTick (q,held) xs bit
    port.asks (q,held) xs = M.requestsCoin q held xs ∧
    b.control = (a.control,held) ∧ b.write = a.write ∧ b.move = a.move ∧ b.reply = a.reply := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The typical one post-report intake is a finite-control-only
replacement of the actual held action, not a charged work transition. -/
theorem original_paper_ordinary_pre_accept_finite_only
    {p κ : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ)
    (q : Q) (old : Option (OriginalPaperParallelAction κ Γ)) (cmd : OriginalPaperParallelAction κ Γ) :
    (originalPaperOrdinaryPreProgram M).accept (q,old) cmd = (q,some cmd) := by
  rfl

/-- The actual initial origin, tape and local coins are unchanged by
the empty held-action finite state. -/
theorem original_paper_ordinary_pre_initial_held_blank
    {p κ : Nat} {Q Sym Γ : Type} (q : Q) (blank : Sym) :
    let new := originalPaperOrdinaryHold (κ := κ) (Γ := Γ) none
      (originalPaperOrdinaryBlank (p := p) q blank)
    new.header.control = (q, none) ∧ new.header.heads = (fun _ => 0) ∧
      new.header.ordinal = 0 ∧ new.header.nextCoin = 0 ∧
      (∀ x, new.tape x = some blank) := by
  exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩

/-- The ordinary Machine.advance instruction agrees with the lifted
current command's work-only instruction on the entire physical
configuration and same optional whole report. -/
theorem original_paper_ordinary_pre_advance
    {p κ : Nat} {Q Sym Γ : Type}
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ)
    (held : Option (OriginalPaperParallelAction κ Γ))
    (s : ReplayState p Q Sym) (coins : CoinTable) (xs : Fin p → Sym) :
    let port := originalPaperOrdinaryPreProgram M
    let normalized : Machine p (OriginalPaperOrdinaryHeldControl κ Q Γ) Unit Sym (Fin κ → Γ) :=
      { requestsCoin := fun q _ x => port.asks q x
        transition := fun q _ x b => port.workTick q x b }
    let original := advance M coins s held xs
    advance normalized coins (originalPaperOrdinaryHold held s) () xs =
      (originalPaperOrdinaryHold held original.1, original.2) := by
  rfl

end TwoTapes.TrailingInput
