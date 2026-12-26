module

public import TrailingOriginalPaperPhysicalPrePort

@[expose] public section

/-! Exact distinct physical and virtual arities for the manuscript
reduction. Extra virtual tapes stay blank; the same p work heads,
controller and chronological bit are used by the supplied simulator. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

def originalPaperIdlePaddedAction {κ extra : Nat} {Γ : Type}
    (blank : Γ) (small : OriginalPaperParallelAction κ Γ) :
    OriginalPaperParallelAction (κ+extra) Γ :=
  Fin.addCases small (fun _ => (blank, .stay))

def originalPaperProjectWideReport {κ extra : Nat} {Γ : Type}
    (wide : Fin (κ+extra) → Γ) : Fin κ → Γ :=
  fun i => wide (Fin.castAdd extra i)

def originalPaperProjectWideAction {κ extra : Nat} {Γ : Type}
    (wide : OriginalPaperParallelAction (κ+extra) Γ) : OriginalPaperParallelAction κ Γ :=
  fun i => wide (Fin.castAdd extra i)

def originalPaperWidenStoreTuple {κ extra : Nat} (small : StoreTuple κ) :
    StoreTuple (κ+extra) :=
  Fin.addCases small (fun _ => .test)

/-- Restrict a genuine simulator for κ+extra virtual tapes without
changing its p physical tapes, work alphabet, or underlying control.
Only its fixed unused virtual inputs and the report projection change. -/
def originalPaperRestrictVirtualArity {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ) (blank : Γ) :
    OriginalPaperPreWorkProgram p κ Q Sym Γ where
  asks := wide.asks
  workTick := fun q xs coin =>
    let a := wide.workTick q xs coin
    ⟨a.control, a.write, a.move, a.reply.map (originalPaperProjectWideReport (extra := extra))⟩
  accept := fun q cmd => wide.accept q (originalPaperIdlePaddedAction (extra := extra) blank cmd)

/-- Restricting the deterministic padded input literally gives the original. -/
theorem original_paper_wide_action_project_padding {κ extra : Nat} {Γ : Type}
    (blank : Γ) (cmd : OriginalPaperParallelAction κ Γ) :
    originalPaperProjectWideAction
      (originalPaperIdlePaddedAction (extra := extra) blank cmd) = cmd := by
  funext i
  change Fin.addCases (n := extra) (motive := fun _ => Γ × Motion)
    cmd (fun _ => (blank, Motion.stay)) (Fin.castAdd extra i) = cmd i
  exact Fin.addCases_left (motive := fun _ => Γ × Motion)
    (left := cmd) (right := fun _ : Fin extra => (blank, Motion.stay)) i

/-- All extra virtual source tapes remain at their current blank cell:
their actual replacement symbol and movement are fixed and independent
of the simulator reports. -/
theorem original_paper_virtual_extra_action_blank_stay {κ extra : Nat} {Γ : Type}
    (blank : Γ) (cmd : OriginalPaperParallelAction κ Γ) (i : Fin extra) :
    originalPaperIdlePaddedAction blank cmd (Fin.natAdd κ i) = (blank,.stay) := by
  exact Fin.addCases_right i

/-- Parallel source actions of the literal extension of the measured
store word equal exactly the permitted idle-padding actions. -/
theorem original_paper_compiled_action_of_wide_store {κ extra : Nat} {Γ : Type}
    (encode : Bool → Γ) (blank : Γ) (cmd : StoreTuple κ) :
    originalPaperCompiledVirtualAction encode blank (originalPaperWidenStoreTuple (extra := extra) cmd) =
      originalPaperIdlePaddedAction (extra := extra) blank
        (originalPaperCompiledVirtualAction encode blank cmd) := by
  funext z
  refine Fin.addCases ?_ ?_ z
  · intro i
    simp only [originalPaperCompiledVirtualAction, originalPaperWidenStoreTuple,
      originalPaperIdlePaddedAction, Fin.addCases_left]
  · intro i
    simp only [originalPaperCompiledVirtualAction, originalPaperWidenStoreTuple,
      originalPaperIdlePaddedAction, Fin.addCases_right, originalVirtualStoreWrite,
      originalVirtualStoreMotion]

/-- Reply presence and all actual physical work-action fields are
unchanged, on the same true scanned cells and the same attempted bit. -/
theorem original_paper_restrict_virtual_arity_same_work {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ) (blank : Γ)
    (q : Q) (xs : Fin p → Sym) (b : Option Bool) :
    let small := originalPaperRestrictVirtualArity wide blank
    let a := wide.workTick q xs b
    let a' := small.workTick q xs b
    small.asks q xs = wide.asks q xs ∧
    a'.control = a.control ∧ a'.write = a.write ∧ a'.move = a.move ∧
    a'.reply = a.reply.map (originalPaperProjectWideReport (extra := extra)) ∧
    a'.reply.isSome = a.reply.isSome := by
  intro small a a'
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  exact Option.isSome_map

/-- Only the genuine wide machine's finite intake-control update is
used: the small action is padded at that very intake. -/
theorem original_paper_restrict_virtual_arity_same_intake {p κ extra : Nat} {Q Sym Γ : Type}
    (wide : OriginalPaperPreWorkProgram p (κ+extra) Q Sym Γ) (blank : Γ)
    (q : Q) (a : OriginalPaperParallelAction κ Γ) :
    (originalPaperRestrictVirtualArity wide blank).accept q a =
      wide.accept q (originalPaperIdlePaddedAction (extra := extra) blank a) := by
  rfl

end TwoTapes.TrailingInput
