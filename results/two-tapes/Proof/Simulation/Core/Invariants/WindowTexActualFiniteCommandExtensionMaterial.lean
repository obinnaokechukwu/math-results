module
public import WindowTexActualVirtualRunBlockMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Finite actual command input, with absence beyond its end. -/
def texActualFiniteCommandSourceMaterial {Cmd : Type} (commands : List Cmd) : CommandSchedule Cmd :=
  fun i=>commands[i]?

/-- A total auxiliary extension for the upper-bound argument.
The padding is used only after the actual short input; it is
never a command consulted by the extracted short-source run. -/
def texActualFiniteCommandExtensionMaterial {Cmd : Type} (commands : List Cmd)
    (padding : Cmd) : CommandSchedule Cmd :=
  fun i=>some (commands[i]?.getD padding)

theorem texActualFiniteCommandExtensionAgreementMaterial {Cmd : Type}
    (commands : List Cmd) (padding : Cmd) :
    (∀ i<commands.length,texActualFiniteCommandExtensionMaterial commands padding i=
      texActualFiniteCommandSourceMaterial commands i) ∧
    (∀ i,∃ cmd,texActualFiniteCommandExtensionMaterial commands padding i=some cmd) :=by
  refine ⟨?_,?_⟩
  · intro i hi
    have atI : commands[i]?=some commands[i]:=(List.getElem?_eq_some_getElem_iff hi).mpr True.intro
    simp only [texActualFiniteCommandExtensionMaterial,texActualFiniteCommandSourceMaterial,atI,Option.getD_some]
  · intro i
    exact ⟨commands[i]?.getD padding,rfl⟩

/-- With a nonempty logical alphabet the auxiliary extension is
an explicitly chosen legal command, not an unspecified stream.
Each virtual head stays put on the auxiliary padding command. -/
def texActualFiniteParallelPaddingMaterial {k g : Nat} (blank : Fin g) :
    OriginalPaperParallelAction k (Fin g) :=
  fun _=>(blank,.stay)

/-- Totality of the explicit auxiliary virtual evaluator only.
This supplies no physical execution or clock certificate. -/
theorem texActualVirtualRunTotalSourceMaterial {k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (total : ∀ i,∃ cmd,source i=some cmd)
    (n start : Nat) (entry : TexActualVirtualRecordMaterial k g) :
    ∃ finish rows,texActualVirtualRun source n start entry=some (finish,rows) :=by
  induction n generalizing start entry with
  | zero => exact ⟨entry,[],rfl⟩
  | succ n ih =>
    obtain ⟨cmd,present⟩:=total start
    obtain ⟨finish,rows,tail⟩:=ih (start+1) (texActualVirtualRound entry cmd)
    exact ⟨finish,texActualVirtualPreReport entry::rows,texActualVirtualRunSucc source n start entry finish cmd rows present tail⟩

end TwoTapes.Physical.Preparation
