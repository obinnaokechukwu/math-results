module
public import WindowTexOriginalHierarchyOrdinaryVirtualScheduleMaterial
public import WindowTexActualFiniteCommandExtensionMaterial
public import WindowTexActualVirtualRunPrefixSplitMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The first T ordinary virtual commands as a finite list. This is
a mathematical witness for specializing the actual online theorem;
the internalized ordinary physical table does not read this list. -/
def texHierarchyOrdinaryFiniteCommandsMaterial {k g : Nat} {Q : Type}
    (V : TexHierarchyOrdinaryTableMaterial k Q (Fin g))
    (initial : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)) (T : Nat):
    List (OriginalPaperParallelAction k (Fin g)):=
  List.ofFn fun i : Fin T=>
    let c:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) i.val initial
    texHierarchyOrdinaryParallelActionMaterial (V c.state (texHierarchyOrdinaryScanMaterial c))

theorem texHierarchyOrdinaryFiniteCommandsLengthMaterial {k g : Nat} {Q : Type}
    (V : TexHierarchyOrdinaryTableMaterial k Q (Fin g))
    (initial : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)) (T : Nat):
    (texHierarchyOrdinaryFiniteCommandsMaterial V initial T).length=T :=
  List.length_ofFn

theorem texHierarchyOrdinaryFiniteCommandsAgreementMaterial {k g : Nat} {Q : Type}
    (V : TexHierarchyOrdinaryTableMaterial k Q (Fin g))
    (initial : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)) (T : Nat):
    ∀ i<T,texActualFiniteCommandSourceMaterial (texHierarchyOrdinaryFiniteCommandsMaterial V initial T) i=
      texHierarchyOrdinaryVirtualScheduleMaterial V initial i :=by
  intro i hi
  unfold texActualFiniteCommandSourceMaterial texHierarchyOrdinaryFiniteCommandsMaterial
  rw [List.getElem?_ofFn,dite_eq_left hi]
  rfl

/-- Append the next genuine ordinary pre-report after the T actual
rounds, including the report on which a halt is detected. -/
theorem texHierarchyOrdinaryReportHistorySnocMaterial {k g : Nat} {Q : Type}
    (V : TexHierarchyOrdinaryTableMaterial k Q (Fin g))
    (initial : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)) (n date : Nat):
    texHierarchyOrdinaryReportHistoryMaterial V initial n date++
      [texHierarchyOrdinaryScanMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) (date+n) initial)]=
      texHierarchyOrdinaryReportHistoryMaterial V initial (n+1) date :=by
  induction n generalizing date with
  | zero=>simp only [texHierarchyOrdinaryReportHistoryMaterial,List.nil_append,Nat.add_zero]
  | succ n ih=>
    simp only [texHierarchyOrdinaryReportHistoryMaterial,List.cons_append]
    have sum : date+(n+1)=date+1+n:=by omega
    rw [sum,ih (date+1)]
    rfl

theorem texHierarchyOrdinaryReportHistoryAtMaterial {k g : Nat} {Q : Type}
    (V : TexHierarchyOrdinaryTableMaterial k Q (Fin g))
    (initial : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)) (n date i : Nat) (inside : i<n):
    (texHierarchyOrdinaryReportHistoryMaterial V initial n date)[i]?=
      some (texHierarchyOrdinaryScanMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) (date+i) initial)) :=by
  induction n generalizing date i with
  | zero=>omega
  | succ n ih=>
    cases i with
    | zero=>simp only [texHierarchyOrdinaryReportHistoryMaterial,List.getElem?_cons_zero,Nat.add_zero]
    | succ i=>
      simp only [texHierarchyOrdinaryReportHistoryMaterial,List.getElem?_cons_succ]
      have sum : date+(i+1)=date+1+i:=by omega
      rw [sum]
      exact ih (date+1) i (by omega)

/-- The actual finite source evaluator from native online replay
has the same T-round endpoint and intermediate pre-reports as the
ordinary reference machine. The source agreement is only on real
commands 0,...,T-1. -/
theorem texHierarchyOrdinaryFiniteReferenceRunMaterial {k g : Nat} {Q : Type}
    (V : TexHierarchyOrdinaryTableMaterial k Q (Fin g))
    (initial : TexHierarchyOrdinaryConfigurationMaterial k Q (Fin g)) (T : Nat):
    texActualVirtualRun (texActualFiniteCommandSourceMaterial (texHierarchyOrdinaryFiniteCommandsMaterial V initial T))
      T 0 (texHierarchyOrdinaryVirtualRecordMaterial initial)=
      some (texHierarchyOrdinaryVirtualRecordMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) T initial),
        texHierarchyOrdinaryReportHistoryMaterial V initial T 0) :=by
  have same:=texActualVirtualRunSameSourcePrefixMaterial
    (texHierarchyOrdinaryVirtualScheduleMaterial V initial)
    (texActualFiniteCommandSourceMaterial (texHierarchyOrdinaryFiniteCommandsMaterial V initial T))
    T 0 (texHierarchyOrdinaryVirtualRecordMaterial initial)
    (by intro i hi; simp only [Nat.zero_add]; exact (texHierarchyOrdinaryFiniteCommandsAgreementMaterial V initial T i hi).symm)
  rw [←same]
  simpa only [Nat.zero_add,texHierarchyPrimitiveRunMaterial] using
    texHierarchyOrdinaryVirtualScheduleRunMaterial V initial T 0

end TwoTapes.Physical.Preparation
