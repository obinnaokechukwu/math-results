module
public import WindowTexOriginalHierarchyOrdinaryLanguageClassMaterial
public import WindowTexOriginalHierarchyPhysicalCanonicalColdRigRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- A source decider whose entry control already answers has a
literal fixed one-state two-tape binary description. Its real
first halt is at time zero on every input. This handles the sole
case in which the positive-round online theorem cannot be applied. -/
def texHierarchyConstantTwoTapeMachineMaterial (b : Bool):TexHierarchyTwoTapeMachineMaterial 1 3 where
  start:=0
  blank:=0
  inputZero:=1
  inputOne:=2
  zeroOne:=by decide
  blankZero:=by decide
  blankOne:=by decide
  answer:=fun _=>some b
  table:=fun q xs=>⟨q,xs,fun _=>.stay⟩

theorem texHierarchyOrdinaryInitialHaltLanguageMaterial (D : TexHierarchyOrdinaryDeciderMaterial)
    (language : List Bool→Bool) (b : Bool)
    (initialHalt : D.answer D.entry=some b)
    (total : ∀ bits,∃ t,TexHierarchyOrdinaryFirstHaltMaterial D bits t (language bits)):
    ∀ bits,language bits=b:=by
  intro bits
  obtain ⟨t,first,last⟩:=total bits
  have tZero : t=0:=by
    by_cases positive : 0<t
    · have impossible:=first 0 positive
      change D.answer D.entry=none at impossible
      rw [initialHalt] at impossible
      cases impossible
    · omega
  subst t
  change D.answer D.entry=some (language bits) at last
  exact Option.some.inj (last.symm.trans initialHalt)

/-- The actual immediate-halt representative has bounded ordinary
physical clock zero, regardless of the numerical rate function.
No dummy positive transition or nonempty-input assumption is used. -/
theorem texHierarchyOrdinaryInitialHaltRepresentativeMaterial (D : TexHierarchyOrdinaryDeciderMaterial)
    (language : List Bool→Bool) (b : Bool)
    (initialHalt : D.answer D.entry=some b)
    (total : ∀ bits,∃ t,TexHierarchyOrdinaryFirstHaltMaterial D bits t (language bits)):
    let M:=texHierarchyConstantTwoTapeMachineMaterial b
    ∀ bits,∃ t : Nat,t=0 ∧
      (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
      M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some (language bits):=by
  intro M bits
  refine ⟨0,rfl,?_,?_⟩
  · intro i impossible
    omega
  · have same:=texHierarchyOrdinaryInitialHaltLanguageMaterial D language b initialHalt total bits
    change some b=some (language bits)
    rw [same]

end TwoTapes.Physical.Preparation
