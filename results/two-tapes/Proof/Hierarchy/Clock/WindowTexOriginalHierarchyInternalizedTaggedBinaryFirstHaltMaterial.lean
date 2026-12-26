module
public import WindowTexOriginalHierarchyInternalizedTaggedBinaryRepresentativeMaterial
public import WindowTexOriginalHierarchyOrdinaryLanguageClassMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The finite binary two-tape description is also an ordinary
multitape decider table with exactly two tapes and input tape zero.
This is a carrier convention, not an extra execution. -/
def texHierarchyTwoTapeDescriptionOrdinaryMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a):
    TexHierarchyOrdinaryDeciderMaterial where
  p:=2
  Q:=Fin q
  Γ:=Fin a
  stateCode:=texHierarchyPhysicalFinCodeMaterial q
  symbolCode:=texHierarchyPhysicalFinCodeMaterial a
  input:=0
  table:=M.table
  entry:=M.start
  blank:=M.blank
  zero:=M.inputZero
  one:=M.inputOne
  zeroNeOne:=M.zeroOne
  blankNeZero:=M.blankZero
  blankNeOne:=M.blankOne
  answer:=M.answer

theorem texHierarchyTwoTapeDescriptionOrdinaryColdMaterial {q a : Nat} (M : TexHierarchyTwoTapeMachineMaterial q a)
    (bits : List Bool):
    texHierarchyOrdinaryDeciderColdMaterial (texHierarchyTwoTapeDescriptionOrdinaryMaterial M) bits=
      texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits:=by
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    rcases z with ⟨i,z⟩
    change Fin 2 at i
    change (if i=0∧0≤z then match bits[z.toNat]? with
      | none=>M.blank
      | some b=>if b then M.inputOne else M.inputZero
      else M.blank)=if i=0 then texHierarchyOrdinaryBinaryInputAtMaterial M.blank M.inputZero M.inputOne bits z else M.blank
    by_cases onA : i=0
    · by_cases positive : 0≤z
      · cases seen : bits[z.toNat]? with
        | none=>simp [onA,positive,texHierarchyOrdinaryBinaryInputAtMaterial,seen]
        | some bit=>cases bit <;> simp [onA,positive,texHierarchyOrdinaryBinaryInputAtMaterial,seen]
      · simp [onA,positive,texHierarchyOrdinaryBinaryInputAtMaterial]
    · simp [onA]

/-- Select the actual first physical halt at no greater paid
clock than the attained verdict. Stability is derived from the
literal compiled halted rows; no termination is asserted without
the attained physical run. -/
theorem texHierarchyInternalizedTaggedBinaryFirstHaltMaterial {Q : Type} {u m k g a b : Nat}
    (physical : Q≃Fin u)
    (P : OriginalPaperPreWorkProgram 2 k Q (TexTwoTapeOriginalWord a b) (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k (Fin m) (Fin g)) (answer : Fin m→Option Bool)
    (inputA : Fin g→Fin a) (coldB : Fin b) (blank zero one : Fin g)
    (entry : Q) (virtual : Fin m) (bits : List Bool) (paid : Nat) (verdict : Bool):
    let M:=texHierarchyInternalizedTaggedBinaryRepresentativeMaterial physical P V answer inputA coldB blank zero one entry virtual
    M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) paid
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some verdict →
    ∃ t≤paid,
      (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
      M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some verdict:=by
  intro M reached
  let D:=texHierarchyTwoTapeDescriptionOrdinaryMaterial M
  have stable : ∀ (c : TexHierarchyOrdinaryConfigurationMaterial 2 _ _) v,M.answer c.state=some v →
      ∀ n,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) n c).state=some v:=by
    intro c v h n
    induction n generalizing c with
    | zero=>exact h
    | succ n ih=>
      let next:=texHierarchyOrdinaryStepMaterial M.table c
      have atNext : M.answer next.state=some v:=by
        change M.answer (M.table c.state (texHierarchyOrdinaryScanMaterial c)).state=some v
        have row:=texHierarchyInternalizedTaggedBinaryStableRowMaterial physical P V answer inputA coldB blank zero one entry virtual
          c.state (texHierarchyOrdinaryScanMaterial c) v h
        change (M.table c.state (texHierarchyOrdinaryScanMaterial c)).state=c.state at row
        rw [row]
        exact h
      change M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) n next).state=some v
      exact ih next atNext
  have attained : D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) paid
      (texHierarchyOrdinaryDeciderColdMaterial D bits)).state=some verdict:=by
    rw [show texHierarchyOrdinaryDeciderColdMaterial D bits=texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits from
      texHierarchyTwoTapeDescriptionOrdinaryColdMaterial M bits]
    exact reached
  obtain ⟨t,bound,first⟩:=texHierarchyOrdinaryFirstHaltFromVerdictMaterial D stable bits paid verdict attained
  refine ⟨t,bound,?_⟩
  change (∀ i<t,D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) i
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
      D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) t
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some verdict
  rw [←texHierarchyTwoTapeDescriptionOrdinaryColdMaterial M bits]
  exact first

end TwoTapes.Physical.Preparation
