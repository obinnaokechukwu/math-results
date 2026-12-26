module
public import WindowTexOriginalHierarchyInternalizedFiniteControlMaterial
public import WindowTexOriginalHierarchyOrdinaryFiniteMachineRecodeMaterial
public import WindowTexOriginalHierarchyPhysicalCanonicalColdRigRunMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The once-chosen finite ordinary two-tape description uses the
actual internalized simulator table, with the actual cold/live
alphabet interpretation. Neither the input word nor a simulated
time horizon is an argument of this machine selection. -/
def texHierarchyInternalizedTaggedBinaryRepresentativeMaterial {Q : Type} {u m k g a b : Nat}
    (physical : Q≃Fin u)
    (P : OriginalPaperPreWorkProgram 2 k Q (TexTwoTapeOriginalWord a b) (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k (Fin m) (Fin g)) (answer : Fin m→Option Bool)
    (inputA : Fin g→Fin a) (coldB : Fin b) (blank zero one : Fin g)
    (entry : Q) (virtual : Fin m):
    TexHierarchyTwoTapeMachineMaterial (texHierarchyInternalizedControlWidthMaterial u m k g) (3+(a+b)):=
  let control:=texHierarchyInternalizedControlFinEquivMaterial physical m k g
  let words:=texHierarchyOrdinaryInputTagFinEquivMaterial (texActualSelectedFixedTapeWordFinEquivMaterial a b)
  let decode:=texHierarchyTwoTapeInputTagDecodeMaterial inputA coldB blank zero one
  let T:=texHierarchyOrdinaryInputTagTableMaterial (texHierarchyInternalizedTableMaterial P V answer) decode
  texHierarchyOrdinaryTaggedBinaryMachineMaterial control words T texHierarchyInternalizedAnswerMaterial (.working entry virtual)

/-- The ordinary physical input alphabet and literal finite recoding
do not add any paid instruction: a genuinely attained decoded
internalized verdict is a verdict of the above fixed ordinary
two-tape description on the identical original binary word. -/
theorem texHierarchyInternalizedTaggedBinaryReachedMaterial {Q : Type} {u m k g a b : Nat}
    (physical : Q≃Fin u)
    (P : OriginalPaperPreWorkProgram 2 k Q (TexTwoTapeOriginalWord a b) (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k (Fin m) (Fin g)) (answer : Fin m→Option Bool)
    (inputA : Fin g→Fin a) (coldB : Fin b) (blank zero one : Fin g)
    (entry : Q) (virtual : Fin m) (bits : List Bool) (paid : Nat) (verdict : Bool):
    let decode:=texHierarchyTwoTapeInputTagDecodeMaterial inputA coldB blank zero one
    let c : TexHierarchyOrdinaryConfigurationMaterial 2 (TexHierarchyInternalizedControlMaterial Q (Fin m) k g)
      (TexHierarchyOrdinaryTaggedInputAlphabetMaterial (TexTwoTapeOriginalWord a b)):=
      ⟨.working entry virtual,fun _=>0,texHierarchyOrdinaryPhysicalInputTagsMaterial bits⟩
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyInternalizedTableMaterial P V answer))
      paid (texHierarchyOrdinaryInputTagConfigurationMaterial decode c)).state=.halted verdict →
    let M:=texHierarchyInternalizedTaggedBinaryRepresentativeMaterial physical P V answer inputA coldB blank zero one entry virtual
    M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) paid
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some verdict :=by
  intro decode c reached M
  let control:=texHierarchyInternalizedControlFinEquivMaterial physical m k g
  let words:=texHierarchyOrdinaryInputTagFinEquivMaterial (texActualSelectedFixedTapeWordFinEquivMaterial a b)
  let raw:=texHierarchyInternalizedTableMaterial P V answer
  let T:=texHierarchyOrdinaryInputTagTableMaterial raw decode
  have cold : texHierarchyOrdinaryRecodeConfigurationMaterial control words c=
      texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits:=
    texHierarchyOrdinaryTaggedBinaryStartMaterial control words T texHierarchyInternalizedAnswerMaterial
      (.working entry virtual) bits
  have same : texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) paid
      (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)=
      texHierarchyOrdinaryRecodeConfigurationMaterial control words
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid c):=by
    rw [←cold]
    exact texHierarchyOrdinaryRecodeRunMaterial control words T paid c
  have tag:=texHierarchyOrdinaryInputTagRunMaterial raw decode (fun _ _=>rfl) paid c
  have state : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid c).state=.halted verdict:=
    (congrArg (fun x=>x.state) tag).trans reached
  rw [same]
  change texHierarchyInternalizedAnswerMaterial (control.symm (control
    (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paid c).state))=some verdict
  rw [control.symm_apply_apply,state]
  rfl

/-- Each actual encoded halted row keeps the very same numeric
control, regardless of the scanned physical words. The first-halt
time can therefore be selected from a bounded reached verdict
without changing that verdict. -/
theorem texHierarchyInternalizedTaggedBinaryStableRowMaterial {Q : Type} {u m k g a b : Nat}
    (physical : Q≃Fin u)
    (P : OriginalPaperPreWorkProgram 2 k Q (TexTwoTapeOriginalWord a b) (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k (Fin m) (Fin g)) (answer : Fin m→Option Bool)
    (inputA : Fin g→Fin a) (coldB : Fin b) (blank zero one : Fin g)
    (entry : Q) (virtual : Fin m):
    let M:=texHierarchyInternalizedTaggedBinaryRepresentativeMaterial physical P V answer inputA coldB blank zero one entry virtual
    ∀ q xs verdict,M.answer q=some verdict → (M.table q xs).state=q :=by
  intro M q xs verdict halted
  let control:=texHierarchyInternalizedControlFinEquivMaterial physical m k g
  let words:=texHierarchyOrdinaryInputTagFinEquivMaterial (texActualSelectedFixedTapeWordFinEquivMaterial a b)
  let decode:=texHierarchyTwoTapeInputTagDecodeMaterial inputA coldB blank zero one
  let raw:=texHierarchyInternalizedTableMaterial P V answer
  change texHierarchyInternalizedAnswerMaterial (control.symm q)=some verdict at halted
  change control
    (raw (control.symm q) (fun i=>decode i (words.symm (xs i)))).state=q
  cases state : control.symm q with
  | working p v=>rw [state] at halted;change (none:Option Bool)=some verdict at halted;cases halted
  | accepting p v cmd=>rw [state] at halted;change (none:Option Bool)=some verdict at halted;cases halted
  | halted b=>
    change control (.halted b)=q
    rw [←state,control.apply_symm_apply]

end TwoTapes.Physical.Preparation
