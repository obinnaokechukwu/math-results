module
public import WindowTexOriginalHierarchySelectedFeedbackColdReferenceMaterial
public import WindowTexOriginalHierarchyInternalizedTaggedBinaryFirstHaltMaterial
public import WindowTexOriginalHierarchyMeasuredFiniteInputHaltMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The real finite online reply cut, when attained at the ordinary
source's first virtual halt, gives a genuine first halt of one
fixed ordinary two-tape machine on the same original binary input.
No extra physical transition is charged for tags, finite control
feedback, or recoding. The only physical existence premise is the
actual measured online cut from the same literal cold start. -/
theorem texHierarchySelectedMeasuredOnlineCutFirstHaltMaterial {q u v a b k g m w : Nat}
    (physical : TexUnitSplitControl q u v k g≃Fin w)
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (V : TexHierarchyOrdinaryTableMaterial k (Fin m) (Fin g)) (answer : Fin m→Option Bool)
    (initial : TexHierarchyOrdinaryConfigurationMaterial k (Fin m) (Fin g)) (startV : Fin m)
    (initialState : initial.state=startV)
    (inputA : Fin g→Fin a) (coldB : Fin b) (blank zero one : Fin g)
    (mode : Fin q) (virt : Fin v) (bits : List Bool) (coins : CoinTable)
    (T paid : Nat) (verdict : Bool)
    (mid : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (logicalMid : TexActualVirtualRecordMaterial k g) (past : List (Fin k→Fin g))
    (noCoin : ∀ q xs,P.asks q xs=false)
    (haltBefore : ∀ j<T,answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) j initial).state=none)
    (haltAt : answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial V) T initial).state=some verdict)
    (cursor : mid.cursor=T) (endControl : TexUnitSplitControl q u v k g)
    (endMode : mid.work.header.control=.inputReady endControl):
    let c : Configuration q a b:=
      ⟨mode,fun z=>inputA (texHierarchyOrdinaryBinaryInputAtMaterial blank zero one bits z),fun _=>coldB,0,0⟩
    let start:=texActualNonrootPhysicalWrap (u:=u) c virt 0 0 0
      (none : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    let commands:=texHierarchyOrdinaryFiniteCommandsMaterial V initial T
    let short:=texActualFiniteCommandSourceMaterial commands
    runTrailingToReply (originalPaperPreDriver P) short coins (T+1) paid start=some (mid,rows) →
    texActualVirtualRun short T 0 (texHierarchyOrdinaryVirtualRecordMaterial initial)=some (logicalMid,past) →
    rows.filterMap TrailingReport.reply=past++[texActualVirtualPreReport logicalMid] →
    (∀ row∈rows,∀ seen,row.consulted=some seen→seen.position<T) →
    let M:=texHierarchyInternalizedTaggedBinaryRepresentativeMaterial physical P V answer inputA coldB blank zero one
      (.inl (mode,virt)) startV
    ∃ t≤rows.length,
      (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
      M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some verdict :=by
  intro c start commands short cut virtual written consults M
  let fallback : TexTwoTapeOriginalWord a b:=.inr coldB
  obtain ⟨final,actual,halted,_heads,_tape⟩:=
    texHierarchyMeasuredFiniteInputHaltMaterial P V answer initial fallback coins T paid verdict start mid rows
      logicalMid past noCoin haltBefore haltAt rfl rfl cursor endControl endMode cut virtual written consults
  let decode:=texHierarchyTwoTapeInputTagDecodeMaterial inputA coldB blank zero one
  let tagged : TexHierarchyOrdinaryConfigurationMaterial 2
      (TexHierarchyInternalizedControlMaterial (TexUnitSplitControl q u v k g) (Fin m) k g)
      (TexHierarchyOrdinaryTaggedInputAlphabetMaterial (TexTwoTapeOriginalWord a b)):=
    ⟨.working (.inl (mode,virt)) startV,fun _=>0,texHierarchyOrdinaryPhysicalInputTagsMaterial bits⟩
  have cold : texHierarchyOrdinaryInputTagConfigurationMaterial decode tagged=
      texHierarchyInternalizedConfigurationMaterial V answer initial fallback start:=by
    have same : tagged=⟨.working (.inl (mode,virt)) initial.state,fun _=>0,texHierarchyOrdinaryPhysicalInputTagsMaterial bits⟩:=by
      exact congrArg (fun h : Fin m=> (⟨.working (.inl (mode,virt)) h,fun _=>0,texHierarchyOrdinaryPhysicalInputTagsMaterial bits⟩:
        TexHierarchyOrdinaryConfigurationMaterial 2 (TexHierarchyInternalizedControlMaterial (TexUnitSplitControl q u v k g) (Fin m) k g)
          (TexHierarchyOrdinaryTaggedInputAlphabetMaterial (TexTwoTapeOriginalWord a b)))) initialState.symm
    exact (congrArg (texHierarchyOrdinaryInputTagConfigurationMaterial decode) same).trans
      (texHierarchySelectedFeedbackColdDecodeMaterial (u:=u) V answer initial fallback inputA coldB blank zero one mode virt bits)
  have atHalt : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyInternalizedTableMaterial P V answer))
      rows.length (texHierarchyOrdinaryInputTagConfigurationMaterial decode tagged)).state=.halted verdict:=by
    rw [cold,actual]
    exact halted
  have reached:=texHierarchyInternalizedTaggedBinaryReachedMaterial physical P V answer inputA coldB blank zero one
    (.inl (mode,virt)) startV bits rows.length verdict atHalt
  exact texHierarchyInternalizedTaggedBinaryFirstHaltMaterial physical P V answer inputA coldB blank zero one
    (.inl (mode,virt)) startV bits rows.length verdict reached

end TwoTapes.Physical.Preparation
