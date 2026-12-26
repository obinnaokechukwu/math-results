module

public import TrailingOriginalPaperPhysicalOrdinaryFiniteWordSupport

@[expose] public section

/-! On the unchanged original ordinary word, one simultaneous
pre-report success event gives every canonical raw reference report
at the same cap and on the same stream. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder

theorem original_paper_ordinary_fixed_whole_word_raw
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p κ Q Sym Γ) (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (T : Nat)
    (supplied : ∀ i, i < T → (source i).isSome = true) :
    ∃ word : Fin (T+1) → OriginalPaperParallelAction κ Γ,
      (word ⟨T,Nat.lt_succ_self T⟩ = fun _ => (blank,.stay)) ∧
      (∀ i, i < T → originalPaperCompiledPreSource encode blank source i =
        originalPaperScheduleOfFiniteActionWord word i) ∧
      ∀ (L : Nat) (bits : Nat → Bool),
        (∀ r : Fin (T+1), OriginalPaperOrdinaryPreReportEvent M blank
          (originalPaperScheduleOfFiniteActionWord word) initial r.val L bits) →
        ∀ d, d < T →
          originalPaperPhysicalRawReferenceReportABIEvent
            (originalPaperOrdinaryPreProgram M) encode blank blank source
            (originalPaperOrdinaryHold none initial) d L bits := by
  obtain ⟨word,dummy,same,preReport⟩ :=
    original_paper_ordinary_fixed_finite_word_support M encode blank source initial zero T supplied
  refine ⟨word,dummy,same,?_⟩
  intro L bits whole d hd
  have hCorrect : OriginalPaperOrdinaryPreReportEvent M blank
      (originalPaperScheduleOfFiniteActionWord word) initial (d+1) L bits :=
    whole ⟨d+1,Nat.succ_lt_succ hd⟩
  have raw := (preReport d hd L bits).mpr hCorrect
  exact (original_paper_ordinary_raw_reference_iff_normalized
    M encode blank source initial d L bits).mp raw

end TwoTapes.TrailingInput
