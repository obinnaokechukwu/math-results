module

public import TrailingOriginalPaperPhysicalOrdinaryFiniteWordSupport
public import FairRationalCutMaskCoverExact
public import FairRationalCutOuterSubadditivity

@[expose] public section

/-! Transfer only the two literal ordinary fair cuts. The physical
prefix uses T supplied commands and the finite word has T+1 actions,
with its unread final stationary dummy. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder FairPrefixMasks FairRationalCut

/-- Universal accuracy on actual ordinary finite input words supplies
the original selected raw report at d<T, on the same bits and cap. -/
theorem original_paper_ordinary_raw_report_cut_of_finite_words
    {p arity : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (encode : Bool → Γ)
    (virtualBlank : Γ) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (T : Nat)
    (source : CommandSchedule (StoreTuple arity))
    (supplied : ∀ i, i < T → (source i).isSome = true)
    (threshold : Rat)
    (correctEveryWord :
      ∀ (word : Fin (T+1) → OriginalPaperParallelAction arity Γ)
        (r : Fin (T+1)) (s : Rat), s < threshold →
          (rationalMaskOuterCost (fun bits => ∃ L,
            OriginalPaperOrdinaryPreReportEvent M virtualBlank
              (originalPaperScheduleOfFiniteActionWord word) initial r.val L bits)).lower s)
    (d : Nat) (inside : d < T) (s : Rat) (below : s < threshold) :
    (rationalMaskOuterCost (fun bits => ∃ L,
      OriginalPaperOrdinaryRawReferenceEvent M encode virtualBlank source
        initial d L bits)).lower s := by
  obtain ⟨word, _dummy, _same, report⟩ := original_paper_ordinary_fixed_finite_word_support
    M encode virtualBlank source initial zero T supplied
  let r : Fin (T+1) := ⟨d+1, Nat.succ_lt_succ inside⟩
  have pass : ∀ bits : CutStream,
      (∃ L, OriginalPaperOrdinaryPreReportEvent M virtualBlank
        (originalPaperScheduleOfFiniteActionWord word) initial r.val L bits) →
      (∃ L, OriginalPaperOrdinaryRawReferenceEvent M encode virtualBlank
        source initial d L bits) := by
    intro bits hit
    obtain ⟨L, accepted⟩ := hit
    exact ⟨L, (report d inside L bits).mpr accepted⟩
  exact (rationalMaskOuterCost_mono pass) s (correctEveryWord word r s below)

/-- The same fixed finite word transfers the exact work cut for all
threshold tests. Both events use the same original initial state and
coin stream, and compare T compiled actions to T+1 ordinary reports. -/
theorem original_paper_ordinary_finite_word_work_cut_of_supplied_prefix
    {p arity : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (encode : Bool → Γ)
    (virtualBlank : Γ) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (T : Nat) (positive : 0 < T)
    (source : CommandSchedule (StoreTuple arity))
    (supplied : ∀ i, i < T → (source i).isSome = true)
    (threshold : Rat)
    (paid : ∀ t : Rat, t < threshold →
      (cutSeries (fun k => rationalMaskOuterCost (fun bits =>
        ¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank
          source bits initial T 0 k))).lower t) :
    ∃ word : Fin (T+1) → OriginalPaperParallelAction arity Γ,
      (word ⟨T, Nat.lt_succ_self T⟩ = fun _ => (virtualBlank,.stay)) ∧
      ∀ t : Rat, t < threshold →
        (cutSeries (fun k => rationalMaskOuterCost (fun bits =>
          ¬ OriginalPaperOrdinaryActionWorkSuccess M
            (originalPaperScheduleOfFiniteActionWord word) bits initial (T+1) 0 k))).lower t := by
  obtain ⟨word, dummy, prefixEq, _report⟩ := original_paper_ordinary_fixed_finite_word_support
    M encode virtualBlank source initial zero T supplied
  refine ⟨word,dummy,?_⟩
  intro t below
  have same : ∀ k (bits : CutStream),
      (¬ OriginalPaperOrdinaryActionWorkSuccess M (originalPaperScheduleOfFiniteActionWord word)
        bits initial (T+1) 0 k) ↔
      (¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank source bits initial T 0 k) :=
    fun k bits => not_congr ((original_paper_ordinary_action_work_iff_compiled_prefix
      M encode virtualBlank source (originalPaperScheduleOfFiniteActionWord word)
      initial zero T 0 k positive bits prefixEq).symm)
  have equal :
      cutSeries (fun k => rationalMaskOuterCost (fun bits =>
        ¬ OriginalPaperOrdinaryActionWorkSuccess M (originalPaperScheduleOfFiniteActionWord word)
          bits initial (T+1) 0 k)) =
      cutSeries (fun k => rationalMaskOuterCost (fun bits =>
        ¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank source bits initial T 0 k)) :=
    congrArg cutSeries (funext fun k =>
      congrArg rationalMaskOuterCost (funext fun bits => propext (same k bits)))
  rw [equal]
  exact paid t below

end TwoTapes.TrailingInput
