module

public import TrailingOriginalPaperPhysicalFairDeductedLogLower
public import TrailingOriginalPaperPhysicalPortReferenceCertificate

@[expose] public section

/-! The normalized external pre-port lower cut, with the success
premise stated entirely as agreement with one genuine whole virtual
tape report. The original finite-population and cost clocks are unchanged. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic
open FairPrefixMasks FairRationalCut

/-- An actual normalized pre-report program with a fixed positive
whole-report advantage on the original hard support has a fixed
original hard word with the deducted physical work lower cut. -/
theorem trailing_original_paper_physical_reference_fair_deducted_log_lower
    {p β c : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p (p+1) Q Sym Γ) (encode : Bool → Γ)
    (distinct : encode false ≠ encode true) (dummy virtualBlank : Γ)
    (T advNum advDen : Nat) (numPos : 0 < advNum) (denPos : 0 < advDen)
    (enough : originalTrailingTwoModeTCutoff p β ((c+2)+2*(p+1))
      (originalPaperConfidenceExponent advDen) ≤ T)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (reset : initial.header.nextCoin = 0)
    (pTwo : 2 ≤ p)
    (blank : Sym) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (correct :
      let S := horizonS T
      let D := 2 ^ ceilBinaryLog S
      let H := lowerDepth S p
      let N := 2 ^ S
      let b := branching p D
      let half := b / 2
      let unit := (2 ^ lowerLeafExponent S p) / (4 * b)
      let q := (2 * half) * unit
      let radius := labelRadius p D
      let Population := OriginalDataLabelPopulation (p + 1) half radius H N
      ∀ x : Fin (Fintype.card Population),
        let words := originalIndexedData (p + 1) half radius H N x
        let global := samplePopTable unit (originalIndexedLabels (p + 1) half radius H N x)
        let query := sourceLeafCommand global N (4 * q)
        let source := paperBinaryStoreCommands N T words query
        ∀ (v : Parent (2 * half) H) (j : Fin (2 * half)),
          let m := childWidth (2 * half) H (4 * q) v.1
          let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
          ∀ (i : Fin (m / 64)) (s : Rat), s < mkRat (advDen + 2 * advNum : Nat) (2 * advDen) →
            (rationalMaskOuterCost (fun bits => ∃ L, originalPaperPhysicalRawReferenceReportABIEvent
              program encode dummy virtualBlank source initial
              (trailingSelectedAbsoluteOrdinal lo q (m / 64) i) L bits)).lower s) :
    let g := originalPaperConfidenceExponent advDen
    let S := horizonS T
    let D := 2 ^ ceilBinaryLog S
    let H := lowerDepth S p
    let N := 2 ^ S
    let b := branching p D
    let half := b / 2
    let unit := (2 ^ lowerLeafExponent S p) / (4 * b)
    let q := (2 * half) * unit
    let radius := labelRadius p D
    let Population := OriginalDataLabelPopulation (p + 1) half radius H N
    let F := (32 * (2 * p + 4)) * (T.log2).log2
    let C := originalStoreCappedLedgerCoefficient p β g
    ∃ x : Fin (Fintype.card Population),
      let words := originalIndexedData (p + 1) half radius H N x
      let global := samplePopTable unit (originalIndexedLabels (p + 1) half radius H N x)
      let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
      ∀ t : Rat, t + (T : Rat) < mkRat (T * (T.log2 + 1) : Nat) (F * C) →
        (cutSeries (fun k => rationalMaskOuterCost
          (fun stream => ¬ OriginalPaperPhysicalWorkSuccess
            program encode dummy source stream initial T 0 k))).lower t := by
  refine trailing_original_paper_physical_fair_deducted_log_lower program encode dummy
    T advNum advDen numPos denPos enough initial zero reset pTwo blank controlCode symbolCode
    readControl readSymbol controlInverse symbolInverse ?_
  intro S D H N b half unit q radius Population x words global query source v j m lo truth k t below
  have confidence : 3 ≤ originalPaperConfidenceExponent advDen := Nat.le_add_left 3 advDen
  obtain ⟨unitPos, hb, _, _, swing, _, _, _, _, _, _, leafDiv, queryWidth, timeFits, _⟩ :=
    trailing_original_paper_log_parameters p β ((c+2)+2*(p+1))
      (originalPaperConfidenceExponent advDen) T enough confidence
  let d := trailingSelectedAbsoluteOrdinal lo q (m / 64) k
  have fromRaw := correct x v j k t below
  have sameActualCut : ∀ bits : CutStream,
      (∃ L, originalPaperPhysicalRawReferenceReportABIEvent program encode dummy virtualBlank
        source initial d L bits) →
      (∃ L, originalPaperPhysicalRawObservedCorrectEvent program encode dummy
        source initial d L (truth k) bits) := by
    intro bits hit
    obtain ⟨L, actual⟩ := hit
    refine ⟨L, ?_⟩
    exact original_paper_canonical_reference_report_abi_implies_selected_correct program
      encode distinct dummy virtualBlank initial bits L T unit unitPos hb swing leafDiv queryWidth
      timeFits (originalIndexedLabels (p+1) half radius H N x) words v j k actual
  exact (rationalMaskOuterCost_mono sameActualCut) t fromRaw

end TwoTapes.TrailingInput
