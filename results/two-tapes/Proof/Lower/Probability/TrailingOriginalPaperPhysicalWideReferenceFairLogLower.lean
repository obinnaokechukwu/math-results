module

public import TrailingOriginalPaperPhysicalFairReferenceLogLower
public import TrailingOriginalPaperPhysicalWideProjectionCertificate

@[expose] public section

/-! Genuine arbitrary larger arity whole-reference lower cut, on the
same physical program, same protected padding and original support. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic
open FairPrefixMasks FairRationalCut

/-- The original wide p-work-tape machine needs the same deducted work
on one original hard word widened by literal stationary extra tapes.
There is one fixed word for all rational lower-cut tests. -/
theorem trailing_original_paper_physical_wide_reference_fair_deducted_log_lower
    {p extra β c : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (wide : OriginalPaperPreWorkProgram p ((p+1)+extra) Q Sym Γ) (encode : Bool → Γ)
    (distinct : encode false ≠ encode true) (virtualBlank : Γ)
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
              wide encode virtualBlank virtualBlank
              (originalPaperWidenStoreSchedule (extra := extra) source) initial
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
            wide encode virtualBlank
            (originalPaperWidenStoreSchedule (extra := extra) source) stream initial T 0 k))).lower t := by
  intro g S D H N b half unit q radius Population F C
  have lower := trailing_original_paper_physical_reference_fair_deducted_log_lower
    (originalPaperRestrictVirtualArity (κ := p+1) wide virtualBlank)
    encode distinct virtualBlank virtualBlank T advNum advDen numPos denPos enough
    initial zero reset pTwo blank controlCode symbolCode readControl readSymbol
    controlInverse symbolInverse (by
      intro _S _D _H _N _b _half _unit _q _radius _Population x _words _global _query source v j _m lo i s below
      let ordinal := trailingSelectedAbsoluteOrdinal lo _q (_m / 64) i
      have fromWide := correct x v j i s below
      have fromSameInput : ∀ bits : CutStream,
          (∃ L, originalPaperPhysicalRawReferenceReportABIEvent
            wide encode virtualBlank virtualBlank
            (originalPaperWidenStoreSchedule (extra := extra) source) initial ordinal L bits) →
          (∃ L, originalPaperPhysicalRawReferenceReportABIEvent
            (originalPaperRestrictVirtualArity (κ := p+1) wide virtualBlank)
            encode virtualBlank virtualBlank source initial ordinal L bits) := by
        intro bits hit
        obtain ⟨L, actual⟩ := hit
        exact ⟨L, original_paper_actual_wide_reference_certificate wide encode virtualBlank
          source initial ordinal L bits actual⟩
      exact (rationalMaskOuterCost_mono fromSameInput) s fromWide)
  obtain ⟨x, paid⟩ := lower
  refine ⟨x, ?_⟩
  intro words global source t below
  have same : (cutSeries (fun k => rationalMaskOuterCost
      (fun stream => ¬ OriginalPaperPhysicalWorkSuccess wide encode virtualBlank
        (originalPaperWidenStoreSchedule (extra := extra) source) stream initial T 0 k))) =
      (cutSeries (fun k => rationalMaskOuterCost
        (fun stream => ¬ OriginalPaperPhysicalWorkSuccess
          (originalPaperRestrictVirtualArity (κ := p+1) wide virtualBlank)
          encode virtualBlank source stream initial T 0 k))) :=
    congrArg cutSeries (funext fun k => rationalMaskOuterCost_congr (fun stream =>
      not_congr (original_paper_actual_wide_work_success_certificate wide encode virtualBlank
        source initial stream T 0 k)))
  rw [same]
  exact paid t below

end TwoTapes.TrailingInput
