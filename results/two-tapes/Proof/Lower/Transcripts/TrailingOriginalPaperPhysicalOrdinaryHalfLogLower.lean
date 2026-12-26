module

public import TrailingOriginalPaperPhysicalArbitraryArityHalfLogLower
public import TrailingOriginalPaperPhysicalOrdinaryChronology

@[expose] public section

/-! Original ordinary pre-move physical lower cut for arbitrary virtual
arity. The fixed original padded source and designated report remain
on the same genuinely chronological execution. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic
open FairPrefixMasks FairRationalCut

/-- For the actual ordinary pre-move machine started at its original
blank physical origin, a positive advantage on the literal whole
reference report yields the original strict half-logarithmic physical
work lower cut on one fixed original hard word. -/
theorem trailing_original_paper_physical_ordinary_half_log_lower
    {p arity β c : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (more : p < arity)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (encode : Bool → Γ)
    (distinct : encode false ≠ encode true) (virtualBlank : Γ)
    (T advNum advDen : Nat) (numPos : 0 < advNum) (denPos : 0 < advDen)
    (enough : originalTrailingTwoModeTCutoff p β ((c+2)+2*(p+1))
      (originalPaperConfidenceExponent advDen) ≤ T)
    (large :
      let A := (32 * (2 * p + 4)) *
        originalStoreCappedLedgerCoefficient p β (originalPaperConfidenceExponent advDen)
      2 ^ (2 ^ max 4 (2 * A)) ≤ T)
    (pTwo : 2 ≤ p) (initialState : Q) (physicalBlank : Sym)
    (controlCode : OriginalPaperOrdinaryHeldControl arity Q Γ → BitVec c)
    (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option (OriginalPaperOrdinaryHeldControl arity Q Γ))
    (readSymbol : BitVec β → Option Sym)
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
            (rationalMaskOuterCost (fun bits => ∃ L, OriginalPaperOrdinaryRawReferenceEvent
              M encode virtualBlank (originalPaperPadToArity (arity := arity) source)
              (originalPaperOrdinaryBlank (p := p) initialState physicalBlank)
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
    let C := originalStoreCappedLedgerCoefficient p β g
    let A := (32 * (2 * p + 4)) * C
    ∃ x : Fin (Fintype.card Population),
      let words := originalIndexedData (p + 1) half radius H N x
      let global := samplePopTable unit (originalIndexedLabels (p + 1) half radius H N x)
      let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
      ∀ t : Rat, t < mkRat (T * (T.log2 + 1) : Nat) (2 * (A * (T.log2).log2)) →
        (cutSeries (fun k => rationalMaskOuterCost
          (fun stream => ¬ OriginalPaperOrdinaryPhysicalWorkSuccess
            M encode virtualBlank (originalPaperPadToArity (arity := arity) source) stream
            (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) T 0 k))).lower t := by
  intro g S D H N b half unit q radius Population C A
  let start := originalPaperOrdinaryBlank (p := p) initialState physicalBlank
  let lift := originalPaperOrdinaryHold (κ := arity) (Γ := Γ) none start
  have ordinalZero : lift.header.ordinal = 0 := rfl
  have coinZero : lift.header.nextCoin = 0 := rfl
  have lower := trailing_original_paper_physical_arbitrary_arity_half_log_lower more
    (originalPaperOrdinaryPreProgram M) encode distinct virtualBlank T advNum advDen
    numPos denPos enough large lift ordinalZero coinZero pTwo physicalBlank
    controlCode symbolCode readControl readSymbol controlInverse symbolInverse (by
      intro _S _D _H _N _b _half _unit _q _radius _Population x _words _global _query source v j _m lo i s below
      let word := originalPaperPadToArity (arity := arity) source
      let d := trailingSelectedAbsoluteOrdinal lo _q (_m / 64) i
      have ordinary := correct x v j i s below
      have transfer : ∀ bits : CutStream,
          (∃ L, OriginalPaperOrdinaryRawReferenceEvent M encode virtualBlank word start d L bits) →
          (∃ L, originalPaperPhysicalRawReferenceReportABIEvent
            (originalPaperOrdinaryPreProgram M) encode virtualBlank virtualBlank word lift d L bits) := by
        intro bits hit
        obtain ⟨L, recorded⟩ := hit
        exact ⟨L, (original_paper_ordinary_raw_reference_iff_normalized
          M encode virtualBlank word start d L bits).mp recorded⟩
      exact (rationalMaskOuterCost_mono transfer) s ordinary)
  obtain ⟨x, paid⟩ := lower
  refine ⟨x, ?_⟩
  intro words global source t under
  let word := originalPaperPadToArity (arity := arity) source
  have transport :
      cutSeries (fun k => rationalMaskOuterCost (fun stream =>
        ¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank word stream start T 0 k)) =
      cutSeries (fun k => rationalMaskOuterCost (fun stream =>
        ¬ OriginalPaperPhysicalWorkSuccess (originalPaperOrdinaryPreProgram M)
          encode virtualBlank word stream lift T 0 k)) :=
    congrArg cutSeries (funext fun k =>
      rationalMaskOuterCost_congr (fun stream => not_congr
        (original_paper_ordinary_work_success_iff_normalized M encode virtualBlank
          word stream start T 0 k)))
  rw [transport]
  exact paid t under

end TwoTapes.TrailingInput
