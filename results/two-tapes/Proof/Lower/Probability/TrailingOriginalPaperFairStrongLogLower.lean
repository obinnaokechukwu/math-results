module

public import TrailingOriginalPaperLogParameters
public import TrailingOriginalGrossAccuracyRow
public import FixedGridRareArithmetic
public import OriginalDataLabelIndex
public import StagedOriginalSamplePopCore
public import TrailingOriginalSelectedWholeError
public import TrailingOriginalPaperFairRateArithmetic
public import TrailingSerialPureFairCorrectLimit
public import TrailingSerialPureFairTailExpectation

import TrailingOriginalCanonicalExpectedFromFairInput

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic
open FairPrefixMasks FairRationalCut

/-- Paper-scale expected-work lower cut for one fixed original hard
word, on the original trailing-store model. The only input promise
about accuracy/work is whole-reply correctness on the canonical
support at a fixed positive rational advantage. No supplied finite
cap or uniform mean upper, and no post-move tape-port reduction, are
assumed or concluded. The expected work here is the exact original
fair timeout-tail cut. -/
theorem trailing_original_paper_fair_strong_log_lower_of_positive_advantage
    {p β c : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (T advNum advDen : Nat) (numPos : 0 < advNum) (denPos : 0 < advDen)
    (enough : originalTrailingTwoModeTCutoff p β c (originalPaperConfidenceExponent advDen) ≤ T)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (reset : (trailingInitial (Cmd := StoreTuple (p + 1)) initial).work.header.nextCoin = 0)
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
          let truth := sourceTrueSelectedTuple q (m / 64) query N lo (fun i => List.ofFn (words i))
          ∀ (i : Fin (m / 64)) (s : Rat), s < mkRat (advDen + 2 * advNum : Nat) (2 * advDen) →
            (rationalMaskOuterCost (fun bits => ∃ L, pureSerialObservedCorrectEvent M
              ⟨source, trailingSelectedAbsoluteOrdinal lo q (m / 64) i,
                trailingInitial initial, truth i⟩ L bits)).lower s) :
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
      ∀ t : Rat, t < mkRat (T * (T.log2 + 1) : Nat) (F * C) →
        (cutSeries (fun k => rationalMaskOuterCost
          (pureSerialTimeoutEvent M source T 0 (trailingInitial initial) k))).lower t := by
  intro g S D H N b half unit q radius Population F C
  let DE := ceilBinaryLog S
  let le := lowerLeafExponent S p
  let a := b / 4
  let G : Nat := 2 ^ g
  let factor := 2 * (G - 1)
  let W := H * (N / 2)
  let K := factor * W + 1
  let data (x : Fin (Fintype.card Population)) := originalIndexedData (p + 1) half radius H N x
  let global (x : Fin (Fintype.card Population)) :=
    samplePopTable unit (originalIndexedLabels (p + 1) half radius H N x)
  let query (x : Fin (Fintype.card Population)) := sourceLeafCommand (global x) N (4 * q)
  let source (x : Fin (Fintype.card Population)) := paperBinaryStoreCommands N T (data x) (query x)
  let start := trailingInitial (Cmd := StoreTuple (p + 1)) initial
  let Cost (x : Fin (Fintype.card Population)) :=
    cutSeries (fun k => rationalMaskOuterCost (pureSerialTimeoutEvent M (source x) T 0 start k))
  have hg : 3 ≤ g := Nat.le_add_left 3 advDen
  have pPos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) pTwo
  obtain ⟨unitPos, hb, group, canonical, swing, large, extent, dyadicRoof, arityRoof,
      fits, leafSize, leafDiv, queryWidth, covered, hH, granular, leafHalf, halfEnough,
      etaScale, etaCut, listCut, Fpos, Cpos, logPaid⟩ :=
    trailing_original_paper_log_parameters p β c g T enough hg
  have ratio : mkRat (T * (T.log2 + 1) : Nat) (F * C) ≤ mkRat W C := by
    apply original_paper_mkRat_le_of_cross _ _ _ _ (Nat.mul_pos Fpos Cpos) Cpos
    calc
      (T * (T.log2 + 1)) * C ≤ (F * W) * C := Nat.mul_le_mul_right C logPaid
      _ = (F * C) * W := by ac_rfl
  have cutRatio : mkRat (T * (T.log2 + 1) : Nat) (F * C) ≤ (W : Rat) :=
    Rat.le_trans ratio (original_paper_mkRat_le_weight W C Cpos)
  by_cases allUpper : ∀ x : Fin (Fintype.card Population),
      Cost x ≤ ofRat (W : Rat) Rat.natCast_nonneg
  · have hK : 0 < K := Nat.zero_lt_succ _
    have threshold : (2 * (2 ^ g - 1)) * W ≤ K := Nat.le_succ _
    have tests (x : Fin (Fintype.card Population)) (v : Parent (2 * half) H) (j : Fin (2 * half)) :
        let m := childWidth (2 * half) H (4 * q) v.1
        let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
        let truth := sourceTrueSelectedTuple q (m / 64) (query x) N lo (fun i => List.ofFn (data x i))
        ∀ (i : Fin (m / 64)) (num den : Nat), 0 < den →
          num * (2 * G) < (G + 2) * den →
          (rationalMaskOuterCost (fun bits => ∃ L, pureSerialObservedCorrectEvent M
            ⟨source x, trailingSelectedAbsoluteOrdinal lo q (m / 64) i, start, truth i⟩ L bits)).lower
              (mkRat num den) := by
      intro m lo truth i num den denPositive below
      exact correct x v j i (mkRat num den)
        (original_paper_test_below_advantage advNum advDen num den numPos denPos denPositive below)
    obtain ⟨x, paid⟩ := trailing_original_canonical_expected_work_from_fair_input
      (half := half) (a := a) (H := H) (β := β) (c := c) (DE := DE) (le := le) (S := S)
      M T K unit g W initial zero reset pPos unitPos hb group canonical swing large extent
      dyadicRoof arityRoof fits leafSize leafDiv queryWidth covered hg hH granular leafHalf halfEnough
      etaScale etaCut listCut hK threshold blank controlCode symbolCode readControl readSymbol
      controlInverse symbolInverse tests allUpper
    have paidForInput : ∀ t : Rat, t < mkRat W C → (Cost x).lower t := paid
    refine ⟨x, ?_⟩
    intro _words _global _source t lower
    have smaller : t < mkRat W C :=
      Rat.not_le.mp (fun denied => (Rat.not_le.mpr lower) (Rat.le_trans ratio denied))
    exact paidForInput t smaller
  · obtain ⟨x, beyond⟩ := Classical.not_forall.mp allUpper
    refine ⟨x, ?_⟩
    intro _words _global _source t lower
    have smaller : t < (W : Rat) :=
      Rat.not_le.mp (fun denied => (Rat.not_le.mpr lower) (Rat.le_trans cutRatio denied))
    exact original_paper_lower_below_of_not_cut_upper (Cost x) W beyond t smaller

end TwoTapes.TrailingInput
