module

public import FixedGridRareArithmetic
public import OriginalDataLabelIndex
public import StagedOriginalSamplePopCore
public import TrailingOriginalGrossAccuracyRow
public import TrailingOriginalSelectedWholeError
public import TrailingOriginalLateUniformAdviceReserve
public import ReciprocalSourceScaleSet
public import TrailingSerialPureFairCorrectLimit
public import TrailingSerialPureFairTailExpectation
public import FairRationalCutOuterSubadditivity

import TrailingCanonicalFairLiteralRowAssembly
import TrailingCanonicalFairFiniteWork
import TrailingCanonicalFairDebitSelection

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList
open TwoTapes.FixedGridRareArithmetic
open FairPrefixMasks FairRationalCut

/-- Same physical canonical population and literal source encoding as
the already checked gross/rare product. Eventual correct-reply and
fair-tail mean promises discharge its real finite marginal premises;
the result selects one fixed original input, not a varying cap input. -/
theorem trailing_original_canonical_expected_work_from_fair_input
    {p half a H β c DE le S : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (T K unit g mean : Nat) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0)
    (reset : (trailingInitial (Cmd := StoreTuple (p + 1)) initial).work.header.nextCoin = 0) (hP : 0 < p) (unitPos : 0 < unit)
    (hb : 0 < 2 * half) (group : 2 * half = 4 * a)
    (canonical : 2 * half = branching p (2 ^ DE))
    (swing : H * labelRadius p (2 ^ DE) ≤ 2 * half)
    (large : originalLateAdviceThreshold p (p + 1) c (512 * (2 ^ g) ^ 2) ≤ S)
    (extent : T < 4 * (2 ^ S)) (dyadicRoof : 2 ^ DE ≤ 2 * S)
    (arityRoof : 2 ^ DE ≤ 2 * half) (fits : S ≤ 2 ^ DE)
    (leafSize : 4 * ((2 * half) * unit) = 2 ^ le)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = 2 ^ S)
    (covered : 2 ^ S + 2 ^ S ≤ T)
    (hg : 3 ≤ g) (hH : H ≤ S) (hGranular : 7 + 2 * g ≤ le)
    (hLeaf : S / 2 ≤ le) (hHalf : 4 ≤ S / 2)
    (hEtaScale : 3 * (512 * (2 ^ g) ^ 2) ≤ S / 2)
    (hEtaCut : 6 * (2 * actualReciprocalRareDenominator g) * (p + 1) ≤ S / 2)
    (hListCut : (4 * actualReciprocalRareDenominator g) *
      fixedGridConstant p (actualReciprocalListCoefficient p β g) ≤ 2 ^ DE)
    (hK : 0 < K) (threshold : (2 * (2 ^ g - 1)) * mean ≤ K)
    (blank : Sym) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (fairCorrect :
      let N := 2 ^ S
      let q := (2 * half) * unit
      let G := 2 ^ g
      let r := labelRadius p (2 ^ DE)
      let Population := OriginalDataLabelPopulation (p + 1) half r H N
      ∀ x : Fin (Fintype.card Population),
        let words := originalIndexedData (p + 1) half r H N x
        let global := samplePopTable unit (originalIndexedLabels (p + 1) half r H N x)
        let query := sourceLeafCommand global N (4 * q)
        let source := paperBinaryStoreCommands N T words query
        ∀ (v : Parent (2 * half) H) (j : Fin (2 * half)),
          let m := childWidth (2 * half) H (4 * q) v.1
          let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
          let truth := sourceTrueSelectedTuple q (m / 64) query N lo (fun i => List.ofFn (words i))
          ∀ (i : Fin (m / 64)) (num den : Nat), 0 < den →
            num * (2 * G) < (G + 2) * den →
            (rationalMaskOuterCost (fun bits => ∃ L, pureSerialObservedCorrectEvent M
              ⟨source, trailingSelectedAbsoluteOrdinal lo q (m / 64) i,
                trailingInitial initial, truth i⟩ L bits)).lower (mkRat num den))
    (fairUpper :
      let N := 2 ^ S
      let q := (2 * half) * unit
      let r := labelRadius p (2 ^ DE)
      let Population := OriginalDataLabelPopulation (p + 1) half r H N
      ∀ x : Fin (Fintype.card Population),
        let words := originalIndexedData (p + 1) half r H N x
        let global := samplePopTable unit (originalIndexedLabels (p + 1) half r H N x)
        let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
        cutSeries (fun k => rationalMaskOuterCost
          (pureSerialTimeoutEvent M source T 0 (trailingInitial initial) k)) ≤
            ofRat (mean : Rat) Rat.natCast_nonneg) :
    let D := 2 ^ DE
    let N := 2 ^ S
    let q := (2 * half) * unit
    let den := 512 * (2 ^ g) ^ 2
    let factor := 2 * (2 ^ g - 1)
    let r := labelRadius p D
    let Population := OriginalDataLabelPopulation (p + 1) half r H N
    ∃ x : Fin (Fintype.card Population),
      let words := originalIndexedData (p + 1) half r H N x
      let global := samplePopTable unit (originalIndexedLabels (p + 1) half r H N x)
      let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
      ∀ t : Rat, t < mkRat (H * (N / 2)) (4 * factor * (2 + ((4 * den) * (p * β + 1)) * p)) →
        (cutSeries (fun k => rationalMaskOuterCost
          (pureSerialTimeoutEvent M source T 0 (trailingInitial initial) k))).lower t := by
  have rows : CanonicalFairLiteralFiniteRows M half H DE S unit T K g mean initial :=
    trailing_canonical_fair_literal_finite_rows M T K unit g mean initial reset queryWidth covered
      hg fairCorrect fairUpper
  have paid := trailing_canonical_fair_paid_literal_finite_debit
    (half := half) (a := a) (H := H) (β := β) (c := c) (DE := DE) (le := le) (S := S)
    M T K unit g mean initial zero hP unitPos hb group canonical swing large extent
    dyadicRoof arityRoof fits leafSize leafDiv queryWidth covered hg hH hGranular hLeaf hHalf
    hEtaScale hEtaCut hListCut hK threshold blank controlCode symbolCode readControl readSymbol
    controlInverse symbolInverse rows
  exact trailing_canonical_select_expected_row_of_finite_debit M
    (canonicalFairLiteralSource p half H DE S unit T) T K (canonicalFairWorkNumerator H S)
    (canonicalFairWorkDenominator p β g) (trailingInitial initial) reset
    (canonical_fair_work_denominator_pos p β g hg) paid

end TwoTapes.TrailingInput
