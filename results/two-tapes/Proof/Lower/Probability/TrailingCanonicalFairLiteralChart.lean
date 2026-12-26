module

public import FixedGridRareArithmetic
public import OriginalDataLabelIndex
public import StagedOriginalSamplePopCore
public import TrailingOriginalSelectedWholeError
public import TrailingOriginalGrossAccuracyRow

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.WindowList
open TwoTapes.FixedGridRareArithmetic

/-- The unchanged indexed population of original data words and complete label trees. -/
abbrev CanonicalFairLiteralIndex (p half H DE S : Nat) :=
  Fin (Fintype.card (OriginalDataLabelPopulation (p + 1) half
    (labelRadius p (2 ^ DE)) H (2 ^ S)))

noncomputable def canonicalFairLiteralWords (p half H DE S : Nat)
    (x : CanonicalFairLiteralIndex p half H DE S) : Fin (p + 1) → Fin (2 ^ S) → Bool :=
  originalIndexedData (p + 1) half (labelRadius p (2 ^ DE)) H (2 ^ S) x

noncomputable def canonicalFairLiteralQuery (p half H DE S unit : Nat)
    (x : CanonicalFairLiteralIndex p half H DE S) : Nat → QueryTuple (p + 1) :=
  sourceLeafCommand
    (samplePopTable unit (originalIndexedLabels (p + 1) half
      (labelRadius p (2 ^ DE)) H (2 ^ S) x))
    (2 ^ S) (4 * ((2 * half) * unit))

noncomputable def canonicalFairLiteralSource (p half H DE S unit T : Nat)
    (x : CanonicalFairLiteralIndex p half H DE S) : CommandSchedule (StoreTuple (p + 1)) :=
  paperBinaryStoreCommands (2 ^ S) T (canonicalFairLiteralWords p half H DE S x)
    (canonicalFairLiteralQuery p half H DE S unit x)

def canonicalFairLiteralChildWidth (half H unit : Nat) (v : Parent (2 * half) H) : Nat :=
  childWidth (2 * half) H (4 * ((2 * half) * unit)) v.1

def canonicalFairLiteralChildStart (half H S unit : Nat)
    (v : Parent (2 * half) H) (j : Fin (2 * half)) : Nat :=
  parentStart (2 * half) H (4 * ((2 * half) * unit)) (2 ^ S) v +
    j.val * canonicalFairLiteralChildWidth half H unit v

noncomputable def canonicalFairLiteralTruth (p half H DE S unit : Nat)
    (x : CanonicalFairLiteralIndex p half H DE S)
    (v : Parent (2 * half) H) (j : Fin (2 * half)) :
    Fin (canonicalFairLiteralChildWidth half H unit v / 64) → Fin (p + 1) → Bool :=
  sourceTrueSelectedTuple ((2 * half) * unit) (canonicalFairLiteralChildWidth half H unit v / 64)
    (canonicalFairLiteralQuery p half H DE S unit x) (2 ^ S)
    (canonicalFairLiteralChildStart half H S unit v j)
    (fun i => List.ofFn (canonicalFairLiteralWords p half H DE S x i))

def canonicalFairLiteralOrdinal (half H S unit : Nat)
    (v : Parent (2 * half) H) (j : Fin (2 * half))
    (i : Fin (canonicalFairLiteralChildWidth half H unit v / 64)) : Nat :=
  trailingSelectedAbsoluteOrdinal (canonicalFairLiteralChildStart half H S unit v j)
    ((2 * half) * unit) (canonicalFairLiteralChildWidth half H unit v / 64) i

theorem canonical_fair_literal_source_eq_original (p half H DE S unit T : Nat)
    (x : CanonicalFairLiteralIndex p half H DE S) :
    let N := 2 ^ S
    let r := labelRadius p (2 ^ DE)
    let q := (2 * half) * unit
    let words := originalIndexedData (p + 1) half r H N x
    let global := samplePopTable unit (originalIndexedLabels (p + 1) half r H N x)
    canonicalFairLiteralSource p half H DE S unit T x =
      paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q)) := rfl

theorem canonical_fair_literal_probe_eq_original (p half H DE S unit : Nat)
    (x : CanonicalFairLiteralIndex p half H DE S)
    (v : Parent (2 * half) H) (j : Fin (2 * half))
    (i : Fin (canonicalFairLiteralChildWidth half H unit v / 64)) :
    let N := 2 ^ S
    let r := labelRadius p (2 ^ DE)
    let q := (2 * half) * unit
    let words := originalIndexedData (p + 1) half r H N x
    let global := samplePopTable unit (originalIndexedLabels (p + 1) half r H N x)
    let query := sourceLeafCommand global N (4 * q)
    let m := childWidth (2 * half) H (4 * q) v.1
    let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
    (canonicalFairLiteralOrdinal half H S unit v j i =
      trailingSelectedAbsoluteOrdinal lo q (m / 64) i) ∧
    (canonicalFairLiteralTruth p half H DE S unit x v j i =
      sourceTrueSelectedTuple q (m / 64) query N lo (fun k => List.ofFn (words k)) i) :=
  ⟨rfl, rfl⟩

end TwoTapes.TrailingInput
