module

public import TrailingCanonicalFairFiniteWork
public import TrailingSerialPureFairCorrectLimit
public import TrailingSerialPureFairTailExpectation
public import FairRationalCutOuterSubadditivity

import TrailingCanonicalFairProbeHorizon
import TrailingCanonicalFairProbeRows
import TrailingCanonicalFairMeanRows

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource
open FairPrefixMasks FairRationalCut

/-- The original chronological correct-reply cut on every fixed canonical probe. -/
abbrev CanonicalFairLiteralCorrectInput {p : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (half H DE S unit T g : Nat) (initial : ReplayState p Q Sym) : Prop :=
  let G := 2 ^ g
  ∀ (x : CanonicalFairLiteralIndex p half H DE S)
    (v : Parent (2 * half) H) (j : Fin (2 * half))
    (i : Fin (canonicalFairLiteralChildWidth half H unit v / 64))
    (num den : Nat), 0 < den → num * (2 * G) < (G + 2) * den →
      (rationalMaskOuterCost (fun bits => ∃ L, pureSerialObservedCorrectEvent M
        ⟨canonicalFairLiteralSource p half H DE S unit T x,
          canonicalFairLiteralOrdinal half H S unit v j i, trailingInitial initial,
          canonicalFairLiteralTruth p half H DE S unit x v j i⟩ L bits)).lower (mkRat num den)

/-- The original chronological fair time cut on every literal canonical source. -/
abbrev CanonicalFairLiteralMeanInput {p : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (half H DE S unit T mean : Nat) (initial : ReplayState p Q Sym) : Prop :=
  ∀ x : CanonicalFairLiteralIndex p half H DE S,
    cutSeries (fun k => rationalMaskOuterCost (pureSerialTimeoutEvent M
      (canonicalFairLiteralSource p half H DE S unit T x) T 0 (trailingInitial initial) k)) ≤
      ofRat (mean : Rat) Rat.natCast_nonneg

/-- Applies the actual thin W/P row interfaces to the same literal source and probe.
No physical finite-debit selection is used here. -/
theorem trailing_canonical_fair_literal_finite_rows
    {p half H DE S : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (T K unit g mean : Nat) (initial : ReplayState p Q Sym)
    (reset : (trailingInitial (Cmd := StoreTuple (p + 1)) initial).work.header.nextCoin = 0)
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = 2 ^ S)
    (covered : 2 ^ S + 2 ^ S ≤ T) (hg : 3 ≤ g)
    (fairCorrect : CanonicalFairLiteralCorrectInput M half H DE S unit T g initial)
    (fairUpper : CanonicalFairLiteralMeanInput M half H DE S unit T mean initial) :
    CanonicalFairLiteralFiniteRows M half H DE S unit T K g mean initial := by
  constructor
  · intro ambient G x v j i
    have two : 2 ≤ G :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ g by omega)
    have inside : canonicalFairLiteralOrdinal half H S unit v j i < T :=
      trailing_canonical_fair_probe_inside ((2 * half) * unit) queryWidth covered v j i
    exact trailing_canonical_fair_probe_row M (canonicalFairLiteralSource p half H DE S unit T x)
      (canonicalFairLiteralOrdinal half H S unit v j i) T K G inside (trailingInitial initial)
      reset (canonicalFairLiteralTruth p half H DE S unit x v j i) two (fairCorrect x v j i)
  · intro ambient x
    exact trailing_canonical_fair_capped_mean_row M
      (canonicalFairLiteralSource p half H DE S unit T x) T K mean (trailingInitial initial)
      reset (fairUpper x)

end TwoTapes.TrailingInput
