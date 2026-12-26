module

public import TrailingCanonicalFairLiteralChart
public import TrailingCanonicalFairCoinTableABI
public import TrailingOriginalAmbientIndexCore
public import TrailingOriginalLateUniformAdviceReserve
public import ReciprocalSourceScaleSet

import TrailingOriginalCanonicalCappedMeanFromActualProbes

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic

/-- The two finite marginal inputs for the same original sample and ambient coin product. -/
structure CanonicalFairLiteralFiniteRows {p : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (half H DE S unit T K g mean : Nat) (initial : ReplayState p Q Sym) : Prop where
  probe :
    let ambient := words (T * K)
    let G := 2 ^ g
    ∀ (x : CanonicalFairLiteralIndex p half H DE S)
      (v : Parent (2 * half) H) (j : Fin (2 * half))
      (i : Fin (canonicalFairLiteralChildWidth half H unit v / 64)),
      (2 * G) * indexEventCount (fun d : Fin ambient.length =>
        trailingDesignatedProbeWrong M (canonicalFairLiteralSource p half H DE S unit T x)
          (canonicalFairLiteralCoinTable T ambient d) (canonicalFairLiteralOrdinal half H S unit v j i)
          K (trailingInitial initial) (canonicalFairLiteralTruth p half H DE S unit x v j i))
        ≤ (G - 2) * ambient.length
  meanUpper :
    let ambient := words (T * K)
    ∀ x : CanonicalFairLiteralIndex p half H DE S,
      sumFin (fun d : Fin ambient.length => trailingCappedMeasuredCost M
        (canonicalFairLiteralSource p half H DE S unit T x)
        (canonicalFairLiteralCoinTable T ambient d) T K (trailingInitial initial))
        ≤ mean * ambient.length

def canonicalFairWorkNumerator (H S : Nat) : Nat := H * ((2 ^ S) / 2)

def canonicalFairWorkDenominator (p β g : Nat) : Nat :=
  4 * (2 * (2 ^ g - 1)) * (2 + ((4 * (512 * (2 ^ g) ^ 2)) * (p * β + 1)) * p)

theorem canonical_fair_work_denominator_pos (p β g : Nat) (hg : 3 ≤ g) :
    0 < canonicalFairWorkDenominator p β g := by
  have pow : 2 ≤ (2 : Nat) ^ g :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ g by omega)
  have gap : 0 < (2 : Nat) ^ g - 1 := by omega
  have factor : 0 < 2 * ((2 : Nat) ^ g - 1) := Nat.mul_pos (by decide) gap
  have tail : 0 < 2 + ((4 * (512 * (2 ^ g) ^ 2)) * (p * β + 1)) * p :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right _ _)
  exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) factor) tail

/-- Only the physical finite composition. The selected input is an original source,
and the selected debit includes every literal ambient coin word with its multiplicity. -/
theorem trailing_canonical_fair_paid_literal_finite_debit
    {p half a H β c DE le S : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (T K unit g mean : Nat) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0)
    (hP : 0 < p) (unitPos : 0 < unit)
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
    (rows : CanonicalFairLiteralFiniteRows M half H DE S unit T K g mean initial) :
    ∃ x : CanonicalFairLiteralIndex p half H DE S,
      let ambient := words (T * K)
      canonicalFairWorkNumerator H S * ambient.length ≤ canonicalFairWorkDenominator p β g *
        sumFin (fun d : Fin ambient.length => trailingCappedMeasuredCost M
          (canonicalFairLiteralSource p half H DE S unit T x)
          (canonicalFairLiteralCoinTable T ambient d) T K (trailingInitial initial)) := by
  exact trailing_original_canonical_capped_mean_from_actual_probe_marginals
    (half := half) (a := a) (H := H) (β := β) (c := c) (DE := DE) (le := le) (S := S)
    M (canonicalFairLiteralCoinTable T (words (T * K))) T K unit g mean initial
    zero hP unitPos hb group canonical swing large extent dyadicRoof arityRoof fits
    leafSize leafDiv queryWidth covered hg hH hGranular hLeaf hHalf hEtaScale hEtaCut hListCut
    hK threshold blank controlCode symbolCode readControl readSymbol controlInverse symbolInverse
    rows.probe rows.meanUpper

end TwoTapes.TrailingInput
