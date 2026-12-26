module

public import TrailingOriginalCappedAuthenticNoncrossing
public import TrailingOriginalLateUniformAdviceReserve
public import StagedOriginalSamplePopCore
public import OriginalDataLabelIndex
public import ReciprocalSourceScaleSet

import TrailingOriginalCanonicalFixedCoinRarityFromPhysical

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic

/-- Literal Fin enumeration of the same complete original data and
label population used by the proved actual capped physical rarity.
The original run, horizon, and fixed original coin table are unchanged. -/
theorem trailing_original_canonical_full_fixed_coin_indexed_rarity_from_physical
    {p half a H β c DE le S : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (coins : CoinTable) (T K unit g : Nat) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (hP : 0 < p) (unitPos : 0 < unit)
    (hb : 0 < 2 * half) (group : 2 * half = 4 * a)
    (canonical : 2 * half = branching p (2 ^ DE))
    (swing : H * labelRadius p (2 ^ DE) ≤ 2 * half)
    (large : originalLateAdviceThreshold p (p + 1) c (512 * (2 ^ g) ^ 2) ≤ S)
    (extent : T < 4 * (2 ^ S)) (dyadicRoof : 2 ^ DE ≤ 2 * S) (arityRoof : 2 ^ DE ≤ 2 * half)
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
    (v : Parent (2 * half) H) (j : Fin (2 * half)) (middleLo : a ≤ j.val) (middleHi : j.val < 3 * a)
    (blank : Sym) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x) :
    let D := 2 ^ DE
    let N := 2 ^ S
    let r := labelRadius p D
    let q := (2 * half) * unit
    let den := 512 * (2 ^ g) ^ 2
    let cut := reciprocalSourceCutoffs p β DE le H g
    let cap (depth : Fin H) := cut.errors (sourceScaleAtParentDepth p DE le H depth)
    let Population := OriginalDataLabelPopulation (p + 1) half r H N
    actualReciprocalRareDenominator g *
      indexEventCount (fun x : Fin (Fintype.card Population) =>
        trailingOriginalCappedCheapNoncrossing M coins T K q D β den
          (originalIndexedData (p + 1) half r H N x)
          (samplePopTable unit (originalIndexedLabels (p + 1) half r H N x))
          cap initial v j) ≤ Fintype.card Population := by
  intro D N r q den cut cap Population
  let hit (x : Population) :=
    trailingOriginalCappedCheapNoncrossing M coins T K q D β den x.1
      (samplePopTable unit x.2) cap initial v j
  calc
    _ = actualReciprocalRareDenominator g * countWhere hit :=
      congrArg (fun n : Nat => actualReciprocalRareDenominator g * n)
        (original_data_label_event_reindex (p + 1) half r H N hit)
    _ ≤ _ :=
      trailing_original_canonical_full_fixed_coin_rarity_from_physical
        (half := half) (a := a) (H := H) (β := β) (c := c) (DE := DE) (le := le) (S := S)
        M coins T K unit g initial zero hP unitPos hb group canonical swing large
        extent dyadicRoof arityRoof leafSize leafDiv queryWidth covered hg hH hGranular
        hLeaf hHalf hEtaScale hEtaCut hListCut v j middleLo middleHi blank controlCode
        symbolCode readControl readSymbol controlInverse symbolInverse

end TwoTapes.TrailingInput
