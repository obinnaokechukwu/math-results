module

public import TrailingOriginalCappedAuthenticNoncrossing
public import TrailingOriginalLateUniformAdviceReserve
public import StagedOriginalSamplePopCore
public import OriginalDataLabelIndex
public import ReciprocalSourceScaleSet

import TrailingOriginalCanonicalGrossRowsFromActualProbes
import TrailingOriginalCanonicalFixedCoinIndexedRarity
import TrailingOriginalActualIndexedCappedProductLower
import TrailingOriginalLiteralCrossingReserve

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic

private def originalProductFixedLabels (half : Nat) {Atom : Type} (seed : Atom) :
    (depth : Nat) → LabelTreeSample half Atom depth
  | 0 => ()
  | d + 1 => (seed, fun _ => originalProductFixedLabels half seed d)

/-- Uniform finite lower witness over all actual source inputs and one
common finite population of original coin tables. Both the true
physical row and the fixed-coin rare column are constructed here.
Only the actual selected-probe and billed-cap means of this literal
population remain as probability-side premises. -/
theorem trailing_original_canonical_capped_mean_from_actual_probe_marginals
    {p half a H β c DE le S samples : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p + 1)) Sym (Fin (p + 1) → Bool))
    (tables : Fin samples → CoinTable) (T K unit g mean : Nat) (initial : ReplayState p Q Sym)
    (zero : initial.header.ordinal = 0) (hP : 0 < p) (unitPos : 0 < unit)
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
    (marginal :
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
          let truth := sourceTrueSelectedTuple q (m / 64) query N lo
            (fun i => List.ofFn (words i))
          ∀ i : Fin (m / 64),
            (2 * G) * indexEventCount (fun d : Fin samples =>
              trailingDesignatedProbeWrong M source (tables d)
                (trailingSelectedAbsoluteOrdinal lo q (m / 64) i) K
                (trailingInitial initial) (truth i)) ≤ (G - 2) * samples)
    (meanUpper :
      let N := 2 ^ S
      let q := (2 * half) * unit
      let r := labelRadius p (2 ^ DE)
      let Population := OriginalDataLabelPopulation (p + 1) half r H N
      ∀ x : Fin (Fintype.card Population),
        let words := originalIndexedData (p + 1) half r H N x
        let global := samplePopTable unit (originalIndexedLabels (p + 1) half r H N x)
        let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
        sumFin (fun d : Fin samples => trailingCappedMeasuredCost M source (tables d)
          T K (trailingInitial initial)) ≤ mean * samples) :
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
      (H * (N / 2)) * samples ≤
        (4 * factor * (2 + ((4 * den) * (p * β + 1)) * p)) *
          sumFin (fun d : Fin samples =>
            trailingCappedMeasuredCost M source (tables d) T K (trailingInitial initial)) := by
  intro D N q den factor r Population
  let cut := reciprocalSourceCutoffs p β DE le H g
  let cap (depth : Fin H) := cut.errors (sourceScaleAtParentDepth p DE le H depth)
  let W (x : Fin (Fintype.card Population)) := originalIndexedData (p + 1) half r H N x
  let P (x : Fin (Fintype.card Population)) :=
    samplePopTable unit (originalIndexedLabels (p + 1) half r H N x)
  have hD : 0 < D := Nat.pow_pos (by decide)
  have hr : 0 < r := Nat.pow_pos hD
  have dataNonempty : 0 < Fintype.card Population := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨(fun _ _ => false,
      originalProductFixedLabels half (fun _ : Fin (p + 1) => (⟨0, hr⟩ : Fin r)) H)⟩
  have paidCrossing : (4 * factor) * (N * H / (2 * half)) ≤ H * (N / 2) := by
    calc
      _ = (4 * factor) * (N * H / (D ^ (2 * p + 4))) :=
        congrArg (fun radix : Nat => (4 * factor) * (N * H / radix)) canonical
      _ ≤ _ :=
        original_literal_crossing_reserve_from_paper_scale p D S H g (by omega) fits hEtaScale
  have rows (v : Parent (2 * half) H) (j : Fin (2 * a)) (x : Fin (Fintype.card Population)) :
      samples ≤ factor * indexEventCount (fun d =>
        trailingActualCappedGrossAccurate M (tables d) T K q (W x) (P x) cap
          initial v (middleChildSlot group j)) :=
    trailing_original_canonical_gross_rows_from_actual_probes (β := β) (DE := DE) (le := le)
      M tables T K unit g mean initial zero hK threshold canonical leafSize queryWidth covered
      hg hGranular hLeaf hHalf hEtaScale (W x) (P x) (marginal x) (meanUpper x)
      v (middleChildSlot group j)
  have factorEq : 2 * factor = actualReciprocalRareDenominator g :=
    (Nat.mul_assoc 2 2 (2 ^ g - 1)).symm
  have cols (v : Parent (2 * half) H) (j : Fin (2 * a)) (d : Fin samples) :
      (2 * factor) * indexEventCount (fun x : Fin (Fintype.card Population) =>
        trailingOriginalCappedCheapNoncrossing M (tables d) T K q D β den (W x) (P x) cap
          initial v (middleChildSlot group j)) ≤ Fintype.card Population := by
    rw [factorEq]
    have middle := middle_child_slot_range group j
    exact trailing_original_canonical_full_fixed_coin_indexed_rarity_from_physical
      (a := a) (DE := DE) (le := le) (S := S) M (tables d) T K unit g initial zero hP
      unitPos hb group canonical swing large extent dyadicRoof arityRoof leafSize leafDiv
      queryWidth covered hg hH hGranular hLeaf hHalf hEtaScale hEtaCut hListCut
      v (middleChildSlot group j) middle.1 middle.2 blank controlCode symbolCode readControl
      readSymbol controlInverse symbolInverse
  exact trailing_original_actual_indexed_product_lower_from_marginals M tables T K q D β den factor
    group (by omega) (Nat.mul_pos hb unitPos) hD (Nat.le_trans hH fits) dataNonempty
    queryWidth covered paidCrossing W P cap initial rows cols

end TwoTapes.TrailingInput
