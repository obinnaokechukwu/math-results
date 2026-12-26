module

public import TrailingOriginalCappedAuthenticNoncrossing
public import TrailingOriginalLateUniformAdviceReserve
public import StagedOriginalSamplePopCore
public import ActualLabelTreeFibres
public import ReciprocalSourceScaleSet

import TrailingOriginalPhysicalTwoModeFixedOutsideMatches
import TrailingOriginalMiddleLabelCapacityFromFiniteWindows
import TrailingOriginalFixedCoinFullSampleCount
import TrailingOriginalReciprocalTwoModeMargins

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.DecoderWindowCore TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic

private def originalCanonicalRarityReference (half : Nat) {Atom : Type} (atom : Atom) :
    (depth : Nat) → LabelTreeSample half Atom depth
  | 0 => ()
  | d + 1 => (atom, fun _ => originalCanonicalRarityReference half atom d)

/-- Exact original finite fixed-coin rare bound, on the whole complete
word × label-tree population and at one actual designated middle
child. The canonical source-size and explicit uniform growth
inequalities remain genuine numeric inputs. Neither a rarity
marginal, a physical-decoder attachment, nor any coin law is assumed. -/
theorem trailing_original_canonical_full_fixed_coin_rarity_from_physical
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
    let cap (d : Fin H) := cut.errors (sourceScaleAtParentDepth p DE le H d)
    let Word := Fin (p + 1) → Bits N
    let Atom := Fin (p + 1) → Fin r
    let Population := Word × LabelTreeSample half Atom H
    actualReciprocalRareDenominator g *
      countWhere (fun x : Population =>
        trailingOriginalCappedCheapNoncrossing M coins T K q D β den x.1
          (samplePopTable unit x.2) cap initial v j) ≤ Fintype.card Population := by
  intro D N r q den cut cap Word Atom Population
  classical
  let loc := actualRateParentLocation half H hb v
  let m := sourceScaleAtParentDepth p DE le H v.1
  let width := childWidth (2 * half) H (4 * q) v.1
  let scale := unit * (2 * half) ^ rateChildDepth v
  let radius := D * width
  let decode := trailingOriginalTwoModeBinaryDecoder M coins S N T q D ((2 * half) ^ H) readControl readSymbol
  let bad := finiteBadData (N := N) (finiteDecoderFromCore cut decode)
  let bound := ((2 * (2 * half) + 3) ^ p + 1) * cut.listLength ^ (p + 1)
  let E (word : Word) (labels : LabelTreeSample half Atom H) :=
    trailingOriginalCappedCheapNoncrossing M coins T K q D β den word
      (samplePopTable unit labels) cap initial v j
  have hD : 0 < D := Nat.pow_pos (by decide)
  have hDen : 0 < den := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hR : 0 < r := Nat.pow_pos hD
  let zeroLabel : Atom := fun _ => ⟨0, hR⟩
  let reference := originalCanonicalRarityReference half zeroLabel (rateChildDepth v + 1)
  have sourceEq : m.val = width := by
    let depth := rateChildDepth v
    show 2 ^ le * branching p (2 ^ DE) ^ depth =
      (2 * half) ^ depth * (4 * ((2 * half) * unit))
    calc
      _ = 2 ^ le * (2 * half) ^ depth :=
        congrArg (fun b : Nat => 2 ^ le * b ^ depth) canonical.symm
      _ = (2 * half) ^ depth * 2 ^ le := Nat.mul_comm _ _
      _ = _ := congrArg (fun z : Nat => (2 * half) ^ depth * z) leafSize.symm
  have windowEq : m.val / 16 = a * scale := by
    rw [sourceEq]
    have widthExact : width = (a * scale) * 16 := by
      let leaves := (2 * half) ^ rateChildDepth v
      show leaves * (4 * ((2 * half) * unit)) = (a * (unit * leaves)) * 16
      calc
        _ = leaves * (4 * ((4 * a) * unit)) :=
          congrArg (fun radix : Nat => leaves * (4 * (radix * unit))) group
        _ = _ := by
          rw [show (16 : Nat) = 4 * 4 from rfl]
          ac_rfl
    rw [widthExact, Nat.mul_div_cancel _ (by decide : 0 < 16)]
  have descEq : cut.desc m = (4 * p * β + (p + 1) + 4) * radius := by
    change actualDescriptionCoefficient p β * D * m.val =
      (4 * p * β + (p + 1) + 4) * (D * width)
    calc
      _ = actualDescriptionCoefficient p β * (D * width) := by rw [sourceEq, Nat.mul_assoc]
      _ = _ := rfl
  have adviceEq : cut.advice m = width / den := by
    change m.val / den = width / den
    rw [sourceEq]
  have listPos : 0 < cut.listLength := by
    change 0 < ((actualDescriptionCoefficient p β + 2) * den) * D
    exact Nat.mul_pos (Nat.mul_pos (by omega) hDen) hD
  have margins := trailing_original_reciprocal_two_mode_margins p β DE le H S g decode
    hg hH hGranular hLeaf hHalf hEtaScale hEtaCut hListCut
  have labelMargin : (2 * actualReciprocalRareDenominator g) * bound ≤ Fintype.card Atom := by
    change (2 * actualReciprocalRareDenominator g) *
      (((2 * (2 * half) + 3) ^ p + 1) * cut.listLength ^ (p + 1)) ≤ Fintype.card Atom
    rw [canonical]
    exact margins.2
  apply trailing_original_full_sample_fixed_coin_rate loc bad E
    (actualReciprocalRareDenominator g) bound margins.1 labelMargin
  intro word outside good
  let before (i : Fin (p + 1)) := sampleBeforePops loc outside unit i
  let base (i : Fin (p + 1)) := sampleInheritedRate loc outside i
  let family := trailingOriginalFixedOutsideBinaryDescriptions M coins T K unit q radius hb word
    initial v j outside reference blank symbolCode
  let sizeEq : 2 * (2 * half) + 3 = 2 * (4 * a) + 3 :=
    congrArg (fun b => 2 * b + 3) group
  let ActualKey := Option (Fin p → Fin (2 * (2 * half) + 3))
  let CountedKey := Option (Fin p → Fin (2 * (4 * a) + 3))
  let toCounted (key : ActualKey) : CountedKey := key.map (fun f i => Fin.cast sizeEq (f i))
  let toActual (key : CountedKey) : ActualKey := key.map (fun f i => Fin.cast sizeEq.symm (f i))
  have roundtrip (key : ActualKey) : toActual (toCounted key) = key := by
    cases key with
    | none => rfl
    | some f =>
      apply congrArg some
      funext i
      exact Fin.ext rfl
  let hit (labels : Atom) (finer : Fin (2 * half) → LabelTreeSample half Atom (rateChildDepth v)) :=
    E word (joinLabelSample loc (outside, (labels, finer)))
  have attached (labels : Atom) (finer : Fin (2 * half) → LabelTreeSample half Atom (rateChildDepth v))
      (physical : hit labels finer) :
      ∃ key : CountedKey, ∃ description, family (toActual key) = some description ∧
        ∀ i, trailingOriginalMiddleCoordinateMatches decode m.val i description
          (cut.desc m) (cut.advice m) (cut.errors m) a scale (before i) (base i) j.val (word i) (labels i) := by
    obtain ⟨key, description, belongs, all⟩ :=
      trailing_original_actual_retained_has_fixed_two_mode_matches M coins T K unit D den S le
        word cap initial zero unitPos hb swing hP hD hDen large rfl extent dyadicRoof arityRoof
        leafSize hLeaf leafDiv queryWidth covered v j outside reference labels finer blank controlCode
        symbolCode readControl readSymbol controlInverse symbolInverse physical
    refine ⟨toCounted key, description, ?_, ?_⟩
    · rw [roundtrip]
      exact belongs
    · intro i
      change coreMatchesWindow decode m.val i description (cut.desc m) (cut.advice m)
        (cut.errors m) (List.ofFn (word i))
        (labelWindowStart (before i) (4 * a) scale (base i) j.val (labels i).val)
      have startEq : labelWindowStart (before i) (4 * a) scale (base i) j.val (labels i).val =
          labelWindowStart (before i) (2 * half) scale (base i) j.val (labels i).val :=
        congrArg (fun radix : Nat =>
          labelWindowStart (before i) radix scale (base i) j.val (labels i).val) group.symm
      rw [descEq, adviceEq, sourceEq, startEq]
      exact all i
  have count := trailing_original_middle_label_capacity_at_finite_scale cut decode m a scale j.val
    before base word (fun key => family (toActual key)) hit windowEq middleLo middleHi listPos good attached
  rw [← group] at count
  exact count

end TwoTapes.TrailingInput
