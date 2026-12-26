module

public import TrailingOriginalTwoModeBinaryDecoder
public import TrailingOriginalFixedOutsideBinaryDescriptions
public import StagedOriginalSampleOutsideArithmetic
public import TrailingOriginalLateUniformAdviceReserve

import TrailingOriginalCappedBeforeFirstFixedOutsideMatches
import TrailingOriginalCappedAfterFirstFixedOutsideMatches

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.DecoderWindowCore

/-- Every hit of the actual capped cheap noncrossing original run
chooses one key of the same fixed-outside binary description family.
The original classifier, not a supplied branch flag, selects early
or late. Whichever is returned, the single original two-mode decoder
matches every coordinate at its actual triangular start. -/
theorem trailing_original_actual_retained_has_fixed_two_mode_matches
    {p κ N half H r β c : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K unit D den S leafExp : Nat)
    (words : Fin κ → Fin N → Bool) (errorCap : Fin H → Nat)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (unitPos : 0 < unit) (hb : 0 < 2 * half) (swing : H * r ≤ 2 * half)
    (hP : 0 < p) (hD : 0 < D) (hDen : 0 < den)
    (large : originalLateAdviceThreshold p κ c den ≤ S) (sourceSize : N = 2 ^ S)
    (extent : T < 4 * N) (dyadicRoof : D ≤ 2 * S) (arityRoof : D ≤ 2 * half)
    (leafSize : 4 * ((2 * half) * unit) = 2 ^ leafExp) (leafExponent : S / 2 ≤ leafExp)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N) (covered : N + N ≤ T)
    (v : Parent (2 * half) H) (j : Fin (2 * half))
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (reference : LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v + 1))
    (labels : Fin κ → Fin r)
    (finer : Fin (2 * half) → LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v))
    (blank : Sym) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x) :
    let loc := actualRateParentLocation half H hb v
    let full := joinLabelSample loc (outside, (labels, finer))
    let global := samplePopTable unit full
    let q := (2 * half) * unit
    let m := childWidth (2 * half) H (4 * q) v.1
    let radius := D * m
    trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j →
    ∃ key : Option (Fin p → Fin (2 * (2 * half) + 3)), ∃ description : List Bool,
      trailingOriginalFixedOutsideBinaryDescriptions M coins T K unit q radius hb words initial v j
        outside reference blank symbolCode key = some description ∧
      ∀ i : Fin κ,
        let start := labelWindowStart (sampleBeforePops loc outside unit i) (2 * half)
          (unit * (2 * half) ^ rateChildDepth v) (sampleInheritedRate loc outside i) j.val (labels i).val
        coreMatchesWindow (trailingOriginalTwoModeBinaryDecoder M coins S N T q D ((2 * half) ^ H)
          readControl readSymbol) m i description ((4 * p * β + κ + 4) * radius)
          (m / den) (errorCap v.1) (List.ofFn (words i)) start := by
  intro loc full global q m radius hit
  let descCap := (4 * p * β + κ + 4) * radius
  let adviceCap := m / den
  let start (i : Fin κ) :=
    labelWindowStart (sampleBeforePops loc outside unit i) (2 * half)
      (unit * (2 * half) ^ rateChildDepth v) (sampleInheritedRate loc outside i) j.val (labels i).val
  rcases trailing_original_capped_noncrossing_has_authentic_mode M coins T K q D β den
    words global errorCap initial v j hit with early | late
  · obtain ⟨tuples, belongs, matched⟩ :=
      trailing_original_capped_before_first_matches_fixed_outside_windows (c := c)
        M coins T K unit D den S leafExp words errorCap initial zero unitPos hb swing hD hDen
        large sourceSize leafSize leafExponent leafDiv queryWidth covered v j outside reference
        labels finer blank symbolCode hit early
    refine ⟨none, earlyReplyDescription tuples, belongs, ?_⟩
    intro i
    exact (trailing_original_two_mode_literal_before_match M coins S N T q D ((2 * half) ^ H)
      m readControl readSymbol i tuples descCap adviceCap (errorCap v.1)
      (List.ofFn (words i)) (start i)).mpr (matched i)
  · obtain ⟨key, frame, belongs, matched⟩ :=
      trailing_original_capped_after_first_matches_fixed_outside_windows M coins T K unit D den S
        leafExp words errorCap initial zero unitPos hb swing hP hD hDen large sourceSize extent
        dyadicRoof arityRoof leafSize leafExponent leafDiv queryWidth covered v j outside reference
        labels finer blank controlCode symbolCode readControl readSymbol controlInverse symbolInverse
        hit late
    refine ⟨some key, trailingOriginalWriteLateFrame symbolCode frame, belongs, ?_⟩
    intro i
    exact (trailing_original_two_mode_literal_after_match M coins S N T q D ((2 * half) ^ H)
      m readControl readSymbol i symbolCode frame descCap adviceCap (errorCap v.1)
      (List.ofFn (words i)) (start i)).mpr (matched i)

end TwoTapes.TrailingInput
