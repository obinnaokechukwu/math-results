module

public import TrailingOriginalLateBinaryDecoder
public import TrailingOriginalLateUniformAdviceReserve
public import TrailingOriginalFixedOutsideBinaryDescriptions
public import StagedOriginalSampleOutsideArithmetic

import TrailingOriginalCappedAfterFirstPackedSelection
import TrailingOriginalActualGuessTriangleErrors
import TrailingOriginalSamplePopQuarters

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.DecoderWindowCore

/-- A single actual retained after-first sample uses one real fixed-outside
description (the parent-frame key) for every logical store. The original
typed selected guesses, paid finite binary advice and gross whole-reply
error bound yield matches at the actual zero-based triangular windows.
The inside, including the entire finer child tree, stays the same in
the tape run, loaded word and selected trace. -/
theorem trailing_original_capped_after_first_matches_fixed_outside_windows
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
    let root := parentStart (2 * half) H (4 * q) N v
    let _lo := root + j.val * m
    let radius := D * m
    trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j →
    trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .afterFirst →
    ∃ (key : Fin p → Fin (2 * (2 * half) + 3)) (frame : Fin p → Fin (3 * radius + 1) → Sym),
      let description := trailingOriginalWriteLateFrame symbolCode frame
      trailingOriginalFixedOutsideBinaryDescriptions M coins T K unit q radius hb words initial v j
        outside reference blank symbolCode (some key) = some description ∧
      ∀ i : Fin κ,
        let start := labelWindowStart (sampleBeforePops loc outside unit i) (2 * half)
          (unit * (2 * half) ^ rateChildDepth v) (sampleInheritedRate loc outside i) j.val (labels i).val
        coreMatchesWindow (trailingOriginalLateBinaryDecoder M coins S N T q D ((2 * half) ^ H)
          readControl readSymbol) m i description ((4 * p * β + κ + 4) * radius)
          (m / den) (errorCap v.1) (List.ofFn (words i)) start := by
  intro loc full global q m root lo radius hit mode
  have qPositive : 0 < q := Nat.mul_pos hb unitPos
  have population (l : Nat) (i : Fin κ) :
      q ≤ global l i ∧ global l i ≤ 3 * q :=
    trailing_original_sample_pop_table_quarters unit full swing l i
  obtain ⟨_final, rows, _observed, parent, past, key, atParent, descriptionPaid, gross,
    advice, advicePaid, allGuesses⟩ :=
    trailing_original_capped_after_first_matches_packed_selection M coins T K q D den S leafExp
      words global errorCap initial hP qPositive hD hDen zero large sourceSize extent dyadicRoof
      arityRoof leafSize leafExponent leafDiv population queryWidth covered v j blank controlCode
      symbolCode readControl readSymbol controlInverse symbolInverse hit mode
  let origin (i : Fin p) :=
    trailingOriginalStripLeft (b := 2 * half) radius (parent.work.header.heads i) (key i)
  let frame (i : Fin p) (k : Fin (3 * radius + 1)) :=
    (parent.work.tape (trailingOriginalAbsoluteStripCell origin (i, k))).getD blank
  let description := trailingOriginalWriteLateFrame symbolCode frame
  have parentRun :
      runTrailingToReply M (trailingOriginalFixedOutsideCommands T unit q words loc outside (labels, finer))
        coins root K (trailingInitial initial) = some (parent, past) := atParent
  have identified :
      trailingOriginalFixedOutsideBinaryDescriptions M coins T K unit q radius hb words initial v j
        outside reference blank symbolCode (some key) = some description :=
    trailing_original_fixed_outside_binary_family_after M coins T K unit q radius qPositive hb
      words initial v j outside reference (labels, finer) blank symbolCode key parentRun
  refine ⟨key, frame, identified, ?_⟩
  intro i
  obtain ⟨guess, binary, sameGuess⟩ := allGuesses i
  exact trailing_original_actual_guess_matches_sample_triangle unit unitPos hb swing leafDiv queryWidth
    words v j outside labels finer
    (trailingOriginalLateBinaryDecoder M coins S N T q D ((2 * half) ^ H) readControl readSymbol)
    i description advice ((4 * p * β + κ + 4) * radius) (m / den) (errorCap v.1)
    descriptionPaid advicePaid guess (beforeQueryActualWholeTuples lo q (m / 64) rows) binary sameGuess gross

end TwoTapes.TrailingInput
