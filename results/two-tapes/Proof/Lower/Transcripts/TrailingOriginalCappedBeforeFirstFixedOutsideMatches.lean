module

public import TrailingEarlyCoreDecoder
public import TrailingOriginalLateUniformAdviceReserve
public import TrailingOriginalFixedOutsideBinaryDescriptions
public import StagedOriginalSampleOutsideArithmetic

import TrailingOriginalEarlySlicePopRank
import TrailingOriginalEarlyWireReserve
import TrailingOriginalActualGuessTriangleErrors
import TrailingOriginalSamplePopQuarters

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.DecoderWindowCore

/-- A genuinely retained before-first original run uses the one fixed
all-test reply description. Its separate finite advice lists only the
local counts of the very same actual joined label sample. Every
decoded proposal is compared with the literal original loaded word
at the true triangular start, never against an all-test truth source. -/
theorem trailing_original_capped_before_first_matches_fixed_outside_windows
    {p κ N half H r β c : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K unit D den S leafExp : Nat)
    (words : Fin κ → Fin N → Bool) (errorCap : Fin H → Nat)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (unitPos : 0 < unit) (hb : 0 < 2 * half) (swing : H * r ≤ 2 * half)
    (hD : 0 < D) (hDen : 0 < den)
    (large : originalLateAdviceThreshold p κ c den ≤ S) (sourceSize : N = 2 ^ S)
    (leafSize : 4 * ((2 * half) * unit) = 2 ^ leafExp) (leafExponent : S / 2 ≤ leafExp)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N) (covered : N + N ≤ T)
    (v : Parent (2 * half) H) (j : Fin (2 * half))
    (outside : OutsideLabelSample (Fin κ → Fin r) (actualRateParentLocation half H hb v))
    (reference : LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v + 1))
    (labels : Fin κ → Fin r)
    (finer : Fin (2 * half) → LabelTreeSample half (Fin κ → Fin r) (rateChildDepth v))
    (blank : Sym) (symbolCode : Sym → BitVec β) :
    let loc := actualRateParentLocation half H hb v
    let full := joinLabelSample loc (outside, (labels, finer))
    let global := samplePopTable unit full
    let q := (2 * half) * unit
    let m := childWidth (2 * half) H (4 * q) v.1
    let root := parentStart (2 * half) H (4 * q) N v
    let _lo := root + j.val * m
    let radius := D * m
    trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial v j →
    trailingOriginalCappedConsultCase M coins T K q words global initial v j = some .beforeFirst →
    ∃ tuples : Fin (m / 64) → Fin κ → Bool,
      trailingOriginalFixedOutsideBinaryDescriptions M coins T K unit q radius hb words initial v j
        outside reference blank symbolCode none = some (earlyReplyDescription tuples) ∧
      ∀ i : Fin κ,
        let start := labelWindowStart (sampleBeforePops loc outside unit i) (2 * half)
          (unit * (2 * half) ^ rateChildDepth v) (sampleInheritedRate loc outside i) j.val (labels i).val
        coreMatchesWindow (beforeQueryCoreDecoder (S + 2) q) m i (earlyReplyDescription tuples)
          ((4 * p * β + κ + 4) * radius) (m / den) (errorCap v.1) (List.ofFn (words i)) start := by
  intro loc full global q m root lo radius hit mode
  let leafRows := (2 * half) ^ rateChildDepth v
  let first := v.2.val * ((2 * half) * leafRows) + j.val * leafRows
  have qPositive : 0 < q := Nat.mul_pos hb unitPos
  have leafPositive : 0 < 4 * q := Nat.mul_pos (by decide) qPositive
  have widthEq : m = leafRows * (4 * q) := rfl
  have mPositive : 0 < m := by
    rw [widthEq]
    exact Nat.mul_pos (Nat.pow_pos hb) leafPositive
  have relRadius : m ≤ radius := by
    change m ≤ D * m
    calc
      _ = 1 * m := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hD
  have fullDiv : 64 ∣ m := by
    rw [widthEq]
    exact Nat.dvd_mul_left_of_dvd leafDiv leafRows
  have scale : m = 64 * (m / 64) := by
    have d := Nat.div_add_mod' m 64
    have rem := Nat.mod_eq_zero_of_dvd fullDiv
    omega
  have loEq : lo = N + first * (4 * q) := by
    change N + v.2.val * ((2 * half) * m) + j.val * m =
      N + (v.2.val * ((2 * half) * leafRows) + j.val * leafRows) * (4 * q)
    rw [widthEq, Nat.add_mul]
    simp only [Nat.mul_assoc, Nat.add_assoc]
  have population (l : Nat) (i : Fin κ) :
      q ≤ global l i ∧ global l i ≤ 3 * q :=
    trailing_original_sample_pop_table_quarters unit full swing l i
  have valid (l : Nat) : ValidLeafCounts (4 * q) (global l) := by
    intro i
    have divQ : (4 * q) / 4 = q := by
      rw [Nat.mul_comm 4 q, Nat.mul_div_cancel _ (by decide : 0 < 4)]
    rw [divQ]
    exact population l i
  have leafLe : 4 * q ≤ N := by
    rw [← queryWidth]
    calc
      _ = 1 * (4 * q) := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_pos hb)
  have widthBits : 2 ^ (S + 2) = 4 * N := by
    rw [show S + 2 = (S + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ, ← sourceSize]
    omega
  have fits (l : Fin leafRows) (i : Fin κ) :
      global (first + l.val) i < 2 ^ (S + 2) := by
    rw [widthBits]
    have upper := (population (first + l.val) i).2
    omega
  obtain ⟨tuples, fixed, accurate⟩ :=
    trailing_original_capped_before_first_has_fixed_tuple_description M coins T K q D β den
      words global errorCap initial zero queryWidth covered v j hit mode
  let description := earlyReplyDescription tuples
  let fields (l : Fin leafRows) := global (first + l.val)
  let advice := encodeEarlyLeafCounts (S + 2) fields fits
  have legal : (κ * (S + 2)) * den ≤ 4 * q := by
    rw [leafSize]
    exact trailing_original_early_uniform_leaf_wire_reserve p κ c den S leafExp large leafExponent
  have advicePaid : advice.length ≤ m / den := by
    rw [widthEq]
    exact early_leaf_count_advice_fits_rate (S + 2) (4 * q) den hDen fields fits legal
  have exactWire := early_reply_description_exact_wire tuples
  have descriptionPaid : description.length ≤ (4 * p * β + κ + 4) * radius := by
    change (earlyReplyDescription tuples).length ≤ _
    rw [exactWire.2.1]
    exact trailing_original_early_description_fits_same_budget p κ β m radius mPositive relRadius
  have descriptionIn : trailingOriginalFixedOutsideBinaryDescriptions M coins T K unit q radius hb
      words initial v j outside reference blank symbolCode none = some description := by
    calc
      _ = (trailingOriginalFixedBeforeFirstTuples M coins T K q words initial v j).map
            earlyReplyDescription :=
        trailing_original_fixed_outside_binary_family_before M coins T K unit q radius hb words
          initial v j outside reference blank symbolCode
      _ = _ := congrArg (fun value => value.map earlyReplyDescription) fixed
  have allGuesses := before_query_core_decodes_real_bits_and_offsets (S + 2) q m leafRows N first
    qPositive widthEq scale global valid fits description tuples exactWire.2.2
  refine ⟨tuples, descriptionIn, ?_⟩
  intro i
  obtain ⟨guess, binary, selected⟩ := allGuesses i
  let query := sourceLeafCommand global N (4 * q)
  have sameGuess (k : Fin (m / 64)) :
      (guess.offsets k).val = sourcePopRank query i lo (selectedStage q (m / 64) k) ∧
      guess.proposed k = tuples k i := by
    have exactOffset := trailing_original_early_selected_slice_same_pop_rank query i
      (N + first * (4 * q)) m q k
    have absoluteRank :
        sourcePopRank query i (N + first * (4 * q)) (selectedStage q (m / 64) k) =
          sourcePopRank query i lo (selectedStage q (m / 64) k) :=
      congrArg (fun start => sourcePopRank query i start (selectedStage q (m / 64) k)) loEq.symm
    exact ⟨((selected k).2.trans exactOffset).trans absoluteRank, (selected k).1⟩
  exact trailing_original_actual_guess_matches_sample_triangle unit unitPos hb swing leafDiv queryWidth
    words v j outside labels finer (beforeQueryCoreDecoder (S + 2) q) i description advice
    ((4 * p * β + κ + 4) * radius) (m / den) (errorCap v.1) descriptionPaid advicePaid
    guess tuples binary sameGuess accurate

end TwoTapes.TrailingInput
