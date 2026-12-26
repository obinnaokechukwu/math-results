module

public import TrailingSerialOperationalUniformCap
public import FairPrefixMaskOriginalWordCensus
public import AdaptiveInitFiniteOutcomeListLaw

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube FairPrefixMasks

/-- Exact finite original word-test predicate: literal absolute selector on
the genuine chronological list reader, with no timeout counted correct. -/
noncomputable def literalSerialCorrectAtCapWord {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply)
    (K : Nat) (w : List Bool) : Bool :=
  @decide ((runTrailingSerialToReply M t.source (readAt w) (t.ordinal+1) K 0 t.start).bind
      (fun result => trailingAbsoluteReplyAt result.2 t.ordinal) = some t.truth)
      (Classical.propDecidable _)

theorem serialCorrectMask_ratWeight_eq_literal_countOn {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply) (K : Nat) :
    ratWeight (serialCorrectMask M t K) =
      mkRat (countOn (literalSerialCorrectAtCapWord M t K) (words K)) (2^K) := by
  unfold ratWeight
  rw [count_eq_original_word_filter]
  change mkRat (countOn (fun w => eval (serialCorrectMask M t K) (readAt w) 0) (words K)) (2^K) = _
  have same := countOn_congr_on
    (fun w => eval (serialCorrectMask M t K) (readAt w) 0)
    (literalSerialCorrectAtCapWord M t K) (words K) (by
      intro w _
      apply Bool.eq_iff_iff.mpr
      change eval (serialCorrectMask M t K) (readAt w) 0 = true ↔
        literalSerialCorrectAtCapWord M t K w = true
      rw [serialCorrectMask_eval]
      unfold literalSerialCorrectAtCapWord trailingSerialLiteralAbsoluteReplyAtCap
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).symm)
  rw [same]

private theorem mkRat_lt_mkRat_iff_nat_cross (a b c d : Nat)
    (hb : 0 < b) (hd : 0 < d) :
    mkRat a b < mkRat c d ↔ a*d < c*b := by
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  change (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) ↔ _
  rw [Rat.lt_div_iff (Rat.natCast_lt_natCast.mpr hd)]
  have move : ((a : Rat) / (b : Rat)) * (d : Rat) = ((a*d : Nat) : Rat) / (b : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.natCast_mul, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc]
  rw [move, Rat.div_lt_iff (Rat.natCast_lt_natCast.mpr hb), ← Rat.natCast_mul]
  exact Rat.natCast_lt_natCast

/-- Bridge the rational cap threshold to the actual strict integer
cross-multiplied threshold accepted by the finite margin layer. -/
theorem serialCorrectMask_ratWeight_gt_iff_literal_countOn_cross
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply)
    (K num den : Nat) (hd : 0 < den) :
    mkRat num den < ratWeight (serialCorrectMask M t K) ↔
      num*2^K < countOn (literalSerialCorrectAtCapWord M t K) (words K) * den := by
  rw [serialCorrectMask_ratWeight_eq_literal_countOn]
  exact mkRat_lt_mkRat_iff_nat_cross _ _ _ _ hd (Nat.two_pow_pos K)

/-- Same finite indexed tests, one common cap above minCap; exact integer
margin, not a premise about any measure. -/
theorem literal_countOn_cross_exists_uniform_cap
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (tests : List (SerialCorrectTest p Q Cmd Sym Reply))
    (num den minCap : Nat) (hd : 0 < den)
    (observed : ∀ t ∈ tests, ∃ K,
      num*2^K < countOn (literalSerialCorrectAtCapWord M t K) (words K) * den) :
    ∃ L, minCap ≤ L ∧ ∀ t ∈ tests,
      num*2^L < countOn (literalSerialCorrectAtCapWord M t L) (words L) * den := by
  obtain ⟨L, low, all⟩ := serialCorrectMask_exists_uniform_cap M tests
    (fun _ => mkRat num den) minCap (by
      intro t ht
      obtain ⟨K, good⟩ := observed t ht
      exact ⟨K,(serialCorrectMask_ratWeight_gt_iff_literal_countOn_cross M t K num den hd).mpr good⟩)
  exact ⟨L,low,fun t ht =>
    (serialCorrectMask_ratWeight_gt_iff_literal_countOn_cross M t L num den hd).mp (all t ht)⟩

end TwoTapes.TrailingInput
