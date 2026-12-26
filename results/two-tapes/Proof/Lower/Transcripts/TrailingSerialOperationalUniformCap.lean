module

public import TrailingSerialLiteralAbsoluteReplyWindow
public import FairPrefixMaskTabulate
public import FairRationalPremeasure

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder FairPrefixMasks

/-- True selected input/cutoff instance, rather than an externally provided
predicate or an assumed probability. -/
structure SerialCorrectTest (p : Nat) (Q Cmd Sym Reply : Type) where
  source : CommandSchedule Cmd
  ordinal : Nat
  start : TrailingState p Q Sym Cmd
  truth : Reply

noncomputable def serialCorrectMask {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply)
    (K : Nat) : Mask K :=
  tabulatePrefix K (fun x => @decide
    (trailingSerialLiteralAbsoluteReplyAtCap M t.source x t.ordinal K t.start = some t.truth)
      (Classical.propDecidable _))

theorem serialCorrectMask_eval {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply)
    (K : Nat) (x : Nat → Bool) :
    eval (serialCorrectMask M t K) x 0 = true ↔
      trailingSerialLiteralAbsoluteReplyAtCap M t.source x t.ordinal K t.start = some t.truth := by
  classical
  unfold serialCorrectMask
  rw [eval_tabulatePrefix_of_locality]
  · exact @decide_eq_true_iff _ (Classical.propDecidable _)
  · intro a b same
    rw [trailing_serial_literal_absolute_reply_prefix M t.source a b t.ordinal K t.start same]

private theorem ratWeight_le_of_inclusion {n : Nat} (m p : Mask n)
    (incl : ∀ x : Nat → Bool, eval m x 0 = true → eval p x 0 = true) :
    ratWeight m ≤ ratWeight p := by
  unfold ratWeight
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, Rat.div_def, Rat.div_def]
  have denom : (0 : Rat) < ((2^n : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos n)
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.intCast_le_intCast.mpr (Int.ofNat_le.mpr
      (count_le_of_eval_inclusion m p incl)))
    (Rat.le_of_lt (Rat.inv_pos.mpr denom))

/-- Monotonicity uses only the literal fixed-cut persistence theorem
and exact same-denominator prefix refinement. -/
theorem serialCorrectMask_ratWeight_mono {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (t : SerialCorrectTest p Q Cmd Sym Reply)
    (K L : Nat) (h : K ≤ L) :
    ratWeight (serialCorrectMask M t K) ≤ ratWeight (serialCorrectMask M t L) := by
  rw [← ratWeight_lift h (serialCorrectMask M t K)]
  apply ratWeight_le_of_inclusion
  intro x accepted
  rw [eval_liftTo] at accepted
  exact (serialCorrectMask_eval M t L x).mpr
    (trailing_serial_literal_absolute_reply_window M t.source x x t.ordinal K L t.start
      h (fun _ _ => rfl) ((serialCorrectMask_eval M t K x).mp accepted))

/-- Simultaneous strict finite correct-reply targets at one actual cap.
The caller can also require that the cap dominate an earlier budget. -/
theorem serialCorrectMask_exists_uniform_cap {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply)
    (tests : List (SerialCorrectTest p Q Cmd Sym Reply))
    (target : SerialCorrectTest p Q Cmd Sym Reply → Rat) (minCap : Nat)
    (observed : ∀ t ∈ tests, ∃ K, target t < ratWeight (serialCorrectMask M t K)) :
    ∃ L, minCap ≤ L ∧ ∀ t ∈ tests, target t < ratWeight (serialCorrectMask M t L) := by
  have preserve (t : SerialCorrectTest p Q Cmd Sym Reply) (K L : Nat) (h : K ≤ L)
      (ok : target t < ratWeight (serialCorrectMask M t K)) :
      target t < ratWeight (serialCorrectMask M t L) := by
    apply Rat.not_le.mp
    intro fail
    exact Rat.not_le.mpr ok (Rat.le_trans (serialCorrectMask_ratWeight_mono M t K L h) fail)
  induction tests with
  | nil =>
      exact ⟨minCap, Nat.le_refl _, fun _ ht => (List.not_mem_nil ht).elim⟩
  | cons t ts ih =>
      obtain ⟨K, head⟩ := observed t (List.mem_cons_self)
      obtain ⟨L, low, tail⟩ := ih (fun u hu => observed u (List.mem_cons_of_mem _ hu))
      refine ⟨max K L, Nat.le_trans low (Nat.le_max_right _ _), ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact preserve _ _ _ (Nat.le_max_left _ _) head
      · exact preserve _ _ _ (Nat.le_max_right _ _) (tail u hu)

end TwoTapes.TrailingInput
