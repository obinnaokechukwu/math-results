module

public import TrailingOriginalSerialJointOutcomeMask
public import TrailingOriginalOrdinaryStandardFairReportLaw

@[expose] public section

/-! One standard fair measure of one actual capped serial output
event is the original chronological word census. -/

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.AdaptiveCube FairPrefixMasks FairRationalCut

private theorem original_whole_mkRat_lt_nat_cross (a b c d : Nat)
    (hb : 0 < b) (hd : 0 < d) :
    mkRat a b < mkRat c d ↔ a*d < c*b := by
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  change (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) ↔ _
  rw [Rat.lt_div_iff (Rat.natCast_lt_natCast.mpr hd)]
  have move : ((a : Rat) / (b : Rat)) * (d : Rat) = ((a*d : Nat) : Rat) / (b : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.natCast_mul, Rat.mul_assoc, Rat.mul_comm ((b : Rat)⁻¹), ← Rat.mul_assoc]
  rw [move, Rat.div_lt_iff (Rat.natCast_lt_natCast.mpr hb), ← Rat.natCast_mul]
  exact Rat.natCast_lt_natCast

theorem trailing_original_serial_joint_outcome_standard_census
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut K factor : Nat) (positive : 0 < factor) (s : TrailingState p Q Sym Cmd)
    (accept : Option (TrailingState p Q Sym Cmd × List (TrailingReport p Cmd Reply)) → Bool)
    (paid : originalOrdinaryFairRationalValue (mkRat (1 : Nat) factor) <
      originalOrdinaryStandardFair {x | accept (runTrailingSerialToReply M source x cut K 0 s) = true}) :
    2^K ≤ factor * countOn (fun w => accept
      (runTrailingSerialToReply M source (readAt w) cut K 0 s)) (words K) := by
  obtain ⟨mask,seen,census⟩ :=
    trailing_original_serial_joint_outcome_finite_mask M source cut K s accept
  have event : {x | accept (runTrailingSerialToReply M source x cut K 0 s) = true} =
      originalOrdinaryMaskSet mask := by
    ext x
    change accept (runTrailingSerialToReply M source x cut K 0 s) = true ↔
      eval mask x 0 = true
    rw [seen]
  rw [event] at paid
  have lower := (original_ordinary_standard_mask_lower_iff mask (mkRat (1 : Nat) factor)).mpr
    (Or.inr paid)
  rw [rationalMaskOuterCost_mask] at lower
  change mkRat (1 : Nat) factor < mkRat (count mask) (2^K) at lower
  have strict := (original_whole_mkRat_lt_nat_cross 1 factor (count mask) (2^K)
    positive (Nat.two_pow_pos K)).mp lower
  rw [Nat.one_mul, census] at strict
  exact Nat.le_trans (Nat.le_of_lt strict) (Nat.le_of_eq (Nat.mul_comm _ _))

end TwoTapes.TrailingInput
