module

public import TrailingSerialCappedChargePrefixTotal

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder FairPrefixMasks

/-- Under a clipped mean budget B, one can make the finite timeout
count at most 1/A of the finite sample by taking K ≥ A * B. The
integer inequality has no assumption or conclusion about a measure. -/
theorem serialTimeoutFlag_scaled_count_of_budget
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset K n A B : Nat) (s : TrailingState p Q Sym Cmd)
    (positive : 0 < K) (deep : A * B ≤ K)
    (budget : sumPrefix n (fun x =>
      match runTrailingSerialToReply M source x cut K offset s with
      | none => K
      | some out => out.2.length) ≤ B * 2 ^ n) :
    A * count (tabulatePrefix n (serialTimeoutFlag M source cut offset s K)) ≤ 2 ^ n := by
  let c := count (tabulatePrefix n (serialTimeoutFlag M source cut offset s K))
  have h : K * c ≤ B * 2^n :=
    Nat.le_trans (serialCappedCharge_prefix_total M source cut offset K n s).2 budget
  change A * c ≤ 2^n
  refine Nat.le_of_mul_le_mul_left ?_ positive
  calc
    K * (A * c) = A * (K * c) := Nat.mul_left_comm K A c
    _ ≤ A * (B * 2^n) := Nat.mul_le_mul_left A h
    _ = (A * B) * 2^n := (Nat.mul_assoc _ _ _).symm
    _ ≤ K * 2^n := Nat.mul_le_mul_right _ deep

end TwoTapes.TrailingInput
