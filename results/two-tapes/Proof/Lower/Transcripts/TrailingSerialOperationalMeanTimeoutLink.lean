module

public import TrailingSerialOperationalFixedWord
public import TrailingSerialTimeoutBudget
public import AdaptiveInitCubeMaskSemantics

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder TwoTapes.AdaptiveCube FairPrefixMasks

/-- The enumerator used by the physical capped mean agrees exactly with
the genuine finite chronological word census, preserving all multiplicity. -/
theorem sumPrefix_eq_original_word_sum (n : Nat) (f : (Nat → Bool) → Nat) :
    sumPrefix n f = ((words n).map (fun w => f (readAt w))).sum := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      have head (b : Bool) (w : List Bool) : readAt (b :: w) = prependBit b (readAt w) := by
        funext j
        cases j <;> rfl
      simp only [sumPrefix, words, List.map_append, List.sum_append_nat, List.map_map, Function.comp_def, head, ih]

theorem serialClippedRuntimeMeanRat_eq_word_sum
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut K : Nat) (s : TrailingState p Q Sym Cmd) :
    serialClippedRuntimeMeanRat M source cut K s =
      mkRat (((words K).map (fun w =>
        match runTrailingSerialToReply M source (readAt w) cut K 0 s with
        | none => K
        | some out => out.2.length)).sum) (2^K) := by
  unfold serialClippedRuntimeMeanRat
  rw [sumPrefix_eq_original_word_sum]
  let natPay : List Bool → Nat := fun w =>
    match runTrailingSerialToReply M source (readAt w) cut K 0 s with
    | none => K
    | some out => out.2.length
  let intPay : List Bool → Int := fun w =>
    match runTrailingSerialToReply M source (readAt w) cut K 0 s with
    | none => Int.ofNat K
    | some out => Int.ofNat out.2.length
  have one (w : List Bool) : Int.ofNat (natPay w) = intPay w := by
    unfold natPay intPay
    cases runTrailingSerialToReply M source (readAt w) cut K 0 s <;> rfl
  have all (ws : List (List Bool)) :
      Int.ofNat ((ws.map natPay).sum) = (ws.map intPay).sum := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
        change Int.ofNat (natPay w + (ws.map natPay).sum) = intPay w + (ws.map intPay).sum
        calc
          Int.ofNat (natPay w + (ws.map natPay).sum) =
              Int.ofNat (natPay w) + Int.ofNat ((ws.map natPay).sum) := rfl
          _ = intPay w + (ws.map intPay).sum := by rw [one w, ih]
  change mkRat (Int.ofNat (((words K).map natPay).sum)) (2^K) =
    mkRat (((words K).map intPay).sum) (2^K)
  rw [all]

/-- The true operational upper mean proves the exact integer finite
budget needed for the timeout loss theorem. -/
theorem serialClippedRuntimeMeanRat_le_integer_iff
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut K B : Nat) (s : TrailingState p Q Sym Cmd) :
    serialClippedRuntimeMeanRat M source cut K s ≤ (B : Rat) ↔
      sumPrefix K (fun x =>
        match runTrailingSerialToReply M source x cut K 0 s with
        | none => K
        | some out => out.2.length) ≤ B * 2^K := by
  let T := sumPrefix K (fun x =>
    match runTrailingSerialToReply M source x cut K 0 s with
    | none => K
    | some out => out.2.length)
  change mkRat (Int.ofNat T) (2^K) ≤ (B : Rat) ↔ T ≤ B * 2^K
  have cross : (B : Rat) < mkRat (Int.ofNat T) (2^K) ↔ B * 2^K < T := by
    rw [Rat.mkRat_eq_div]
    change (B : Rat) < (T : Rat) / ((2^K : Nat) : Rat) ↔ _
    rw [Rat.lt_div_iff (Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos K)), ← Rat.natCast_mul]
    exact Rat.natCast_lt_natCast
  exact ⟨fun h => Nat.not_lt.mp (fun contrary => Rat.not_lt.mpr h (cross.mpr contrary)),
    fun h => Rat.not_lt.mp (fun contrary => Nat.not_lt.mpr h (cross.mp contrary))⟩

/-- A genuine finite loss bound deduced directly from the operational
mean hypothesis on the same original capped serial machine. -/
theorem serialTimeoutFlag_scaled_count_of_operational_mean
    {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut K A B : Nat) (s : TrailingState p Q Sym Cmd)
    (positive : 0 < K) (deep : A*B ≤ K)
    (bound : serialClippedRuntimeMeanRat M source cut K s ≤ (B : Rat)) :
    A * count (tabulatePrefix K (serialTimeoutFlag M source cut 0 s K)) ≤ 2^K := by
  exact serialTimeoutFlag_scaled_count_of_budget M source cut 0 K K A B s positive deep
    ((serialClippedRuntimeMeanRat_le_integer_iff M source cut K B s).mp bound)

end TwoTapes.TrailingInput
