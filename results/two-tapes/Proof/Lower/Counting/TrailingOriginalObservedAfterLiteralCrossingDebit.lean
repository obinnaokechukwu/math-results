module

public import TrailingOriginalObservedGrossResourceDebit
public import TrailingOriginalFirstConsultCrossingWeight

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

private theorem middle_true_weight_split_by_crossing
    {b H a : Nat} (arity : b = 4 * a) (leaf : Nat)
    (good crossing : Parent b H → Fin b → Prop) :
    middleTrueWeight arity leaf good ≤ middleTrueWeight arity leaf crossing +
      middleTrueWeight arity leaf (fun v j => good v j ∧ ¬ crossing v j) := by
  classical
  unfold middleTrueWeight
  rw [← middle_child_sum_add]
  apply middle_child_sum_mono
  intro v j
  by_cases g : good v j <;> by_cases c : crossing v j <;> simp [g, c]

/-- The same completed, bounded original run pays its true physical
gross-accuracy debit, including the cost of discarding the literal
first-query-consultation crossing. No legacy classifier equality or
rare event is assumed. -/
theorem trailing_original_observed_gross_debit_after_literal_first_consult
    {p κ N b H a : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (arity : b = 4 * a) (branch : 2 ≤ b)
    (positive : 0 < q) (dPositive : 0 < D) (depth : H ≤ D)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T)
    (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat) (errorCap : Fin H → Nat)
    (initial : ReplayState p Q Sym) {last : TrailingState p Q Sym (StoreTuple κ)}
    {rows : List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))}
    (observed : runTrailingToReply M
      (paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q)))
      coins T K (trailingInitial initial) = some (last, rows)) :
    let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
    let measured := trailingOriginalMeasuredVisits M source coins T K observed
    let r := TwoTapes.LowerOverlap.toReplyCuts measured
    let ρ := TwoTapes.LowerOverlap.actualResourceOverlap measured b H (4 * q) N
    let gross := trailingObservedGrossAccurateChild (b := b) q words global errorCap rows
    let overlapDen := (4 * den) * (p * β + 1)
    let crossing := trailingOriginalFirstConsultCrosses (b := b) (H := H) rows (4 * q) N N
    middleTrueWeight arity (4 * q) gross ≤
      ((2 + overlapDen * p) * rows.length + N * H / b) +
        middleTrueWeight arity (4 * q) (fun v j =>
          (gross v j ∧ threeCheap r (4 * q) N D overlapDen ρ v j) ∧ ¬ crossing v j) := by
  intro source measured r ρ gross overlapDen crossing
  let good (v : Parent b H) (j : Fin b) := gross v j ∧ threeCheap r (4 * q) N D overlapDen ρ v j
  let cost := (2 + overlapDen * p) * rows.length
  have pre : middleTrueWeight arity (4 * q) gross ≤ cost + middleTrueWeight arity (4 * q) good :=
    trailing_original_observed_gross_resource_debit M coins T K q D β den arity branch positive
      dPositive depth queryWidth covered words global errorCap initial observed
  have bpos : 0 < b := Nat.lt_of_lt_of_le (by decide : 0 < 2) branch
  have budget : middleTrueWeight arity (4 * q) crossing ≤ N * H / b :=
    trailing_original_first_consult_crossing_weight_le rows (4 * q) N arity bpos queryWidth
  have split := middle_true_weight_split_by_crossing arity (4 * q) good crossing
  calc
    _ ≤ cost + middleTrueWeight arity (4 * q) good := pre
    _ ≤ cost + (middleTrueWeight arity (4 * q) crossing +
        middleTrueWeight arity (4 * q) (fun v j => good v j ∧ ¬ crossing v j)) :=
      Nat.add_le_add_left split cost
    _ ≤ cost + (N * H / b + middleTrueWeight arity (4 * q)
        (fun v j => good v j ∧ ¬ crossing v j)) :=
      Nat.add_le_add_left (Nat.add_le_add_right budget _) cost
    _ = _ := (Nat.add_assoc _ _ _).symm

end TwoTapes.TrailingInput
