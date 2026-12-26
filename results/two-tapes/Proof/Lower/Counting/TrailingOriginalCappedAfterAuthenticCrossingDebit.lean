module

public import TrailingOriginalObservedAfterLiteralCrossingDebit
public import TrailingOriginalCappedAuthenticNoncrossing

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

/-- Original capped gross-resource inequality using the authentic
first-consultation position. A missing bounded observation contributes
no gross-accurate child and is still billed at the original cap. A
completed observation uses its very same reply, cut and scan rows. -/
theorem trailing_original_capped_gross_resource_after_authentic_crossing
    {p κ N b H a : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool)) (coins : CoinTable)
    (T K q D β den : Nat) (arity : b = 4 * a) (branch : 2 ≤ b)
    (positive : 0 < q) (dPositive : 0 < D) (depth : H ≤ D)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T)
    (words : Fin κ → Fin N → Bool) (global : Nat → Fin κ → Nat) (errorCap : Fin H → Nat)
    (initial : ReplayState p Q Sym) :
    let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
    let charge := trailingCappedMeasuredCost M source coins T K (trailingInitial initial)
    let gross := trailingActualCappedGrossAccurate M coins T K q words global errorCap initial
    let hit := trailingOriginalCappedCheapNoncrossing M coins T K q D β den words global errorCap initial
    middleTrueWeight arity (4 * q) gross ≤
      ((2 + ((4 * den) * (p * β + 1)) * p) * charge + N * H / b) +
        middleTrueWeight arity (4 * q) hit := by
  intro source charge gross hit
  cases actual : runTrailingToReply M source coins T K (trailingInitial initial) with
  | none =>
    have empty : gross = fun _ _ => False := by
      funext v j
      apply propext
      constructor
      · rintro ⟨_, _, found, _⟩
        have impossible := actual.symm.trans found
        cases impossible
      · exact False.elim
    have zero : middleTrueWeight (H := H) arity (4 * q) (fun _ _ => False) = 0 := by
      simp only [middleTrueWeight, ite_false, middleChildSum, sumFin_const, Nat.mul_zero]
    rw [empty, zero]
    exact Nat.zero_le _
  | some completed =>
    rcases completed with ⟨last, rows⟩
    let realGross := trailingObservedGrossAccurateChild (b := b) q words global errorCap rows
    let measured := trailingOriginalMeasuredVisits M source coins T K actual
    let r := TwoTapes.LowerOverlap.toReplyCuts measured
    let ρ := TwoTapes.LowerOverlap.actualResourceOverlap measured b H (4 * q) N
    let realGood (v : Parent b H) (j : Fin b) :=
      (realGross v j ∧ threeCheap r (4 * q) N D ((4 * den) * (p * β + 1)) ρ v j) ∧
        ¬ trailingOriginalFirstConsultCrosses rows (4 * q) N N v j
    have grossEq : gross = realGross := by
      funext v j
      apply propext
      constructor
      · rintro ⟨last', rows', found, h⟩
        have equal : rows = rows' := congrArg Prod.snd (Option.some.inj (actual.symm.trans found))
        subst rows'
        exact h
      · intro h
        exact ⟨last, rows, actual, h⟩
    have goodEq : hit = realGood := by
      funext v j
      apply propext
      constructor
      · rintro ⟨last', rows', found, h⟩
        have pair := Option.some.inj (actual.symm.trans found)
        have states : last = last' := congrArg Prod.fst pair
        have reports : rows = rows' := congrArg Prod.snd pair
        subst last'
        subst rows'
        exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
      · intro h
        exact ⟨last, rows, actual, ⟨h.1.1, h.2⟩, h.1.2⟩
    have paid : charge = rows.length := by
      unfold charge trailingCappedMeasuredCost
      rw [actual]
    rw [grossEq, goodEq, paid]
    exact trailing_original_observed_gross_debit_after_literal_first_consult M coins T K q D β den
      arity branch positive dPositive depth queryWidth covered words global errorCap initial actual

end TwoTapes.TrailingInput
