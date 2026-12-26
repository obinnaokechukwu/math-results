module

public import TrailingOriginalPaperFairRateArithmetic

@[expose] public section

/-! Remove a fixed linear allowance from the actual dyadic paper
rate after an explicit threshold, without constructing another law. -/

namespace FairRationalCut

private theorem paper_pow_two_dominates_square (e : Nat) (en : 4 ≤ e) :
    e*e ≤ 2^e := by
  induction e with
  | zero => omega
  | succ n ih =>
      by_cases old : 4 ≤ n
      · have paid := ih old
        have triple : 3*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
        have stripe : n+n+1 ≤ n*n := by omega
        calc
          (n+1)*(n+1) = n*n+n+n+1 := by
            simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc]
          _ ≤ (n*n)*2 := by omega
          _ ≤ (2^n)*2 := Nat.mul_le_mul_right 2 paid
          _ = 2^(n+1) := (Nat.pow_succ 2 n).symm
      · have n3 : n = 3 := by omega
        subst n
        decide

/-- A fixed dyadic threshold absorbs both the known T intakes and
any fixed integer multiple of T, uniformly in the physical stream. -/
theorem original_paper_dyadic_linear_allowance (A B T : Nat)
    (positive : 0 < A)
    (large : 2 ^ (2 ^ max 4 ((2*B)*A)) ≤ T) :
    let L := T.log2
    let e := L.log2
    (0 < A*e) ∧ ((B*T : Nat) : Rat) ≤ mkRat (T*(L+1) : Nat) (2*(A*e)) := by
  intro L e
  let E := max 4 ((2*B)*A)
  have Tpos : 0 < T := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large
  have Llarge : 2^E ≤ L := (Nat.le_log2 (Nat.ne_of_gt Tpos)).mpr large
  have Lpos : 0 < L := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) Llarge
  have enough : E ≤ e := (Nat.le_log2 (Nat.ne_of_gt Lpos)).mpr Llarge
  have e4 : 4 ≤ e := Nat.le_trans (Nat.le_max_left _ _) enough
  have eMass : (2*B)*A ≤ e := Nat.le_trans (Nat.le_max_right _ _) enough
  have eBound : 2^e ≤ L := (Nat.le_log2 (Nat.ne_of_gt Lpos)).mp (Nat.le_refl _)
  have denom : 0 < A*e := Nat.mul_pos positive (by omega)
  refine ⟨denom, ?_⟩
  have cross : (B*T)*(2*(A*e)) ≤ 1*(T*(L+1)) := calc
    _ = T*(((2*B)*A)*e) := by ac_rfl
    _ ≤ T*(e*e) := Nat.mul_le_mul_left T (Nat.mul_le_mul_right e eMass)
    _ ≤ T*(2^e) := Nat.mul_le_mul_left T (paper_pow_two_dominates_square e e4)
    _ ≤ T*(L+1) := Nat.mul_le_mul_left T (Nat.le_trans eBound (Nat.le_succ _))
    _ = _ := (Nat.one_mul _).symm
  have ratio := original_paper_mkRat_le_of_cross (B*T) 1 (T*(L+1)) (2*(A*e))
    (by decide) (Nat.mul_pos (by decide) denom) cross
  have invUnit : (1 : Rat)⁻¹ = 1 :=
    Rat.inv_eq_of_mul_eq_one (Rat.mul_one (1 : Rat))
  have mkUnit (n : Nat) : mkRat (n : Int) 1 = (n : Rat) := calc
    _ = ((n : Int) : Rat) / (1 : Rat) := Rat.mkRat_eq_div (n : Int) 1
    _ = ((n : Int) : Rat) := by rw [Rat.div_def, invUnit, Rat.mul_one]
    _ = _ := Rat.intCast_natCast n
  rw [mkUnit (B*T)] at ratio
  exact ratio

/-- The exact half-rate test on the same fixed word fits into the
original t+T strict rate test, with no second expected-time bound. -/
theorem original_paper_raw_half_rate_test (A T : Nat) (positive : 0 < A)
    (large : 2 ^ (2 ^ max 4 (2*A)) ≤ T) (t : Rat) :
    let L := T.log2
    let d := A*L.log2
    t < mkRat (T*(L+1) : Nat) (2*d) →
      t+(T : Rat) < mkRat (T*(L+1) : Nat) d := by
  intro L d below
  have timesOne : 2 ^ (2 ^ max 4 ((2*1)*A)) ≤ T := by
    simpa only [Nat.mul_one] using large
  obtain ⟨_denom, bound⟩ := original_paper_dyadic_linear_allowance A 1 T positive timesOne
  let h := mkRat (T*(L+1) : Nat) (2*d)
  have NatBelow : (T : Rat) ≤ h := by simpa only [Nat.one_mul] using bound
  have two : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
  have doubled : h+h = mkRat (T*(L+1) : Nat) d := calc
    _ = (1+1)*h := by simp only [Rat.add_mul, Rat.one_mul]
    _ = (2 : Rat)*h := congrArg (fun a : Rat => a*h) two.symm
    _ = mkRat ((2 : Int) * (T*(L+1) : Nat)) (2*d) := by
      change mkRat 2 1 * mkRat (T*(L+1) : Nat) (2*d) = _
      rw [Rat.mkRat_mul_mkRat, Nat.one_mul]
    _ = _ := Rat.mkRat_mul_left (a := 2) (by decide)
  have strict : t+(T : Rat) < h+(T : Rat) := Rat.add_lt_add_right.mpr below
  have le : h+(T : Rat) ≤ h+h := Rat.add_le_add_left.mpr NatBelow
  rw [← doubled]
  exact Rat.not_le.mp (fun bad => (Rat.not_le.mpr strict) (Rat.le_trans le bad))

end FairRationalCut
