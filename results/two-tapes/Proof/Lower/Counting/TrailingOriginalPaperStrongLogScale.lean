module

public import ExactLowerHorizonScale

@[expose] public section

/-! Sharper final arithmetic using the existing branch-scale surplus
already imposed by the reciprocal horizon. No new horizon threshold. -/

namespace TwoTapes.WindowList

private theorem original_rate_horizon_two (T : Nat) (size : 2 ≤ horizonS T) : 2 ≤ T := by
  by_cases clear : 2 ≤ T
  · exact clear
  · have zero : T / 2 = 0 := by omega
    change 2 ≤ Nat.log2 (T / 2) at size
    rw [zero, Nat.log2_zero] at size
    omega

private theorem original_twice_product_le_dyadic (k : Nat) :
    7 ≤ k → (2 * k) * (k + 1) ≤ (2 : Nat) ^ k := by
  induction k with
  | zero =>
    intro impossible
    omega
  | succ k ih =>
    intro atLeast
    by_cases first : k = 6
    · subst k
      decide
    · have prev : 7 ≤ k := by omega
      have step : k + 1 + 1 ≤ 2 * k := by omega
      calc
        _ ≤ (2 * (k + 1)) * (2 * k) := Nat.mul_le_mul_left _ step
        _ = ((2 * k) * (k + 1)) * 2 := by ac_rfl
        _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right _ (ih prev)
        _ = _ := (Nat.pow_succ 2 k).symm

/-- The actual original parameters with an explicit rounding reserve.
The branch surplus is already present in the reciprocal horizon
cutoff as the term 2^(4(P+1))+1. -/
theorem lower_horizon_log_conversion_with_rounding_reserve (T p : Nat)
    (height : 2 ≤ horizonS T)
    (big : 4 * ((2 * p + 4) + 1) ≤ (horizonS T - 1).log2) :
    9 * (T * T.log2) ≤ ((256 * (2 * p + 4)) * (T.log2).log2) *
      (lowerDepth (horizonS T) p * (2 ^ horizonS T / 2)) := by
  let S := horizonS T
  let N := 2 ^ S
  let L := T.log2
  let LL := L.log2
  let e := ceilBinaryLog S
  let k := (S - 1).log2
  let P := 2 * p + 4
  let B := lowerBranchLog S p
  let H := lowerDepth S p
  have hBig : 4 * (P + 1) ≤ k := big
  have Pge : 4 ≤ P := by dsimp only [P]; omega
  have kLarge : 7 ≤ k := by omega
  have Sge : 2 ≤ S := height
  have largeT := original_rate_horizon_two T height
  have Tne : T ≠ 0 := by omega
  have round := lower_horizon_exact_rounding T largeT
  have covered : 2 * N ≤ T := round.1
  have envelope : T < 4 * N := round.2.1
  have leN : N ≤ T := by omega
  have SLeL : S ≤ L := (Nat.le_log2 Tne).mpr leN
  have TltPow : T < 2 ^ (S+2) := calc
    _ < 4 * N := envelope
    _ = _ := by rw [Nat.pow_add 2 S 2]; exact Nat.mul_comm _ _
  have LSpacing : L < S + 2 := (Nat.log2_lt Tne).mpr TltPow
  have kPow : 2 ^ k ≤ S - 1 := Nat.log2_self_le (by omega)
  have kLeLL : k ≤ LL :=
    (Nat.le_log2 (by omega : L ≠ 0)).mpr (Nat.le_trans kPow (by omega))
  have expEq : e = k + 1 := by
    unfold e ceilBinaryLog
    rw [ite_eq_right (by omega : ¬ S ≤ 1)]
  have expPositive : 0 < e := by omega
  have Bpositive : 0 < B := Nat.mul_pos (by omega : 0 < P) expPositive
  have denPositive : 0 < 2 * B := Nat.mul_pos (by decide) Bpositive
  have sixBound : 3 * (2 * B) ≤ S := calc
    _ = (6 * P) * (k + 1) := by
      change 3 * (2 * (P * e)) = _
      rw [expEq, show (6 : Nat) = 3 * 2 from rfl]
      ac_rfl
    _ ≤ (2 * k) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 ^ k := original_twice_product_le_dyadic k kLarge
    _ ≤ S := Nat.le_trans kPow (Nat.sub_le _ _)
  have deep : 3 ≤ H := (Nat.le_div_iff_mul_le denPositive).mpr sixBound
  have floorUpper : S < (H + 1) * (2 * B) :=
    (Nat.div_lt_iff_lt_mul denPositive).mp (show S / (2 * B) < H + 1 from Nat.lt_succ_self H)
  have logUpper : L ≤ (H + 1) * (2 * B) :=
    Nat.le_trans (by omega : L ≤ S + 1) (Nat.succ_le_of_lt floorUpper)
  have expTrim : 3 * e ≤ 4 * LL := by omega
  have depthTrim : 3 * (H + 1) ≤ 4 * H := by omega
  have scales : 9 * (e * (H + 1)) ≤ 16 * (LL * H) := calc
    _ = (3 * e) * (3 * (H + 1)) := by rw [show (9 : Nat) = 3 * 3 from rfl]; ac_rfl
    _ ≤ (4 * LL) * (4 * H) := Nat.mul_le_mul expTrim depthTrim
    _ = _ := by rw [show (16 : Nat) = 4 * 4 from rfl]; ac_rfl
  have strengthened : 9 * L ≤ (32 * P) * (LL * H) := calc
    _ ≤ 9 * ((H + 1) * (2 * B)) := Nat.mul_le_mul_left 9 logUpper
    _ = (2 * P) * (9 * (e * (H + 1))) := by
      change 9 * ((H + 1) * (2 * (P * e))) = _
      ac_rfl
    _ ≤ (2 * P) * (16 * (LL * H)) := Nat.mul_le_mul_left _ scales
    _ = _ := by rw [show (32 : Nat) = 2 * 16 from rfl]; ac_rfl
  have even : 2 ∣ N := by
    change (2 : Nat) ^ 1 ∣ 2 ^ S
    exact Nat.pow_dvd_pow 2 (by omega)
  have exactEven : N = 2 * (N / 2) :=
    (Nat.div_mul_cancel even).symm.trans (Nat.mul_comm _ _)
  change 9 * (T * L) ≤ ((256 * P) * LL) * (H * (N / 2))
  calc
    _ = T * (9 * L) := by ac_rfl
    _ ≤ (4 * N) * ((32 * P) * (LL * H)) :=
      Nat.mul_le_mul (Nat.le_of_lt envelope) strengthened
    _ = (4 * (2 * (N / 2))) * ((32 * P) * (LL * H)) :=
      congrArg (fun n : Nat => (4 * n) * ((32 * P) * (LL * H))) exactEven
    _ = _ := by rw [show (256 : Nat) = 4 * 2 * 32 from rfl]; ac_rfl

/-- A ceiling-side numerator and a floor-side denominator allow the
paper's continuous binary logarithms without spending another
constant. The extra numerator 1 is absorbed by the previous reserve. -/
theorem lower_horizon_log_upper_numerator_bound (T p : Nat)
    (height : 8 ≤ horizonS T)
    (big : 4 * ((2 * p + 4) + 1) ≤ (horizonS T - 1).log2) :
    T * (T.log2 + 1) ≤ ((32 * (2 * p + 4)) * (T.log2).log2) *
      (lowerDepth (horizonS T) p * (2 ^ horizonS T / 2)) := by
  let L := T.log2
  let LL := L.log2
  let P := 2 * p + 4
  let W := lowerDepth (horizonS T) p * (2 ^ horizonS T / 2)
  have h2 : 2 ≤ horizonS T := by omega
  have Tlarge := original_rate_horizon_two T h2
  have Tne : T ≠ 0 := by omega
  have covered := (lower_horizon_exact_rounding T Tlarge).1
  have realN : 2 ^ horizonS T ≤ T := by omega
  have logLarge : 8 ≤ L := Nat.le_trans height ((Nat.le_log2 Tne).mpr realN)
  have scaled : 8 * (T * (L+1)) ≤ 9 * (T * L) := calc
    _ = T * (8 * (L + 1)) := by ac_rfl
    _ ≤ T * (9 * L) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl
  have reserve : 9 * (T*L) ≤ ((256 * P) * LL) * W :=
    lower_horizon_log_conversion_with_rounding_reserve T p h2 big
  have bound : 8 * (T * (L + 1)) ≤ 8 * (((32 * P) * LL) * W) := calc
    _ ≤ ((256 * P) * LL) * W := Nat.le_trans scaled reserve
    _ = _ := by rw [show (256 : Nat) = 8 * 32 from rfl]; ac_rfl
  change T * (L + 1) ≤ ((32 * P) * LL) * W
  omega

end TwoTapes.WindowList
