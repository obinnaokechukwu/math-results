module

public import Init

@[expose] public section

namespace TwoTapes.WindowList

/-- The original reciprocal paper scale pays the actual retained-child
crossing reserve: one complete branch-width loss at each query depth.
No visit, accuracy or rarity event is assumed here. -/
theorem original_literal_crossing_reserve_from_paper_scale
    (p D S H g : Nat) (positive : 2 ≤ S) (fits : S ≤ D)
    (large : 3 * (512 * (2 ^ g) ^ 2) ≤ S / 2) :
    let B := D ^ (2 * p + 4)
    let N := 2 ^ S
    let f := 2 * (2 ^ g - 1)
    (4 * f) * (N * H / B) ≤ H * (N / 2) := by
  intro B N f
  have Dpos : 0 < D := by omega
  have branch : D ≤ B := by
    have h := Nat.pow_le_pow_right Dpos (show 1 ≤ 2 * p + 4 by omega)
    simpa only [Nat.pow_one, B] using h
  have one : 1 ≤ (2 : Nat) ^ g :=
    Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2 : Nat)))
  have square : (2 : Nat) ^ g ≤ ((2 : Nat) ^ g) ^ 2 := by
    rw [Nat.pow_two]
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right ((2 : Nat) ^ g) one)
  have reserveNumeric : 8 * f ≤ 3 * (512 * (2 ^ g) ^ 2) := by
    calc
      _ = 16 * (2 ^ g - 1) := by unfold f; rw [← Nat.mul_assoc]
      _ ≤ 16 * 2 ^ g := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ 16 * (2 ^ g) ^ 2 := Nat.mul_le_mul_left _ square
      _ ≤ (3 * 512) * (2 ^ g) ^ 2 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ac_rfl
  have wide : 8 * f ≤ B :=
    Nat.le_trans reserveNumeric
      (Nat.le_trans large (Nat.le_trans (Nat.div_le_self S 2) (Nat.le_trans fits branch)))
  have evenN : (N / 2) * 2 = N := by
    change (2 ^ S / 2) * 2 = 2 ^ S
    cases S with
    | zero => omega
    | succ s => rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have paid : 2 * ((4 * f) * (N * H / B)) ≤ 2 * (H * (N / 2)) := by
    calc
      _ = (8 * f) * (N * H / B) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ B * (N * H / B) := Nat.mul_le_mul_right _ wide
      _ ≤ N * H := by rw [Nat.mul_comm B]; exact Nat.div_mul_le_self _ _
      _ = ((N / 2) * 2) * H := congrArg (fun x : Nat => x * H) evenN.symm
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left paid (by decide : 0 < 2)

end TwoTapes.WindowList
