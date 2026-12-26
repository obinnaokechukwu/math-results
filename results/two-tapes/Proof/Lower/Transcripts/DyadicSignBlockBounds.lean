module

public import Init

@[expose] public section

/-! Two elementary integer block estimates for a reciprocal dyadic bias. -/

namespace TwoTapes.DyadicSignBlockBounds

private theorem add_one_power_lower (X n : Nat) :
    X ^ (n + 1) + (n + 1) * X ^ n ≤ (X + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hInc : (k + 1 + 1) * X ^ (k + 1) =
        ((k + 1) * X ^ k) * X + X ^ (k + 1) := by
      rw [Nat.add_mul (k + 1) 1, Nat.one_mul, Nat.mul_assoc (k + 1) (X ^ k) X,
        ← Nat.pow_succ X k]
    calc
      _ = (X ^ (k + 1) + (k + 1) * X ^ k) * X + X ^ (k + 1) := by
        change X ^ (k + 1 + 1) + (k + 1 + 1) * X ^ (k + 1) = _
        rw [hInc, Nat.pow_succ X (k + 1),
          Nat.add_mul (X ^ (k + 1)) ((k + 1) * X ^ k) X, Nat.add_assoc]
      _ ≤ (X + 1) ^ (k + 1) * X + X ^ (k + 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right X ih) _
      _ ≤ (X + 1) ^ (k + 1) * X + (X + 1) ^ (k + 1) :=
        Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.le_add_right X 1) (k + 1)) _
      _ = _ := by rw [Nat.pow_succ (X + 1) (k + 1), Nat.mul_add, Nat.mul_one]

/-- A block with 8h reciprocal-bias steps has gain at least 5/2.
Eight Bernoulli blocks each of gain at least 9/8 suffice. -/
theorem reciprocal_block_gain (G H : Nat) (hG : G = 8 * H) (hH : 0 < H) :
    5 * G ^ G ≤ 2 * (G + 1) ^ G := by
  cases H with
  | zero => omega
  | succ k =>
    have hBase : 9 * G ^ (k + 1) ≤ 8 * (G + 1) ^ (k + 1) := by
      have hTerm : 8 * ((k + 1) * G ^ k) = G ^ (k + 1) := calc
        _ = (8 * (k + 1)) * G ^ k := (Nat.mul_assoc _ _ _).symm
        _ = G * G ^ k := by rw [← hG]
        _ = G ^ k * G := Nat.mul_comm _ _
        _ = _ := (Nat.pow_succ _ _).symm
      calc
        _ = 8 * (G ^ (k + 1) + (k + 1) * G ^ k) := by
          rw [Nat.mul_add, hTerm]
          omega
        _ ≤ _ := Nat.mul_le_mul_left _ (add_one_power_lower G k)
    have hRaised := Nat.pow_le_pow_left hBase 8
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul G (k + 1) 8,
      ← Nat.pow_mul (G + 1) (k + 1) 8, Nat.mul_comm (k + 1) 8, ← hG] at hRaised
    have hCompare :
        (5 * G ^ G) * 8 ^ 8 ≤ (2 * (G + 1) ^ G) * 8 ^ 8 := by
      calc
        _ = (5 * 8 ^ 8) * G ^ G := by ac_rfl
        _ ≤ (2 * 9 ^ 8) * G ^ G :=
          Nat.mul_le_mul_right _ (by decide : 5 * 8 ^ 8 ≤ 2 * 9 ^ 8)
        _ = 2 * (9 ^ 8 * G ^ G) := by ac_rfl
        _ ≤ 2 * (8 ^ 8 * (G + 1) ^ G) := Nat.mul_le_mul_left _ hRaised
        _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hCompare (by decide : 0 < 8 ^ 8)

private def capCoefficient (X k : Nat) : Nat :=
  3 * (X * X) + 3 * ((k + 1) * X) + 2 * ((k + 1) * k)

private theorem cap_coefficient_le (X k : Nat) (h : 2 * k ≤ X) :
    capCoefficient X k ≤ 3 * (X * X) + 4 * ((k + 1) * X) := by
  have hProd : 2 * ((k + 1) * k) ≤ (k + 1) * X := by
    calc
      _ = (k + 1) * (2 * k) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ h
  unfold capCoefficient
  omega

private theorem cap_coefficient_succ (X k : Nat) :
    capCoefficient X (k + 1) = capCoefficient X k + (3 * X + 4 * (k + 1)) := by
  have hOne : 3 * ((k + 1 + 1) * X) = 3 * ((k + 1) * X) + 3 * X := by
    rw [Nat.add_mul (k + 1) 1 X, Nat.one_mul, Nat.mul_add]
  have hTwo : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
    rw [show k + 1 + 1 = k + 2 from rfl, Nat.add_mul k 2 (k + 1), Nat.mul_comm k (k + 1)]
  unfold capCoefficient
  rw [hOne, hTwo, Nat.mul_add 2 ((k + 1) * k) (2 * (k + 1))]
  omega

private theorem scaled_cap_comparison (X k : Nat) (h : 2 * (k + 1) ≤ X) :
    (3 * (X * X)) * (X + 1) ^ (k + 1) ≤ capCoefficient X k * X ^ (k + 1) := by
  induction k with
  | zero =>
    have hCap : capCoefficient X 0 = 3 * (X * X) + 3 * X := by simp [capCoefficient]
    rw [Nat.pow_one, Nat.pow_one, hCap, Nat.mul_add (3 * (X * X)) X 1, Nat.mul_one,
      Nat.add_mul (3 * (X * X)) (3 * X) X, Nat.mul_assoc 3 X X] <;> exact Nat.le_refl _
  | succ k ih =>
    have hPrev := ih (by omega)
    have hCoef : capCoefficient X k ≤ (3 * X + 4 * (k + 1)) * X := by
      calc
        _ ≤ 3 * (X * X) + 4 * ((k + 1) * X) := cap_coefficient_le X k (by omega)
        _ = _ := by rw [Nat.add_mul (3 * X) (4 * (k + 1)) X, Nat.mul_assoc 3 X X,
          Nat.mul_assoc 4 (k + 1) X]
    have hStep : capCoefficient X k * (X + 1) ≤ capCoefficient X (k + 1) * X := by
      rw [Nat.mul_add, Nat.mul_one, cap_coefficient_succ, Nat.add_mul]
      exact Nat.add_le_add_left hCoef _
    calc
      _ = ((3 * (X * X)) * (X + 1) ^ (k + 1)) * (X + 1) := by
        change (3 * (X * X)) * (X + 1) ^ (k + 1 + 1) = _
        rw [Nat.pow_succ (X + 1) (k + 1)]
        ac_rfl
      _ ≤ (capCoefficient X k * X ^ (k + 1)) * (X + 1) :=
        Nat.mul_le_mul_right _ hPrev
      _ = (capCoefficient X k * (X + 1)) * X ^ (k + 1) := by ac_rfl
      _ ≤ (capCoefficient X (k + 1) * X) * X ^ (k + 1) :=
        Nat.mul_le_mul_right _ hStep
      _ = _ := by
        change _ = capCoefficient X (k + 1) * X ^ (k + 1 + 1)
        rw [Nat.pow_succ X (k + 1)]
        ac_rfl

/-- If 2n≤X, n steps of the factor (X+1)/X cost at most 5/3.
The finite quadratic recurrence is divided only after positive integer
cancellation. This statement also covers n=0 and X=0. -/
theorem short_moment_block_cost (X n : Nat) (h : 2 * n ≤ X) :
    3 * (X + 1) ^ n ≤ 5 * X ^ n := by
  cases n with
  | zero => simpa only [Nat.pow_zero, Nat.mul_one] using (by decide : (3 : Nat) ≤ 5)
  | succ k =>
    have hCoef : capCoefficient X k ≤ 5 * (X * X) := by
      have hProd : 4 * ((k + 1) * X) ≤ 2 * (X * X) := by
        calc
          _ = 2 * ((2 * (k + 1)) * X) := by
            rw [← Nat.mul_assoc 2 (2 * (k + 1)) X, ← Nat.mul_assoc 2 2 (k + 1),
              Nat.mul_assoc 4 (k + 1) X]
          _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right X h)
      have hSmall := cap_coefficient_le X k (by omega)
      omega
    have hFull :
        (3 * (X + 1) ^ (k + 1)) * (X * X) ≤ (5 * X ^ (k + 1)) * (X * X) := by
      calc
        _ = (3 * (X * X)) * (X + 1) ^ (k + 1) := by ac_rfl
        _ ≤ capCoefficient X k * X ^ (k + 1) := scaled_cap_comparison X k h
        _ ≤ (5 * (X * X)) * X ^ (k + 1) := Nat.mul_le_mul_right _ hCoef
        _ = _ := by ac_rfl
    have hX : 0 < X := by omega
    exact Nat.le_of_mul_le_mul_right hFull (Nat.mul_pos hX hX)

end TwoTapes.DyadicSignBlockBounds
