module

public import DyadicSignBlockBounds

@[expose] public section

/-! Exact integer threshold and cancellation for a reciprocal dyadic score. -/

namespace TwoTapes.DyadicSignBlockBounds

def reciprocalThreshold (G F gain : Nat) : Nat :=
  ((G + 1) ^ 2) ^ (F + gain) * (G ^ 2) ^ (F - gain)

private theorem base_pow_square_le (G : Nat) : G ≤ G ^ 2 := by
  cases G with
  | zero => exact Nat.zero_le _
  | succ g =>
    rw [Nat.pow_two]
    calc
      _ = (g + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le g))

/-- On v=2F sign positions, a match count at least F+gain carries at
least the weight at that threshold. All factors remain in Nat. -/
theorem reciprocal_weight_threshold_mono (G F gain matchesCount : Nat)
    (hGain : gain ≤ F) (hMatch : F + gain ≤ matchesCount) (hSize : matchesCount ≤ 2 * F) :
    reciprocalThreshold G F gain ≤
      ((G + 1) ^ 2) ^ matchesCount * (G ^ 2) ^ (2 * F - matchesCount) := by
  let a := (G + 1) ^ 2
  let b := G ^ 2
  let t := matchesCount - (F + gain)
  have hIndex : (F + gain) + t = matchesCount := Nat.add_sub_of_le hMatch
  have hRest : (2 * F - matchesCount) + t = F - gain := by omega
  have hBases : b ≤ a := Nat.pow_le_pow_left (Nat.le_add_right G 1) 2
  change a ^ (F + gain) * b ^ (F - gain) ≤ a ^ matchesCount * b ^ (2 * F - matchesCount)
  calc
    _ = a ^ (F + gain) * (b ^ (2 * F - matchesCount) * b ^ t) := by
      rw [← Nat.pow_add b (2 * F - matchesCount) t, hRest]
    _ ≤ a ^ (F + gain) * (b ^ (2 * F - matchesCount) * a ^ t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBases t))
    _ = (a ^ (F + gain) * a ^ t) * b ^ (2 * F - matchesCount) := by ac_rfl
    _ = _ := by rw [← Nat.pow_add a (F + gain) t, hIndex]

private theorem threshold_cross_identity (G F gain : Nat) (hGain : gain ≤ F) :
    reciprocalThreshold G F gain * G ^ (2 * gain) =
      (G * (G + 1)) ^ (2 * F) * (G + 1) ^ (2 * gain) := by
  have hFree : 2 * (F - gain) + 2 * gain = 2 * F := by omega
  have hMatch : 2 * (F + gain) = 2 * F + 2 * gain := by omega
  unfold reciprocalThreshold
  rw [← Nat.pow_mul (G + 1) 2 (F + gain), ← Nat.pow_mul G 2 (F - gain), hMatch,
    Nat.pow_add (G + 1) (2 * F) (2 * gain), Nat.mul_pow]
  calc
    _ = (G ^ (2 * (F - gain)) * G ^ (2 * gain)) *
        ((G + 1) ^ (2 * F) * (G + 1) ^ (2 * gain)) := by ac_rfl
    _ = _ := by rw [← Nat.pow_add G (2 * (F - gain)) (2 * gain), hFree]; ac_rfl

private theorem dyadic_threshold_block_lower (G H E : Nat)
    (hG : G = 8 * H) (hH : 0 < H) :
    5 ^ (2 * E) * (G * (G + 1)) ^ (2 * (E * G ^ 2)) ≤
      2 ^ (2 * E) * reciprocalThreshold G (E * G ^ 2) (E * G) := by
  let W := G * (G + 1)
  let F := E * G ^ 2
  let gain := E * G
  have hGain : gain ≤ F := Nat.mul_le_mul_left E (base_pow_square_le G)
  have hBlock := Nat.pow_le_pow_left (reciprocal_block_gain G H hG hH) (2 * E)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul G G (2 * E),
    ← Nat.pow_mul (G + 1) G (2 * E)] at hBlock
  have hE : G * (2 * E) = 2 * gain := by dsimp only [gain]; ac_rfl
  rw [hE] at hBlock
  have hFull :
      (5 ^ (2 * E) * W ^ (2 * F)) * G ^ (2 * gain) ≤
      (2 ^ (2 * E) * reciprocalThreshold G F gain) * G ^ (2 * gain) := by
    calc
      _ = W ^ (2 * F) * (5 ^ (2 * E) * G ^ (2 * gain)) := by ac_rfl
      _ ≤ W ^ (2 * F) * (2 ^ (2 * E) * (G + 1) ^ (2 * gain)) :=
        Nat.mul_le_mul_left _ hBlock
      _ = 2 ^ (2 * E) * (W ^ (2 * F) * (G + 1) ^ (2 * gain)) := by ac_rfl
      _ = _ := by
        have hIdent : W ^ (2 * F) * (G + 1) ^ (2 * gain) =
            reciprocalThreshold G F gain * G ^ (2 * gain) :=
          (threshold_cross_identity G F gain hGain).symm
        rw [hIdent]
        ac_rfl
  have hPos : 0 < G := by rw [hG]; omega
  exact Nat.le_of_mul_le_mul_right hFull (Nat.pow_pos hPos)

private theorem dyadic_threshold_moment_upper (G E : Nat) :
    3 ^ (2 * E) * ((G + 1) ^ 2 + G ^ 2) ^ (2 * (E * G ^ 2)) ≤
      5 ^ (2 * E) * (2 * (G * (G + 1))) ^ (2 * (E * G ^ 2)) := by
  let X := 2 * (G * (G + 1))
  have hCap : 2 * (G ^ 2) ≤ X := by
    change 2 * (G ^ 2) ≤ 2 * (G * (G + 1))
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left G (Nat.le_add_right G 1))
  have hAdd : (G + 1) ^ 2 + G ^ 2 = X + 1 := by
    unfold X
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega
  have hPow := Nat.pow_le_pow_left (short_moment_block_cost X (G ^ 2) hCap) (2 * E)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (X + 1) (G ^ 2) (2 * E),
    ← Nat.pow_mul X (G ^ 2) (2 * E)] at hPow
  have hE : G ^ 2 * (2 * E) = 2 * (E * G ^ 2) := by ac_rfl
  rw [hE] at hPow
  rw [hAdd]
  exact hPow

/-- A finite weighted counting estimate, with individual words above the
threshold counted at their least weight, implies a fraction at most 2^-E.
The moment argument uses only the exact natural block inequalities. -/
theorem reciprocal_dyadic_count_from_weight (G H E q : Nat) (hG : G = 8 * H) (hH : 0 < H)
    (hWeight : q * reciprocalThreshold G (E * G ^ 2) (E * G) ≤
      ((G + 1) ^ 2 + G ^ 2) ^ (2 * (E * G ^ 2))) :
    q * 2 ^ E ≤ 2 ^ (2 * (E * G ^ 2)) := by
  let v := 2 * (E * G ^ 2)
  let W := G * (G + 1)
  let a := (G + 1) ^ 2
  let b := G ^ 2
  let threshold := reciprocalThreshold G (E * G ^ 2) (E * G)
  have hLower : 5 ^ (2 * E) * W ^ v ≤ 2 ^ (2 * E) * threshold :=
    dyadic_threshold_block_lower G H E hG hH
  have hUpper : 3 ^ (2 * E) * (a + b) ^ v ≤ 5 ^ (2 * E) * (2 * W) ^ v :=
    dyadic_threshold_moment_upper G E
  have hFull :
      (q * 3 ^ (2 * E)) * (5 ^ (2 * E) * W ^ v) ≤
        (2 ^ (2 * E) * 2 ^ v) * (5 ^ (2 * E) * W ^ v) := by
    calc
      _ = (q * (5 ^ (2 * E) * W ^ v)) * 3 ^ (2 * E) := by ac_rfl
      _ ≤ (q * (2 ^ (2 * E) * threshold)) * 3 ^ (2 * E) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLower)
      _ = (q * threshold) * (2 ^ (2 * E) * 3 ^ (2 * E)) := by ac_rfl
      _ ≤ (a + b) ^ v * (2 ^ (2 * E) * 3 ^ (2 * E)) := Nat.mul_le_mul_right _ hWeight
      _ = 2 ^ (2 * E) * (3 ^ (2 * E) * (a + b) ^ v) := by ac_rfl
      _ ≤ 2 ^ (2 * E) * (5 ^ (2 * E) * (2 * W) ^ v) := Nat.mul_le_mul_left _ hUpper
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  have hGpos : 0 < G := by rw [hG]; omega
  have hWpos : 0 < W := Nat.mul_pos hGpos (Nat.zero_lt_succ _)
  have hClear := Nat.le_of_mul_le_mul_right hFull
    (Nat.mul_pos (Nat.pow_pos (by decide : (0 : Nat) < 5)) (Nat.pow_pos hWpos))
  have h3 : 2 ^ E * 2 ^ (2 * E) ≤ 3 ^ (2 * E) := by
    have hRaise := Nat.pow_le_pow_left (by decide : (2 : Nat) ^ 3 ≤ 3 ^ 2) E
    rw [← Nat.pow_mul 2 3 E, ← Nat.pow_mul 3 2 E] at hRaise
    rw [← Nat.pow_add 2 E (2 * E), show E + 2 * E = 3 * E by omega]
    exact hRaise
  have hFin : (q * 2 ^ E) * 2 ^ (2 * E) ≤ (2 ^ v) * 2 ^ (2 * E) := by
    calc
      _ = q * (2 ^ E * 2 ^ (2 * E)) := by ac_rfl
      _ ≤ q * 3 ^ (2 * E) := Nat.mul_le_mul_left _ h3
      _ ≤ 2 ^ (2 * E) * 2 ^ v := hClear
      _ = _ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hFin (Nat.pow_pos (by decide : (0 : Nat) < 2))

end TwoTapes.DyadicSignBlockBounds
