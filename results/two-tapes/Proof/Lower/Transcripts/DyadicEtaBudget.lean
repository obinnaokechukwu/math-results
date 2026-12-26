module

public import Init

@[expose] public section

/-! Exact integer exponent bookkeeping for the exceptional-set union. -/

namespace TwoTapes.DyadicEtaBudget

/-- Integer floors of description/advice bounds and a dyadic local
tail exponent all fit the manuscript's union inequality, without a
rounding loss. The sign-tail bound that supplies E is a separate premise. -/
theorem window_union_exponent_le (S D m c1 C s A B E num den : Nat)
    (hDen : 0 < den) (hs : s = C * D)
    (hList : (c1 + 2) * den ≤ C * num)
    (hDesc : B ≤ c1 * D * m)
    (hScale : den * (S + 1) ≤ num * m) (hAdvice : den * A ≤ num * m)
    (hTailCut : 4 * num * m ≤ den * E) :
    B + 1 + s * S + s * (A + 1) + 2 * D * m ≤ s * E + 1 := by
  have hFirst : den * (B + 2 * D * m) ≤ s * num * m := by
    calc
      _ ≤ den * (c1 * D * m + 2 * D * m) :=
        Nat.mul_le_mul_left den (Nat.add_le_add_right hDesc _)
      _ = ((c1 + 2) * den) * D * m := by
        simp only [Nat.add_mul, Nat.mul_add]
        ac_rfl
      _ ≤ (C * num) * D * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_right D hList)
      _ = _ := by rw [hs]; ac_rfl
  have hSecond : den * (s * (S + 1 + A)) ≤ s * num * m + s * num * m := by
    calc
      _ = s * (den * (S + 1) + den * A) := by simp only [Nat.mul_add]; ac_rfl
      _ ≤ s * (num * m + num * m) := Nat.mul_le_mul_left s (Nat.add_le_add hScale hAdvice)
      _ = _ := by simp only [Nat.mul_add]; ac_rfl
  have hJoin : B + s * S + s * (A + 1) + 2 * D * m =
      (B + 2 * D * m) + s * (S + 1 + A) := by
    simp only [Nat.mul_add, Nat.mul_one]
    ac_rfl
  have hB : den * (B + s * S + s * (A + 1) + 2 * D * m) ≤
      3 * (s * num * m) := by
    rw [hJoin, Nat.mul_add]
    have h := Nat.add_le_add hFirst hSecond
    omega
  have hE : 4 * (s * num * m) ≤ den * (s * E) := by
    calc
      _ = s * (4 * num * m) := by ac_rfl
      _ ≤ s * (den * E) := Nat.mul_le_mul_left s hTailCut
      _ = _ := by ac_rfl
  have hMid := Nat.mul_le_mul_right (s * num * m) (by decide : (3 : Nat) ≤ 4)
  have hScalar := Nat.le_of_mul_le_mul_left (Nat.le_trans hB (Nat.le_trans hMid hE)) hDen
  omega

/-- Remove the local-tail dyadic factor from the global count, retaining
every free data bit. Written as multiplication of natural powers, this
avoids negative exponents or any analytic imports. -/
theorem dyadic_count_remove_tail (κ N l s X E q : Nat) (hκ : 0 < κ)
    (hWindows : s * l ≤ N) (hExponent : X ≤ s * E + 1) (hDyadic : q * 2 ^ E ≤ 2 ^ l) :
    κ * (2 ^ X * q ^ s * 2 ^ (N - s * l) * 2 ^ ((κ - 1) * N)) ≤
      κ * 2 ^ (κ * N + 1) := by
  have hPower :
      q ^ s * 2 ^ (s * E) ≤ 2 ^ (s * l) := by
    have hh := Nat.pow_le_pow_left hDyadic s
    rw [Nat.mul_pow, ← Nat.pow_mul 2 E s, ← Nat.pow_mul 2 l s] at hh
    simpa only [Nat.mul_comm E s, Nat.mul_comm l s] using hh
  have hFree : 2 ^ (s * l) * 2 ^ (N - s * l) = 2 ^ N := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hWindows]
  have hFull : N + (κ - 1) * N = κ * N := by
    have hk : κ - 1 + 1 = κ := Nat.sub_add_cancel hκ
    calc
      _ = 1 * N + (κ - 1) * N := by rw [Nat.one_mul]
      _ = (κ - 1 + 1) * N := by rw [Nat.add_mul]; ac_rfl
      _ = _ := by rw [hk]
  have hExp : X + κ * N ≤ (κ * N + 1) + s * E := by omega
  have hMul :
      (κ * (2 ^ X * q ^ s * 2 ^ (N - s * l) * 2 ^ ((κ - 1) * N))) * 2 ^ (s * E) ≤
        (κ * 2 ^ (κ * N + 1)) * 2 ^ (s * E) := by
    calc
      _ = κ * (2 ^ X * (q ^ s * 2 ^ (s * E)) * 2 ^ (N - s * l) * 2 ^ ((κ - 1) * N)) := by
        ac_rfl
      _ ≤ κ * (2 ^ X * 2 ^ (s * l) * 2 ^ (N - s * l) * 2 ^ ((κ - 1) * N)) :=
        Nat.mul_le_mul_left κ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ hPower)))
      _ = κ * (2 ^ X * (2 ^ (s * l) * 2 ^ (N - s * l)) * 2 ^ ((κ - 1) * N)) := by ac_rfl
      _ = κ * (2 ^ X * 2 ^ N * 2 ^ ((κ - 1) * N)) := by rw [hFree]
      _ = κ * 2 ^ (X + κ * N) := by
        rw [Nat.mul_assoc (2 ^ X) (2 ^ N) (2 ^ ((κ - 1) * N))]
        rw [← Nat.pow_add 2 N ((κ - 1) * N), hFull, ← Nat.pow_add 2 X (κ * N)]
      _ ≤ κ * 2 ^ ((κ * N + 1) + s * E) :=
        Nat.mul_le_mul_left κ (Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) hExp)
      _ = _ := by rw [Nat.pow_add 2 (κ * N + 1) (s * E)]; ac_rfl
  exact Nat.le_of_mul_le_mul_right hMul (Nat.pow_pos (by decide : (0 : Nat) < 2))

/-- Convert the literal per-scale finite match term into the normalization
shape, including the exceptional dyadic factor 2^(2Dm). -/
theorem dyadic_window_term_factor (κ S D m l s A B q : Nat) :
    (κ * (2 ^ (B + 1) * ((2 ^ S) ^ s * (2 ^ (A + 1) * q) ^ s *
        2 ^ (2 ^ S - s * l) * 2 ^ ((κ - 1) * 2 ^ S)))) * 2 ^ (2 * D * m) =
    κ * (2 ^ (B + 1 + s * S + s * (A + 1) + 2 * D * m) * q ^ s *
      2 ^ (2 ^ S - s * l) * 2 ^ ((κ - 1) * 2 ^ S)) := by
  rw [← Nat.pow_mul 2 S s, Nat.mul_pow, ← Nat.pow_mul 2 (A + 1) s,
    Nat.mul_comm S s, Nat.mul_comm (A + 1) s]
  rw [Nat.pow_add 2 (B + 1 + s * S + s * (A + 1)) (2 * D * m),
    Nat.pow_add 2 (B + 1 + s * S) (s * (A + 1)), Nat.pow_add 2 (B + 1) (s * S)]
  ac_rfl

end TwoTapes.DyadicEtaBudget
