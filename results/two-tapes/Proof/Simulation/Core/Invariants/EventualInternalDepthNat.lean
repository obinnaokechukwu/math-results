module

public import TwoTapes.Schedule

@[expose] public section

namespace TwoTapes.Schedule

/-- Eventual internal depth with the natural upper approximation to the base-two logarithm. -/
theorem eventualInternalDepthNat :
    ∃ S₀ : ℕ, 4 ≤ S₀ ∧
      ∀ (S H : ℕ) (s : ℕ → ℕ),
        S₀ ≤ S →
        s 0 = S →
        s H = 0 →
        (∀ j : ℕ, j < H →
          0 < s j ∧ s (j + 1) + TwoTapes.Schedule.decrement (s j) = s j) →
        H * (Nat.log 2 S + 1) ≤ 12 * S := by
  refine ⟨4, le_rfl, ?_⟩
  intro S H s hS hstart _ hstep
  let t := Nat.log 2 S
  let u := t / 2
  let cut := 2 ^ u
  let d := 2 + t / 10
  let r := t + 1
  have ht : 2 ≤ t :=
    Nat.le_log_of_pow_le (b := 2) (x := 2) (y := S) (by decide)
      (show (2 : ℕ) ^ 2 ≤ S from hS)
  have two_le_pow : ∀ a : ℕ, 2 * a + 2 ≤ 2 ^ (a + 1) := by
    intro a
    induction a with
    | zero => decide
    | succ a ih =>
      calc
        2 * (a + 1) + 2 ≤ (2 * a + 2) * 2 := by omega
        _ ≤ 2 ^ (a + 1) * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 ^ (a + 1 + 1) := (Nat.pow_add_one 2 (a + 1)).symm
  have hcut : u + 1 ≤ cut := by
    have h := two_le_pow u
    rw [Nat.pow_add_one] at h
    change u + 1 ≤ 2 ^ u
    omega
  have hdiv : u / 5 = t / 10 := Nat.div_div_eq_div_mul t 2 5
  have hdu : d ≤ u + 1 := by
    have hu : 1 ≤ u := by
      dsimp only [u]
      omega
    change 2 + t / 10 ≤ u + 1
    rw [← hdiv]
    omega
  have enough : r ≤ 10 * d := by
    dsimp only [r, d]
    omega
  have tailBound : r * cut ≤ 2 * S := by
    have hround : r ≤ 2 * u + 2 := by
      dsimp only [r, u]
      omega
    calc
      r * cut ≤ (2 * u + 2) * cut := Nat.mul_le_mul_right cut hround
      _ ≤ 2 ^ (u + 1) * cut := Nat.mul_le_mul_right cut (two_le_pow u)
      _ = 2 ^ (u + 1 + u) := (Nat.pow_add 2 (u + 1) u).symm
      _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by
        dsimp only [u]
        omega)
      _ = 2 ^ t * 2 := Nat.pow_add_one 2 t
      _ ≤ S * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (by omega : S ≠ 0))
      _ = 2 * S := Nat.mul_comm S 2
  let potential (z : ℕ) := 10 * z + r * min z cut
  have drop : ∀ j : ℕ, j < H → r + potential (s (j + 1)) ≤ potential (s j) := by
    intro j hj
    obtain ⟨hpos, heq⟩ := hstep j hj
    have nextLe : s (j + 1) ≤ s j := by omega
    by_cases high : cut ≤ s j
    · have hlog : u ≤ Nat.log 2 (s j) := Nat.le_log_of_pow_le (by decide) high
      have hlogDiv : t / 10 ≤ Nat.log 2 (s j) / 5 := by
        rw [← hdiv]
        omega
      have dropLarge : d ≤ decrement (s j) :=
        decrement_at_least ((hdu.trans hcut).trans high) (by
          dsimp only [d]
          omega)
      have linear : r + 10 * s (j + 1) ≤ 10 * s j := by omega
      have tail : r * min (s (j + 1)) cut ≤ r * min (s j) cut :=
        Nat.mul_le_mul_left r (Nat.le_min_of_le_of_le
          ((Nat.min_le_left _ _).trans nextLe) (Nat.min_le_right _ _))
      dsimp only [potential]
      omega
    · have low : s j ≤ cut := by omega
      have nextLow : s (j + 1) ≤ cut := nextLe.trans low
      have dropOne : 1 ≤ decrement (s j) := decrement_at_least hpos (by omega)
      have shift : s (j + 1) + 1 ≤ s j := by omega
      have tail := Nat.mul_le_mul_left r shift
      rw [Nat.mul_add, Nat.mul_one] at tail
      dsimp only [potential]
      rw [Nat.min_eq_left nextLow, Nat.min_eq_left low]
      omega
  have paid : ∀ j : ℕ, j ≤ H → j * r + potential (s j) ≤ potential S := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [hstart]
    | succ j ih =>
      intro hj
      have hjlt : j < H := Nat.lt_of_succ_le hj
      have current := drop j hjlt
      have previous := ih (Nat.le_of_lt hjlt)
      rw [Nat.succ_mul]
      omega
  have initial : potential S ≤ 12 * S := by
    have capped := Nat.mul_le_mul_left r (Nat.min_le_right S cut)
    dsimp only [potential]
    omega
  exact (Nat.le_add_right (H * r) (potential (s H))).trans
    ((paid H (Nat.le_refl H)).trans initial)

end TwoTapes.Schedule
