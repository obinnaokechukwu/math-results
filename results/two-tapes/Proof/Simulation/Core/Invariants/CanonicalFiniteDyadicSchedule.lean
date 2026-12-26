module

public import TwoTapes.Schedule

@[expose] public section

namespace TwoTapes.Schedule

/-- The canonical decrement schedule reaches unit blocks, and its
dyadic block counts conserve the epoch length at every level. -/
theorem canonicalFiniteDyadicSchedule (S : ℕ) :
    let s : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) S (fun _ x => x - decrement x)
    ∃ H : ℕ, H ≤ S ∧ s 0 = S ∧ s H = 0 ∧
      (∀ l : ℕ, l < H →
        0 < s l ∧ s (l + 1) + decrement (s l) = s l) ∧
      (∀ l : ℕ, l ≤ H →
        (2 : ℕ) ^ (S - s l) * 2 ^ (s l) = 2 ^ S) ∧
      (∀ l : ℕ, l < H →
        (2 : ℕ) ^ (S - s (l + 1)) = 2 ^ (S - s l) * arity (s l)) ∧
      (2 : ℕ) ^ (S - s H) = 2 ^ S := by
  let s : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) S (fun _ x => x - decrement x)
  change ∃ H : ℕ, H ≤ S ∧ s 0 = S ∧ s H = 0 ∧
      (∀ l : ℕ, l < H →
        0 < s l ∧ s (l + 1) + decrement (s l) = s l) ∧
      (∀ l : ℕ, l ≤ H →
        (2 : ℕ) ^ (S - s l) * 2 ^ (s l) = 2 ^ S) ∧
      (∀ l : ℕ, l < H →
        (2 : ℕ) ^ (S - s (l + 1)) = 2 ^ (S - s l) * arity (s l)) ∧
      (2 : ℕ) ^ (S - s H) = 2 ^ S
  have hRec (l : ℕ) : s (l + 1) = s l - decrement (s l) := rfl
  have hMax (x : ℕ) : decrement x ≤ x :=
    Nat.min_le_left x (2 + Nat.log 2 x / 5)
  have hMin (x : ℕ) (hx : 0 < x) : 1 ≤ decrement x :=
    decrement_at_least (Nat.succ_le_of_lt hx) ((by decide : 1 ≤ 2).trans (Nat.le_add_right 2 _))
  have hExact (l : ℕ) : s (l + 1) + decrement (s l) = s l :=
    (congrArg (fun x : ℕ => x + decrement (s l)) (hRec l)).trans
      (Nat.sub_add_cancel (hMax (s l)))
  -- One unit of remaining exponent disappears at every positive step.
  have hBound (l : ℕ) : s l ≤ S - l := by
    induction l with
    | zero =>
      change S ≤ S - 0
      rw [Nat.sub_zero]
    | succ l ih =>
      by_cases hz : s l = 0
      · rw [hRec l, hz, Nat.zero_sub]
        exact Nat.zero_le _
      · have hOne := hMin (s l) (Nat.pos_of_ne_zero hz)
        calc
          s (l + 1) = s l - decrement (s l) := hRec l
          _ ≤ s l - 1 := Nat.sub_le_sub_left hOne _
          _ ≤ (S - l) - 1 := Nat.sub_le_sub_right ih 1
          _ = S - (l + 1) := Nat.sub_sub S l 1
  have hAtMost (l : ℕ) : s l ≤ S := (hBound l).trans (Nat.sub_le _ _)
  have hByS : s S = 0 := Nat.eq_zero_of_le_zero (by
    simpa only [Nat.sub_self] using hBound S)
  have firstZero : ∀ n : ℕ, s n = 0 →
      ∃ H : ℕ, H ≤ n ∧ s H = 0 ∧ ∀ l : ℕ, l < H → 0 < s l := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hEarlier : ∃ l : ℕ, l < n ∧ s l = 0
      · obtain ⟨l, hln, hl0⟩ := hEarlier
        obtain ⟨H, hHl, hH0, hPositive⟩ := ih l hln hl0
        exact ⟨H, hHl.trans (Nat.le_of_lt hln), hH0, hPositive⟩
      · exact ⟨n, Nat.le_refl n, hn, fun l hl =>
          Nat.pos_of_ne_zero (fun hz => hEarlier ⟨l, hl, hz⟩)⟩
  obtain ⟨H, hH, hZero, hPositive⟩ := firstZero S hByS
  refine ⟨H, hH, rfl, hZero, ?_, ?_, ?_, ?_⟩
  · exact fun l hl => ⟨hPositive l hl, hExact l⟩
  · intro l _
    calc
      (2 : ℕ) ^ (S - s l) * 2 ^ (s l) = 2 ^ ((S - s l) + s l) :=
        (Nat.pow_add 2 (S - s l) (s l)).symm
      _ = 2 ^ S := congrArg (fun n : ℕ => 2 ^ n) (Nat.sub_add_cancel (hAtMost l))
  · intro l _
    have total : ((S - s l) + decrement (s l)) + s (l + 1) = S := calc
      _ = (S - s l) + (s (l + 1) + decrement (s l)) := by
        rw [Nat.add_assoc, Nat.add_comm (decrement (s l)) (s (l + 1))]
      _ = (S - s l) + s l := congrArg (fun x : ℕ => (S - s l) + x) (hExact l)
      _ = S := Nat.sub_add_cancel (hAtMost l)
    have exponent : S - s (l + 1) = (S - s l) + decrement (s l) :=
      Nat.sub_eq_of_eq_add total.symm
    calc
      (2 : ℕ) ^ (S - s (l + 1)) = 2 ^ ((S - s l) + decrement (s l)) :=
        congrArg (fun n : ℕ => 2 ^ n) exponent
      _ = 2 ^ (S - s l) * arity (s l) := Nat.pow_add 2 (S - s l) (decrement (s l))
  · rw [hZero, Nat.sub_zero]

end TwoTapes.Schedule
