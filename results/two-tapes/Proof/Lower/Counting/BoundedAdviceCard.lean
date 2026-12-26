module

public import WindowBits

@[expose] public section

/-! Count bounded words by an elementary split at the last possible length. -/

namespace TwoTapes.WindowList

open scoped BigOperators

private theorem sum_fin_split_last {n : Nat} (f : Fin (n + 1) → Nat) :
    (∑ i, f i) = (∑ j : Fin n, f j.castSucc) + f (Fin.last n) := by
  classical
  let e : Fin n ↪ Fin (n + 1) :=
    ⟨Fin.castSucc, fun {_ _} h => Fin.ext (congrArg (fun i : Fin (n + 1) => i.val) h)⟩
  have hset : ((Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n)) =
      (Finset.univ : Finset (Fin n)).map e := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
    constructor
    · intro h
      have hv : i.val < n := by
        have hle := i.isLt
        have hne : i.val ≠ n := fun hEq => h (Fin.ext hEq)
        omega
      exact ⟨⟨i.val, hv⟩, Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩ hj
      have he : j.val = n := congrArg Fin.val hj
      exact (Nat.ne_of_lt j.isLt) he
  calc
    _ = (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n), f i) +
        f (Fin.last n) :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last n))).symm
    _ = _ := by
      simp only [hset, Finset.sum_map, e]
      rfl

private theorem sum_powers_two_add_one (a : Nat) :
    (∑ i : Fin (a + 1), (2 : Nat) ^ i.val) + 1 = 2 ^ (a + 1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [sum_fin_split_last]
    change (∑ i : Fin (a + 1), (2 : Nat) ^ i.val) + 2 ^ (a + 1) + 1 =
      2 ^ (a + 2)
    rw [Nat.pow_succ 2 (a + 1)]
    omega

/-- The advice space has exactly `2^(a+1)-1` words, not merely the number
of words at length a. -/
theorem boundedWord_card_add_one (a : Nat) :
    Fintype.card (BoundedWord a) + 1 = 2 ^ (a + 1) := by
  change Fintype.card (Σ i : Fin (a + 1), (Fin i.val → Bool)) + 1 = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact sum_powers_two_add_one a

end TwoTapes.WindowList
