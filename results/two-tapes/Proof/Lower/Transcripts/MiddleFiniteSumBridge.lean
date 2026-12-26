module

public import ReplyCutResourceCore
public import WindowBits

@[expose] public section

/-! Narrow bridge from stock-list sums to Mathlib univ sums, without any overlap object. -/

namespace TwoTapes.ReplyCutResource

open scoped BigOperators

private theorem finset_split_last {n : Nat} (f : Fin (n + 1) → Nat) :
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

theorem sumFin_eq_univ {n : Nat} (f : Fin n → Nat) :
    TwoTapes.ReplyCutResource.sumFin f = ∑ j, f j := by
  induction n with
  | zero => simp [TwoTapes.ReplyCutResource.sumFin]
  | succ n ih =>
    rw [TwoTapes.ReplyCutResource.sumFin_last f, finset_split_last f, ih]

end TwoTapes.ReplyCutResource
