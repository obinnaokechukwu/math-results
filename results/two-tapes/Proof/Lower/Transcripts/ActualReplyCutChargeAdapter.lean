module

public import LowerOverlap
public import ReplyCutResourceCore

import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Specialize the stock-list ledger to the already proved actual overlap theorem. -/

namespace TwoTapes.LowerOverlap

open scoped BigOperators

def toReplyCuts {p T t : Nat} (r : StagedVisits p T t) : TwoTapes.ReplyCutResource.ReplyCuts T t :=
  ⟨r.cut, (fun {_ _} h => r.cut_mono h), r.cut_zero, r.cut_final⟩

def actualResourceOverlap {p T t : Nat}
    (r : StagedVisits p T t) (b H n₀ q : Nat) (v : TwoTapes.ReplyCutResource.Parent b H)
    (j : Fin b) : Nat :=
  (siblingOverlap r b H n₀ q v j).card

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

theorem reply_core_sum_is_fintype_sum {n : Nat} (f : Fin n → Nat) :
    TwoTapes.ReplyCutResource.sumFin f = ∑ j, f j := by
  induction n with
  | zero => simp [TwoTapes.ReplyCutResource.sumFin]
  | succ n ih =>
    rw [TwoTapes.ReplyCutResource.sumFin_last f, finset_split_last f, ih]

/-- No new overlap-counting assumption: the true finite count is exactly
the old global eq:once statistic, merely using stock lists to sum
over the same nodes and children. -/
theorem actual_overlap_discharge_for_reply_core {p T t : Nat}
    (r : StagedVisits p T t) (b H n₀ q : Nat)
    (hb : 2 ≤ b) (hLeaf : 0 < n₀) (hQuery : q + b ^ H * n₀ ≤ T) :
    TwoTapes.ReplyCutResource.totalOverlap (actualResourceOverlap r b H n₀ q) ≤ p * t := by
  unfold TwoTapes.ReplyCutResource.totalOverlap
  simp only [reply_core_sum_is_fintype_sum]
  rw [← Fintype.sum_sigma (fun v : Parent b H => ∑ j : Fin b, actualResourceOverlap r b H n₀ q v j)]
  exact global_overlap_charge r hb hLeaf hQuery

theorem actual_reply_cut_resource_charges {p T t : Nat}
    (r : StagedVisits p T t) (b H n₀ q D num den : Nat)
    (hb : 2 ≤ b) (hLeaf : 0 < n₀) (hD : 0 < D)
    (hDepth : H ≤ D) (hQuery : q + b ^ H * n₀ ≤ T) :
    (TwoTapes.ReplyCutResource.sumFin (fun d : Fin H =>
        TwoTapes.ReplyCutResource.slowParentSlotsAt (toReplyCuts r) b H n₀ q D d) +
      TwoTapes.ReplyCutResource.sumFin (fun d : Fin H =>
        TwoTapes.ReplyCutResource.slowChildSlotsAt (toReplyCuts r) b H n₀ q D d) ≤ 2 * t) ∧
    num * TwoTapes.ReplyCutResource.excessiveOverlapSlots (actualResourceOverlap r b H n₀ q)
      n₀ num den ≤ den * (p * t) := by
  exact ⟨TwoTapes.ReplyCutResource.resource_slow_slots_all_depths (toReplyCuts r)
      b H n₀ q D hD hDepth hQuery,
    TwoTapes.ReplyCutResource.excessive_overlap_slots_charge (actualResourceOverlap r b H n₀ q)
      p t n₀ num den (actual_overlap_discharge_for_reply_core r b H n₀ q hb hLeaf hQuery)⟩

end TwoTapes.LowerOverlap
