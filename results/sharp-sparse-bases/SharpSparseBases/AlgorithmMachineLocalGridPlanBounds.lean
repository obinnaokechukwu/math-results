module
public import SharpSparseBases.AlgorithmMachineLocalGridPlan
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridLocalPlan
open scoped BigOperators
universe u
variable {d L J n m:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  {S:GridSupports Z b} {D:Finset (GridSlot b)} {sizes:Fin d→ℕ}

theorem radix_bound (p:Plan S D L sizes) (U:ℕ) (hU:0<U) (hsize:∀i,sizes i≤U) (j:Fin L):
    radix p j≤U:=by
  unfold radix rankRadix
  split
  · omega
  · exact hsize _

theorem constantRanks_bound (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m)
    (cells:Fin J→CellIndices X Y b) (U:ℕ) (hn:n≤U) (hm:m≤U) (hsize:∀i,sizes i≤U)
    (i:Fin (constCount L J)):constantRanks p rx ry cells i≤U:=by
  refine Fin.addCases (m:=L) (n:=J*2) ?_ ?_ i
  · intro j
    simp only [constantRanks,Fin.addCases_left]
    cases hf:p.fixed j
    · simp
    · rename_i a
      have ht: (p.alphabet (p.order j).val.1 a).val<sizes (p.order j).val.1 := (p.alphabet _ a).isLt
      have hh:=hsize (p.order j).val.1
      change (p.alphabet (p.order j).val.1 a).val≤U;omega
  · intro j
    simp only [constantRanks,Fin.addCases_right]
    split
    · exact (rx _).isLt.le.trans hn
    · exact (ry _).isLt.le.trans hm

theorem rad_bound (U:ℕ) (hn:n≤U) (hm:m≤U) (hsize:∀i,sizes i≤U)
    (i:Fin (d+2)):LocalGridLookup.rad d n m sizes i≤U:=by
  have hh:LocalGridLookup.rad d n m sizes i ∈ LocalGridMembership.dims d n m sizes:=by
    rw [←LocalGridLookup.rad_list]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  simp only [LocalGridMembership.dims,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hh
  rcases hh with he | he | he
  · rwa [he]
  · obtain ⟨j,hj⟩:=List.mem_ofFn.mp he
    rw [←hj];exact hsize j
  · rwa [he]

theorem capacity_bound (p:Plan S D L sizes) (base:SupportAssignment S) (U:ℕ) (hU:0<U)
    (hsize:∀i,sizes i≤U):
    LocalOdometer.capacity (LocalOdometer.initialState (radix p))≤U^L := by
  rw [LocalOdometer.initial_capacity _ (radix_pos p base)]
  have hh:=LocalRoutedAtom.prod_bound (List.ofFn (radix p)) U (fun x hx=>by
    obtain ⟨j,hj⟩:=List.mem_ofFn.mp hx
    rw [←hj]
    exact radix_bound p U hU hsize j)
  simpa using hh

theorem local_order_card (p:Plan S D L sizes):L=D.card :=by
  simpa using Fintype.card_congr p.order

end SharpSparseBases.Algorithm.Binary.GridLocalPlan
