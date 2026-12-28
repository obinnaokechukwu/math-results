module

public import DoubleCritical.JoinMinorAndDegree

/-! # §7.1 added-vertex degree and numerical margin.
A new vertex can omit at most its distinguished factor; in every other
factor both-type witness counts guarantee a prescribed number of neighbors.
The finite count uses disjoint tagged copies. The manuscript's numerical
N≥3 and |F|≥4t imply the minor and degree bounds. -/

@[expose] public section

namespace DoubleCritical

open ProductIsolation
open scoped BigOperators

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {A : Type v} [Fintype A] [DecidableEq A]
variable {n : ℕ}
variable (F : SimpleGraph V) (N : A→Set (Fin n×V))

noncomputable def addedNeighborSlice (a : A) (i : Fin n) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (i,v)∈N a)

def tagOld (i : Fin n) : V↪((Fin n×V)⊕A) :=
    ⟨fun v=>Sum.inl (i,v),fun _ _ he=>congrArg (fun p : Fin n × V => p.2) (Sum.inl.inj he)⟩

omit [DecidableEq V] [Fintype A] [DecidableEq A] in
theorem added_slices_disjoint (a : A) {i j : Fin n} (hne : i≠j) :
    Disjoint ((addedNeighborSlice N a i).map (tagOld (A:=A) i))
      ((addedNeighborSlice N a j).map (tagOld (A:=A) j)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hz
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hz'
  exact hne (congrArg (fun p : Fin n × V => p.1) (Sum.inl.inj (hx.trans hy.symm)))

omit [DecidableEq V] [DecidableEq A] in
theorem added_neighbor_count_except (a : A) (excluded : Fin n) (b : ℕ)
    (h : ∀ i,i≠excluded → b≤(addedNeighborSlice N a i).card) :
    (n-1)*b ≤ ((extensionGraph (copyJoin F) N).neighborSet (Sum.inr a)).ncard := by
  classical
  let S := Finset.univ.erase excluded
  let T (i : Fin n) := (addedNeighborSlice N a i).map (tagOld (A:=A) i)
  have hp : (S:Set (Fin n)).PairwiseDisjoint T := by
    intro i _ j _ hne
    exact added_slices_disjoint N a hne
  have hs : S.biUnion T⊆(extensionGraph (copyJoin F) N).neighborFinset (Sum.inr a) := by
    intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hi
    exact (SimpleGraph.mem_neighborFinset (extensionGraph (copyJoin F) N) (Sum.inr a) (Sum.inl (i,v))).mpr
      (Finset.mem_filter.mp hv).2
  have hcard := Finset.card_le_card hs
  rw [Finset.card_biUnion hp,SimpleGraph.card_neighborFinset_eq_degree,← SimpleGraph.ncard_neighborSet] at hcard
  have hl (i : Fin n) (hi : i∈S) : b≤(T i).card := by
    rw [show (T i).card=(addedNeighborSlice N a i).card from Finset.card_map _]
    exact h i (Finset.mem_erase.mp hi).1
  have hsum (U : Finset (Fin n)) (hu : U ⊆ S) :
      (∑ _i ∈ U,b) ≤ ∑ i ∈ U,(T i).card := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact Nat.add_le_add (hl i (hu (Finset.mem_insert_self i U)))
        (ih (fun j hj => hu (Finset.mem_insert_of_mem hj)))
  have hsum0 := hsum S (fun _ hi => hi)
  have hsize : S.card=n-1 := by simp [S,Finset.card_erase_of_mem (Finset.mem_univ excluded)]
  rw [Finset.sum_const_nat (s:=S) (f:=fun _ => b) (fun _ _ => rfl),hsize] at hsum0
  exact hsum0.trans hcard

theorem old_degree_margin (n v t : ℕ) (hn : 3≤n) (ht : 1≤t) (hv : 4*t≤v) :
    n*t+2≤(n-1)*v := by
  have hmul : (n-1)*(4*t)≤(n-1)*v := Nat.mul_le_mul_left _ hv
  have hd : n+2≤4*(n-1) := by omega
  have hmul2 : (n+2)*t≤(4*(n-1))*t := Nat.mul_le_mul_right _ hd
  have h₂ : n*t+2≤(n+2)*t := by rw [Nat.add_mul]; omega
  have he : (4*(n-1))*t=(n-1)*(4*t) := by
    rw [Nat.mul_comm 4 (n-1),Nat.mul_assoc]
  exact h₂.trans (hmul2.trans (he ▸ hmul))

theorem added_degree_margin (n p : ℕ) (hn : 3≤n) (hp : 1≤p) :
    10*p*n+2≤(n-1)*(18*p) := by
  have hnum : 10*n+2≤18*(n-1) := by omega
  have hmul : (10*n+2)*p≤(18*(n-1))*p := Nat.mul_le_mul_right _ hnum
  have hleft : 10*p*n+2≤(10*n+2)*p := by rw [Nat.add_mul]; have he : 10*n*p = 10*p*n := Nat.mul_right_comm 10 n p; omega
  have hright : (18*(n-1))*p=(n-1)*(18*p) := by
    rw [Nat.mul_comm 18 (n-1),Nat.mul_assoc]
  exact hleft.trans (hright ▸ hmul)

theorem matching_minor_margin (n v t : ℕ) (hn : 3≤n) (ht : 1≤t) (hv : 4*t≤v) :
    n*t+1≤(n/2)*v := by
  have hnum : n+1≤4*(n/2) := by omega
  have hmul : (n+1)*t≤(4*(n/2))*t := Nat.mul_le_mul_right _ hnum
  have hleft : n*t+1≤(n+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hr : (4*(n/2))*t=(n/2)*(4*t) := by
    rw [Nat.mul_comm 4 (n/2),Nat.mul_assoc]
  exact hleft.trans ((hr ▸ hmul).trans (Nat.mul_le_mul_left _ hv))

end DoubleCritical
