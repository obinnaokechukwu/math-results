module

public import DoubleCritical.SimultaneousOldPalettes

/-! # Lemma 2.2 final old-edge, connectivity, and extension closure.
The only remaining construction dependency is the actual greedy
partition into the target-line cells and the unused singleton cells.
Given that partition and the exact target local extension witnesses,
all edges are checked. -/

@[expose] public section

namespace DoubleCritical.Cube.CellExtensions

open ProductIsolation
open scoped BigOperators

universe u v w
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable {J : SimpleGraph V} {Nbit : Bool→Set V}
variable (D : CellExtensions J Nbit n A)

omit [Fintype V] in
theorem singleton_removed_old (j : Fin n) (z : V) :
    removedOld (targetDeletedSet j ({z}:Set V))=({(j,z)}:Set (Fin n×V)) := by
  classical
  ext ⟨i,x⟩
  by_cases hi:i=j
  · subst i; simp [removedOld,targetDeletedSet]
  · simp [removedOld,targetDeletedSet,hi]

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem pair_same_removed_all (j : Fin n) (x y : V) :
    removedAll (targetDeletedSet j ({x,y}:Set V)) ∅=
      ({Sum.inl (j,x),Sum.inl (j,y)}:Set ((Fin n×V)⊕(Σ c,A c))) := by
  classical
  ext z
  rcases z with ⟨i,u⟩|a
  · by_cases hi:i=j
    · subst i; simp [removedAll,removedOld,joinVertexSet,targetDeletedSet]
    · simp [removedAll,removedOld,joinVertexSet,targetDeletedSet,hi]
  · simp [removedAll,joinVertexSet]

def crossDeletedSet (i j : Fin n) (x y : V) : Fin n→Set V :=
    fun k=>if k=i then {x} else if k=j then {y} else ∅

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem pair_cross_removed_all (i j : Fin n) (hne : i≠j) (x y : V) :
    removedAll (crossDeletedSet i j x y) ∅=
      ({Sum.inl (i,x),Sum.inl (j,y)}:Set ((Fin n×V)⊕(Σ c,A c))) := by
  classical
  ext z
  rcases z with ⟨k,u⟩|a
  · by_cases hi:k=i
    · subst k; simp [removedAll,removedOld,joinVertexSet,crossDeletedSet,hne]
    · by_cases hj:k=j
      · subst k; simp [removedAll,removedOld,joinVertexSet,crossDeletedSet,hi]
      · simp [removedAll,removedOld,joinVertexSet,crossDeletedSet,hi,hj]
  · simp [removedAll,joinVertexSet]

theorem cross_palette_sum (hvc : VertexCritical J) (i j : Fin n) (hne : i≠j) (x y : V) :
    (∑ k : Fin n,chi (deleteVertices J (crossDeletedSet i j x y k)))+2=n*chi J := by
  classical
  let f (k : Fin n) := chi (deleteVertices J (crossDeletedSet i j x y k))
  let g (k : Fin n) : ℕ := if k=i ∨ k=j then 1 else 0
  have hfg (k : Fin n) : f k+g k=chi J := by
    by_cases hi:k=i
    · subst k
      simp only [f]
      rw [show crossDeletedSet i j x y i = {x} from by unfold crossDeletedSet; exact ite_eq_left rfl]
      simpa [g] using hvc.2 x
    · by_cases hj:k=j
      · subst k
        simp only [f]
        rw [show crossDeletedSet i j x y j = {y} from by unfold crossDeletedSet; rw [ite_eq_right hi]; exact ite_eq_left rfl]
        simpa [g] using hvc.2 y
      · simp only [f]
        rw [show crossDeletedSet i j x y k = ∅ from by unfold crossDeletedSet; rw [ite_eq_right hi]; exact ite_eq_right hj]
        simpa [g,hi,hj] using chi_delete_empty J
  have hg : (∑ k : Fin n,g k)=2 := by
    unfold g
    rw [← Finset.sum_filter,←Finset.card_eq_sum_ones]
    have he : (Finset.univ.filter (fun k : Fin n=>k=i∨k=j))={i,j} := by ext k; simp
    rw [he,Finset.card_pair hne]
  calc
    _=(∑ k : Fin n,f k)+(∑ k : Fin n,g k) := by rw [hg]
    _=∑ k : Fin n,(f k+g k) := by rw [Finset.sum_add_distrib]
    _=∑ _ : Fin n,chi J := Finset.sum_congr rfl (fun k _=>hfg k)
    _=n*chi J := by simp

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem simultaneous_neighbor_exists (hbit : IsExtension J Nbit) (hn : 2≤n) (a : Σ c,A c) :
    (D.simultaneousNeighborhood a).Nonempty := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hne : i≠j := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  cases hi : D.cell a.1 i with
  | some b =>
    obtain ⟨z,hz⟩ := hbit.2.1 b
    exact ⟨(i,z),by simpa [simultaneousNeighborhood,localNeighborhood,hi] using hz⟩
  | none =>
    cases hj : D.cell a.1 j with
    | none => exact (hne (D.varyingAtMostOne a.1 i j hi hj)).elim
    | some b =>
      obtain ⟨z,hz⟩ := hbit.2.1 b
      exact ⟨(j,z),by simpa [simultaneousNeighborhood,localNeighborhood,hj] using hz⟩

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem simultaneous_connected (hbit : IsExtension J Nbit) (hn : 2≤n) :
    D.simultaneousGraph.Connected := by
  obtain ⟨v⟩ := hbit.2.2.1.1
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hne : i≠j := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  let anchor : ((Fin n×V)⊕(Σ c,A c)) := Sum.inl (i,v)
  have old_reachable (k : Fin n) (x : V) : D.simultaneousGraph.Reachable anchor (Sum.inl (k,x)) := by
    by_cases hk:i=k
    · subst k
      have h1 : D.simultaneousGraph.Adj anchor (Sum.inl (j,v)) := Or.inl hne
      have h2 : D.simultaneousGraph.Adj (Sum.inl (j,v)) (Sum.inl (i,x)) := Or.inl hne.symm
      exact h1.reachable.trans h2.reachable
    · exact (show D.simultaneousGraph.Adj anchor (Sum.inl (k,x)) from Or.inl hk).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨anchor,?_⟩
  intro z
  rcases z with ⟨k,x⟩|a
  · exact old_reachable k x
  · obtain ⟨⟨k,x⟩,hx⟩ := D.simultaneous_neighbor_exists hbit hn a
    exact (old_reachable k x).trans (show D.simultaneousGraph.Adj (Sum.inl (k,x)) (Sum.inr a) from hx).reachable

theorem simultaneous_old_vertex_critical (hvc : VertexCritical J) (hn : 2≤n) :
    VertexCritical (copyJoin (I:=Fin n) J) := by
  obtain ⟨v⟩ := hvc.1
  refine ⟨⟨(⟨0,by omega⟩,v)⟩,?_⟩
  rintro ⟨j,z⟩
  rw [← singleton_removed_old j z,chi_retained_old_exact,target_palette_sum,chi_copyJoin,Fintype.card_fin]
  have h := hvc.2 z
  have hm : n*chi J=(n-1)*chi J+chi J := by
    have hn1 : (n-1)+1=n := Nat.sub_add_cancel (show 1≤n by omega)
    calc
      n*chi J = ((n-1)+1)*chi J := congrArg (fun k : ℕ => k*chi J) hn1.symm
      _ = (n-1)*chi J+chi J := by rw [Nat.add_mul,Nat.one_mul]
  omega

theorem simultaneous_isExtension (hbit : IsExtension J Nbit) (hn : 2≤n) :
    IsExtension (copyJoin (I:=Fin n) J) D.simultaneousNeighborhood := by
  classical
  obtain ⟨c,_⟩ := D.cover (fun _=>false)
  obtain ⟨a⟩ := D.nonempty c
  refine ⟨⟨⟨c,a⟩⟩,D.simultaneous_neighbor_exists hbit hn,
    simultaneous_old_vertex_critical hbit.2.2.1 hn,D.simultaneous_extra_color hbit,?_⟩
  rintro b ⟨j,z⟩ hz
  exact D.simultaneous_incident_loss_two hbit b j z hz

/-- Every old loss-one edge has its exact target line. Then the graph
constructed by Lemma 2.2 is connected and double-critical. -/
theorem simultaneous_doubleCritical (hbit : IsExtension J Nbit) (hn : 2≤n)
    (htarget : ∀ j : Fin n,∀ x y : V,J.Adj x y → loss J {x,y}=1 →
      ∃ c : C,D.cell c j=none ∧
        chi (deleteVertices (extensionGraph J (D.lineNeighborhood c))
          (joinVertexSet {x,y} (∅:Set (A c))))=chi (deleteVertices J {x,y})) :
    IsDoubleCritical D.simultaneousGraph := by
  classical
  have hvc := hbit.2.2.1
  have hchi := D.simultaneous_extra_color hbit
  rw [chi_copyJoin,Fintype.card_fin] at hchi
  refine ⟨D.simultaneous_connected hbit hn,?_⟩
  rintro (⟨i,x⟩|a) (⟨j,y⟩|b) hadj
  · have hlower := chi_delete_pair_bound D.simultaneousGraph (Sum.inl (i,x)) (Sum.inl (j,y))
    by_cases he:i=j
    · subst j
      have hj : J.Adj x y := hadj.resolve_left (fun h=>h rfl)
      have hx := hvc.2 x
      have hsub : ({x,y}ᶜ:Set V)⊆{x}ᶜ := by
        intro v hv hxv
        have he : v=x := Set.mem_singleton_iff.mp hxv
        exact hv (by simp [he])
      have hmon := chi_induce_mono J hsub
      have hbound := chi_delete_pair_bound J x y
      have hmass : n*chi J=(n-1)*chi J+chi J := by
        have hn1 : (n-1)+1=n := Nat.sub_add_cancel (show 1≤n by omega)
        calc
          n*chi J = ((n-1)+1)*chi J := congrArg (fun k : ℕ => k*chi J) hn1.symm
          _ = (n-1)*chi J+chi J := by rw [Nat.add_mul,Nat.one_mul]
      by_cases h2 : chi (deleteVertices J {x,y})+2=chi J
      · have hu := D.simultaneous_old_deletion_upper (targetDeletedSet i ({x,y}:Set V))
        rw [target_palette_sum,pair_same_removed_all i x y] at hu
        omega
      · have h1 : loss J {x,y}=1 := by
          change chi (deleteVertices J {x,y})≤chi (deleteVertices J {x}) at hmon
          unfold loss
          omega
        obtain ⟨c,hc,hcost⟩ := htarget i x y hj h1
        have hu := D.simultaneous_target_chi_le hbit c i hc {x,y} hcost
        rw [pair_same_removed_all i x y] at hu
        have hsum := loss_add_deleted_chi J ({x,y}:Set V)
        omega
    · have hu := D.simultaneous_old_deletion_upper (crossDeletedSet i j x y)
      rw [pair_cross_removed_all i j he x y] at hu
      have hs := cross_palette_sum (J:=J) hvc i j he x y
      omega
  · have h := D.simultaneous_incident_loss_two hbit b i x hadj
    have he : ({Sum.inl (i,x),Sum.inr b}:Set ((Fin n×V)⊕(Σ c,A c)))=
      {Sum.inr b,Sum.inl (i,x)} := by ext z; simp [or_comm]
    rwa [he]
  · exact D.simultaneous_incident_loss_two hbit a j y hadj
  · exact False.elim hadj

end DoubleCritical.Cube.CellExtensions
