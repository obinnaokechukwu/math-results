module

public import DoubleCritical.SimultaneousIncident

/-! # Exact old joined palette after deleting arbitrary local sets.
All copies have separate palettes, including after deletion. The
independent added set can then be colored by one fresh color.
This supports the old-edge cases and the lower bound in the target
case of the simultaneous extension lemma. -/

@[expose] public section

namespace DoubleCritical.Cube

open ProductIsolation
open scoped BigOperators

universe u v w
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable (J : SimpleGraph V) (Y : Fin n→Set V)

noncomputable def retainedCopyColoring
    {K : Type*} (Kold : (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y)).Coloring K)
    (i : Fin n) : (deleteVertices J (Y i)).Coloring K :=
    SimpleGraph.Coloring.mk (fun v=>Kold ⟨(i,v.val),v.property⟩)
      (fun {v w} h he=>Kold.valid (v:=⟨(i,v.val),v.property⟩) (w:=⟨(i,w.val),w.property⟩) (Or.inr (show J.Adj v.val w.val from h)) he)

noncomputable def retainedCopyPalette {K : Type*} [DecidableEq K]
    (Kold : (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y)).Coloring K)
    (i : Fin n) : Finset K := by
  classical
  let _ := Fintype.ofFinite ↥((Y i)ᶜ : Set V)
  exact Finset.univ.image (retainedCopyColoring J Y Kold i)

theorem retained_palettes_disjoint {K : Type*} [DecidableEq K]
    (Kold : (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y)).Coloring K)
    {i j : Fin n} (hne : i≠j) :
    _root_.Disjoint (retainedCopyPalette J Y Kold i) (retainedCopyPalette J Y Kold j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a hi hj
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hi
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hj
  exact Kold.valid (v:=⟨(i,x.val),x.property⟩) (w:=⟨(j,y.val),y.property⟩) (Or.inl hne) (hx.trans hy.symm)

noncomputable def retainedOldColoring :
    (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y)).Coloring
      (Σ i : Fin n,Fin (chi (deleteVertices J (Y i)))) := by
  classical
  let K : ∀ i : Fin n,(deleteVertices J (Y i)).Coloring (Fin (chi (deleteVertices J (Y i)))) :=
    fun i=>Classical.choice (colorable_chi (deleteVertices J (Y i)))
  refine SimpleGraph.Coloring.mk (fun x=>⟨x.val.1,K x.val.1 ⟨x.val.2,x.property⟩⟩) ?_
  rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ hadj he
  have hij : i=j := congrArg (fun q : Σ k : Fin n,Fin (chi (deleteVertices J (Y k))) => q.1) he
  subst j
  rcases hadj with hn | ha
  · exact hn rfl
  · exact (K i).valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) (show J.Adj x y from ha) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

theorem chi_retained_old_exact :
    chi (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y))=
      ∑ i : Fin n,chi (deleteVertices J (Y i)) := by
  classical
  apply le_antisymm
  · simpa [Fintype.card_sigma,Fintype.card_fin] using
      chi_le_of_coloring _ (retainedOldColoring J Y)
  · obtain ⟨K⟩ := colorable_chi (deleteVertices (copyJoin (I:=Fin n) J) (CellExtensions.removedOld Y))
    have hloc i : chi (deleteVertices J (Y i))≤(retainedCopyPalette J Y K i).card := by
      let _ := Fintype.ofFinite ↥((Y i)ᶜ : Set V)
      exact chi_le_used_palette _ (retainedCopyColoring J Y K i)
    have hpair : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (retainedCopyPalette J Y K) := by
      intro i _ j _ hne
      exact retained_palettes_disjoint J Y K hne
    have hsumAux (s : Finset (Fin n)) :
        (∑ i ∈ s,chi (deleteVertices J (Y i))) ≤ ∑ i ∈ s,(retainedCopyPalette J Y K i).card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi]
        exact Nat.add_le_add (hloc i) ih
    have hsum := hsumAux Finset.univ
    have hu := Finset.card_biUnion (s:=(Finset.univ:Finset (Fin n))) hpair
    have hcard := Finset.card_le_univ ((Finset.univ:Finset (Fin n)).biUnion (retainedCopyPalette J Y K))
    rw [hu,Fintype.card_fin] at hcard
    exact hsum.trans hcard

namespace CellExtensions

variable {J} {Nbit : Bool→Set V} (D : CellExtensions J Nbit n A)

omit [DecidableEq C] in
theorem simultaneous_old_deletion_lower (Y : Fin n→Set V) :
    (∑ i : Fin n,chi (deleteVertices J (Y i)))≤
      chi (deleteVertices D.simultaneousGraph (removedAll Y ∅)) := by
  rw [← chi_retained_old_exact J Y]
  apply chi_le_of_hom
  exact ⟨fun x=>⟨Sum.inl x.val,x.property⟩,fun h=>h⟩

omit [DecidableEq C] in
theorem simultaneous_old_deletion_upper (Y : Fin n→Set V) :
    chi (deleteVertices D.simultaneousGraph (removedAll Y ∅))≤
      (∑ i : Fin n,chi (deleteVertices J (Y i)))+1 := by
  classical
  let K := (Σ i : Fin n,Fin (chi (deleteVertices J (Y i))))⊕Fin 1
  let old : (deleteVertices (copyJoin (I:=Fin n) J) (removedOld Y)).Coloring K :=
    SimpleGraph.Coloring.mk (fun x=>Sum.inl (retainedOldColoring J Y x))
      (fun h he=>(retainedOldColoring J Y).valid h (Sum.inl.inj he))
  obtain ⟨col⟩ := ProductIsolation.extend_after_deletion (removedOld Y) (∅:Set (Σ c,A c))
    old (fun _=>Sum.inr 0) (fun _ v _ he=>by
      change Sum.inl (retainedOldColoring J Y v) = Sum.inr (0:Fin 1) at he
      cases he)
  simpa [K,Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum] using
    chi_le_of_coloring (deleteVertices D.simultaneousGraph (removedAll Y ∅)) col

theorem simultaneous_target_exact (hbit : IsExtension J Nbit)
    (c : C) (j : Fin n) (hj : D.cell c j=none) (X : Set V)
    (hcost : chi (deleteVertices (extensionGraph J (D.lineNeighborhood c)) (joinVertexSet X (∅:Set (A c))))=
      chi (deleteVertices J X)) :
    chi (deleteVertices D.simultaneousGraph (removedAll (targetDeletedSet j X) ∅))=
      (n-1)*chi J+chi (deleteVertices J X) := by
  apply le_antisymm (D.simultaneous_target_chi_le hbit c j hj X hcost)
  have hlo:=D.simultaneous_old_deletion_lower (targetDeletedSet j X)
  rwa [target_palette_sum] at hlo

end CellExtensions
end DoubleCritical.Cube
