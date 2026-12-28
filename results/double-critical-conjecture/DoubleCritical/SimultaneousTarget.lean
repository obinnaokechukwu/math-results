module

public import DoubleCritical.LocalExtensionColorings

/-! # Lemma 2.2 target-deletion coloring.
Use the target's line cell in its varying coordinate; each other cell
has a disagreement in some coordinate fixed by both. The actual local
chosen-optimum color is available there. The assembled coloring uses
exactly the old joined palette minus the target's loss. -/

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

def targetDeletedSet (j : Fin n) (X : Set V) : Fin n→Set V :=
    fun i=>if i=j then X else ∅

/-- A coordinate serves this vertex if it is the target's own line and
varying coordinate, or a fixed-bit disagreement with the target cell. -/
def targetServedAt (c : C) (j i : Fin n) (a : Σ e,A e) : Prop :=
    (i=j ∧ a.1=c) ∨ ∃ b b',D.cell c i=some b ∧ D.cell a.1 i=some b' ∧ b≠b'

omit [Fintype V] [Fintype C] [(c : C) → Fintype (A c)] in
theorem target_every_vertex_served (c : C) (j : Fin n) (a : Σ e,A e) :
    ∃ i,D.targetServedAt c j i a := by
  classical
  by_cases he:a.1=c
  · exact ⟨j,Or.inl ⟨rfl,he⟩⟩
  · obtain ⟨i,b,b',hi,hi',hn⟩ := (disjoint_iff_conflict _ _).mp (D.disjoint c a.1 (fun h => he h.symm))
    exact ⟨i,Or.inr ⟨b,b',hi,hi',hn⟩⟩

omit [Fintype C] [DecidableEq C] in
theorem target_local_choices (hbit : IsExtension J Nbit)
    (c : C) (j : Fin n) (hj : D.cell c j=none) (X : Set V)
    (hcost : chi (deleteVertices (extensionGraph J (D.lineNeighborhood c)) (joinVertexSet X (∅:Set (A c))))=
      chi (deleteVertices J X)) :
    ∀ i : Fin n,∃ K : (deleteVertices J (targetDeletedSet j X i)).Coloring
      (Fin (chi (deleteVertices J (targetDeletedSet j X i)))),
      ∀ a : Σ e,A e,D.targetServedAt c j i a →
        ∃ k : Fin (chi (deleteVertices J (targetDeletedSet j X i))),
          ∀ z : ((targetDeletedSet j X i)ᶜ : Set V),z.val∈D.localNeighborhood a i → K z≠k := by
  classical
  intro i
  by_cases hij:i=j
  · subst i
    rw [show targetDeletedSet j X j = X from by unfold targetDeletedSet; exact ite_eq_left rfl]
    obtain ⟨K,hK⟩ := target_local_availability J (D.lineNeighborhood c) X hcost
    refine ⟨K,?_⟩
    rintro ⟨e,a⟩ (⟨_,he⟩|⟨b,b',hb,_,_⟩)
    · change e=c at he
      subst e
      obtain ⟨k,hk⟩ := hK a
      exact ⟨k,by simpa [localNeighborhood,hj] using hk⟩
    · rw [hj] at hb
      cases hb
  · rw [show targetDeletedSet j X i = ∅ from by unfold targetDeletedSet; exact ite_eq_right hij]
    cases hi : D.cell c i with
    | none => exact (hij (D.varyingAtMostOne c i j hi hj)).elim
    | some bit =>
      obtain ⟨K,hK⟩ := intact_local_availability J Nbit hbit bit
      refine ⟨emptyDeletionOptimum J K,?_⟩
      intro a ha
      rcases ha with ⟨he,_⟩|⟨b,b',hb,hb',hne⟩
      · exact (hij he).elim
      · have heb : b=bit := Option.some.inj (hb.symm.trans hi)
        subst b
        obtain ⟨k,hk⟩ := hK b' hne.symm
        refine ⟨emptyDeletionRelabel J k,?_⟩
        intro z hz
        have hz' : z.val∈Nbit b' := by simpa [localNeighborhood,hb'] using hz
        exact empty_deletion_available J Nbit K b' k hk z hz'

theorem target_palette_sum (j : Fin n) (X : Set V) :
    (∑ i : Fin n,chi (deleteVertices J (targetDeletedSet j X i)))=
      (n-1)*chi J+chi (deleteVertices J X) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  congr 1
  · calc
      (∑ i∈Finset.univ.erase j,chi (deleteVertices J (targetDeletedSet j X i)))=
        ∑ _i∈Finset.univ.erase j,chi J := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [targetDeletedSet,ite_eq_right (Finset.mem_erase.mp hi).1,chi_delete_empty]
      _=(n-1)*chi J := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  · rw [targetDeletedSet,ite_eq_left (show j=j from rfl)]

theorem simultaneous_target_chi_le (hbit : IsExtension J Nbit)
    (c : C) (j : Fin n) (hj : D.cell c j=none) (X : Set V)
    (hcost : chi (deleteVertices (extensionGraph J (D.lineNeighborhood c)) (joinVertexSet X (∅:Set (A c))))=
      chi (deleteVertices J X)) :
    chi (deleteVertices D.simultaneousGraph (removedAll (targetDeletedSet j X) ∅))≤
      (n-1)*chi J+chi (deleteVertices J X) := by
  classical
  choose old hav using D.target_local_choices hbit c j hj X hcost
  have hnew : ∀ a : ((∅:Set (Σ e,A e))ᶜ : Set (Σ e,A e)),∃ i,∃ k : Fin (chi (deleteVertices J (targetDeletedSet j X i))),
      D.available old a.val i k := by
    intro a
    obtain ⟨i,hi⟩ := D.target_every_vertex_served c j a.val
    obtain ⟨k,hk⟩ := hav i a.val hi
    exact ⟨i,k,hk⟩
  have h := D.assemble_optimal_palette_bound old hnew
  rw [target_palette_sum j X] at h
  exact h

end DoubleCritical.Cube.CellExtensions
