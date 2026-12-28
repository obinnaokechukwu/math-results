module

public import DoubleCritical.SimultaneousBlocking
public import DoubleCritical.AddedDegreeAndMinorBounds
public import DoubleCritical.CliqueMinorMonotonicity
import Lean.Elab.Tactic.Omega

/-! Degree and complete-minor margins for an actual cell extension.
Each added vertex has at most one varying coordinate: every other
coordinate uses one of the original common bit neighborhoods. -/

@[expose] public section
namespace DoubleCritical.Cube.CellExtensions

open DoubleCritical ProductIsolation

universe u v w
variable {V : Type u} {C : Type v} {A : C→Type w}
variable [Fintype V] [Fintype C] [∀ c,Fintype (A c)]
variable {n : ℕ} {J : SimpleGraph V} {Nbit : Bool→Set V}

theorem simultaneous_degree_minor
    (D : CellExtensions J Nbit n A) (p : ℕ)
    (hn : 3≤n) (hp : 1≤p) (hJ : chi J=10*p)
    (hV : 4*(10*p)≤Fintype.card V)
    (hbit : ∀ b : Bool,18*p≤(Nbit b).ncard)
    (hchi : chi D.simultaneousGraph=n*chi J+1) :
    (∀ x,chi D.simultaneousGraph+1≤(D.simultaneousGraph.neighborSet x).ncard) ∧
      HasCliqueMinor D.simultaneousGraph (chi D.simultaneousGraph) := by
  classical
  have hχ : chi D.simultaneousGraph+1=n*(10*p)+2 := by rw [hchi,hJ]
  constructor
  · intro x
    cases x with
    | inl x =>
      rcases x with ⟨i,z⟩
      rw [hχ]
      exact (old_degree_margin n (Fintype.card V) (10*p) hn (by omega) hV).trans
        (old_vertex_neighbor_count J D.simultaneousNeighborhood i z)
    | inr a =>
      obtain ⟨j,hj⟩ : ∃ j : Fin n,∀ k : Fin n,k≠j → ∃ b,D.cell a.1 k=some b := by
        by_cases h : ∃ j : Fin n,D.cell a.1 j=none
        · obtain ⟨j,hj⟩ := h
          refine ⟨j,?_⟩
          intro k hk
          cases he : D.cell a.1 k with
          | none => exact (hk (D.varyingAtMostOne a.1 k j he hj)).elim
          | some b => exact ⟨b,rfl⟩
        · let j : Fin n := ⟨0,by omega⟩
          refine ⟨j,?_⟩
          intro k _
          cases he : D.cell a.1 k with
          | none => exact (h ⟨k,he⟩).elim
          | some b => exact ⟨b,rfl⟩
      have hs (k : Fin n) (hk : k≠j) : 18*p≤(addedNeighborSlice D.simultaneousNeighborhood a k).card := by
        obtain ⟨b,hb⟩ := hj k hk
        have he : (addedNeighborSlice D.simultaneousNeighborhood a k : Set V)=Nbit b := by
          ext z
          change z∈addedNeighborSlice D.simultaneousNeighborhood a k ↔ z∈Nbit b
          simp only [addedNeighborSlice,Finset.mem_filter,Finset.mem_univ,true_and,
            simultaneousNeighborhood,Set.mem_ofPred_eq,localNeighborhood,hb]
        rw [←Set.ncard_coe_finset,he]
        exact hbit b
      have hl := added_neighbor_count_except J D.simultaneousNeighborhood a j (18*p) hs
      rw [hχ,Nat.mul_comm n (10*p)]
      exact (added_degree_margin n p hn hp).trans hl
  · have hle : chi D.simultaneousGraph≤(n/2)*Fintype.card V := by
      rw [hchi,hJ]
      exact matching_minor_margin n (Fintype.card V) (10*p) hn (by omega) hV
    exact hasCliqueMinor_mono_order D.simultaneousGraph hle
      (extension_has_matching_minor J D.simultaneousNeighborhood)

end DoubleCritical.Cube.CellExtensions
