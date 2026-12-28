module

public import DoubleCritical.ProductGraph
public import DoubleCritical.Extension
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # §7.1 clique-minor model and degrees.
Use pairwise disjoint connected branch sets, with an edge between every
two distinct sets: the standard complete graph minor certificate.
Pair old copies and match their vertices. The branch sets have two
vertices each, so all connectivity and adjacency claims are direct.
The stable extension never changes old edges. -/

@[expose] public section

namespace DoubleCritical

open ProductIsolation

universe u v w
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {A : Type v} [Fintype A] [DecidableEq A]
variable {I : Type w} [Fintype I] [DecidableEq I]

structure CliqueBranchModel (G : SimpleGraph V) (I : Type w) where
  branch : I→Finset V
  connected : ∀ i,(G.induce (branch i:Set V)).Connected
  disjoint : ∀ i j,i≠j → Disjoint (branch i) (branch j)
  between : ∀ i j,i≠j → ∃ x∈branch i,∃ y∈branch j,G.Adj x y

/-- The order of a complete minor is represented by Fin k. -/
def HasCliqueMinor (G : SimpleGraph V) (k : ℕ) : Prop :=
    Nonempty (CliqueBranchModel G (Fin k))

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem branch_model_reindex (G : SimpleGraph V) (B : CliqueBranchModel G I) :
    HasCliqueMinor G (Fintype.card I) := by
  classical
  let e := Fintype.equivFin I
  exact ⟨⟨fun i => B.branch (e.symm i), fun i => B.connected (e.symm i),
    fun i j he => B.disjoint _ _ (fun h => he (e.symm.injective h)),
    fun i j he => B.between _ _ (fun h => he (e.symm.injective h))⟩⟩

variable (F : SimpleGraph V) {n : ℕ} (N : A→Set (Fin n×V))

abbrev PairIndex (V : Type u) (n : ℕ) := Fin (n/2)×V

def evenCopy (i : Fin (n/2)) : Fin n := ⟨2*i.val,by have := i.isLt; omega⟩
def oddCopy (i : Fin (n/2)) : Fin n := ⟨2*i.val+1,by have := i.isLt; omega⟩

theorem even_odd_ne (i j : Fin (n/2)) : evenCopy i≠oddCopy j := by
  intro he
  have hv := congrArg Fin.val he
  change 2*i.val=2*j.val+1 at hv
  omega

theorem even_injective : Function.Injective (evenCopy (n:=n)) := by
  intro i j he
  apply Fin.ext
  have hv:=congrArg Fin.val he
  change 2*i.val=2*j.val at hv
  omega

theorem odd_injective : Function.Injective (oddCopy (n:=n)) := by
  intro i j he
  apply Fin.ext
  have hv:=congrArg Fin.val he
  change 2*i.val+1=2*j.val+1 at hv
  omega

def leftBranch (a : PairIndex V n) : (Fin n×V)⊕A := Sum.inl (evenCopy a.1,a.2)
def rightBranch (a : PairIndex V n) : (Fin n×V)⊕A := Sum.inl (oddCopy a.1,a.2)

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
theorem left_branch_injective : Function.Injective (leftBranch (V:=V) (A:=A) (n:=n)) := by
  intro a b he
  have he' := Sum.inl.inj he
  exact Prod.ext (even_injective (congrArg (fun p : Fin n × V => p.1) he'))
    (congrArg (fun p : Fin n × V => p.2) he')

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
theorem right_branch_injective : Function.Injective (rightBranch (V:=V) (A:=A) (n:=n)) := by
  intro a b he
  have he' := Sum.inl.inj he
  exact Prod.ext (odd_injective (congrArg (fun p : Fin n × V => p.1) he'))
    (congrArg (fun p : Fin n × V => p.2) he')

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
theorem cross_branch_ne (a b : PairIndex V n) :
    leftBranch (A:=A) a≠rightBranch (A:=A) b :=
    fun he=>even_odd_ne a.1 b.1 (congrArg Prod.fst (Sum.inl.inj he))

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
theorem cross_branch_adjacent (a b : PairIndex V n) :
    (extensionGraph (copyJoin F) N).Adj (leftBranch a) (rightBranch b) :=
    Or.inl (even_odd_ne a.1 b.1)

def matchedBranch (a : PairIndex V n) : Finset ((Fin n×V)⊕A) := {leftBranch a,rightBranch a}

omit [Fintype V] [Fintype A] in
theorem matched_branch_connected (a : PairIndex V n) :
    ((extensionGraph (copyJoin F) N).induce (matchedBranch (A:=A) a:Set ((Fin n×V)⊕A))).Connected := by
  classical
  let x : (matchedBranch (A:=A) a:Set ((Fin n×V)⊕A)) := ⟨leftBranch a,by simp [matchedBranch]⟩
  let y : (matchedBranch (A:=A) a:Set ((Fin n×V)⊕A)) := ⟨rightBranch a,by simp [matchedBranch]⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨x,?_⟩
  intro z
  have hz : z.val=leftBranch (A:=A) a ∨ z.val=rightBranch (A:=A) a := by simpa [matchedBranch] using z.property
  rcases hz with hz|hz
  · have he : z=x := Subtype.ext hz
    subst z; exact SimpleGraph.Reachable.refl _
  · have he : z=y := Subtype.ext hz
    subst z
    exact (show ((extensionGraph (copyJoin F) N).induce (matchedBranch (A:=A) a:Set ((Fin n×V)⊕A))).Adj x y from
      cross_branch_adjacent F N a a).reachable

omit [Fintype V] [Fintype A] in
theorem matched_branch_disjoint {a b : PairIndex V n} (hne : a≠b) :
    Disjoint (matchedBranch (A:=A) a) (matchedBranch (A:=A) b) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  simp only [matchedBranch,Finset.mem_insert,Finset.mem_singleton] at hz hz'
  rcases hz with he|he <;> rcases hz' with he'|he'
  · exact hne (left_branch_injective (he.symm.trans he'))
  · exact cross_branch_ne a b (he.symm.trans he')
  · exact cross_branch_ne b a (he'.symm.trans he)
  · exact hne (right_branch_injective (he.symm.trans he'))

noncomputable def matchingMinor :
    CliqueBranchModel (extensionGraph (copyJoin F) N) (PairIndex V n) where
  branch:=matchedBranch
  connected:=matched_branch_connected F N
  disjoint:=fun _ _ hne=>matched_branch_disjoint hne
  between:=fun a b _=>⟨leftBranch a,by simp [matchedBranch],rightBranch b,by simp [matchedBranch],
    cross_branch_adjacent F N a b⟩

omit [Fintype A] in
theorem extension_has_matching_minor :
    HasCliqueMinor (extensionGraph (copyJoin F) N) ((n/2)*Fintype.card V) := by
  simpa [PairIndex,Fintype.card_prod,Fintype.card_fin] using branch_model_reindex _ (matchingMinor F N)

omit [DecidableEq V] [DecidableEq A] in
/-- All vertices in different old factors remain neighbors of an old vertex. -/
theorem old_vertex_neighbor_count (i : Fin n) (x : V) :
    (n-1)*Fintype.card V ≤
      ((extensionGraph (copyJoin F) N).neighborSet (Sum.inl (i,x))).ncard := by
  classical
  let S := (Finset.univ.erase i).product (Finset.univ : Finset V)
  let f : (Fin n×V)↪((Fin n×V)⊕A) := Function.Embedding.inl
  have hsub : S.map f⊆(extensionGraph (copyJoin F) N).neighborFinset (Sum.inl (i,x)) := by
    intro z hz
    obtain ⟨⟨j,y⟩,hj,rfl⟩ := Finset.mem_map.mp hz
    have hj' := (Finset.mem_erase.mp (Finset.mem_product.mp hj).1).1
    exact (SimpleGraph.mem_neighborFinset (extensionGraph (copyJoin F) N) (Sum.inl (i,x)) (Sum.inl (j,y))).mpr
      (Or.inl hj'.symm)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map] at hc
  dsimp only [S] at hc
  rw [Finset.product_eq_sprod,Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ i)] at hc
  simp only [Finset.card_univ,Fintype.card_fin,SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.ncard_neighborSet] at hc
  exact hc

end DoubleCritical
