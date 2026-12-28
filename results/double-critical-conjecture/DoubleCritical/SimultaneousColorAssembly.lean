module

public import DoubleCritical.SimultaneousBlocking
public import Mathlib.Data.Fintype.Sigma

/-! # Simultaneous extension: actual deleted-graph color assembly.
Each retained old copy has its own optimal palette (possibly smaller
after deletion). A retained added vertex may choose any available
color in any coordinate. The dependent sum palette tags colors by
their coordinate; no cross-coordinate color conflicts or hidden
extra fresh colors are introduced. -/

@[expose] public section

namespace DoubleCritical.Cube.CellExtensions

open ProductIsolation
open scoped BigOperators

universe u v w r
variable {V : Type u} [Fintype V]
variable {C : Type v} [Fintype C] [DecidableEq C]
variable {A : C→Type w} [∀ c,Fintype (A c)]
variable {n : ℕ}
variable {J : SimpleGraph V} {Nbit : Bool→Set V}
variable (D : CellExtensions J Nbit n A)

def removedOld (Y : Fin n→Set V) : Set (Fin n×V) := {z | z.2∈Y z.1}

def removedAll (Y : Fin n→Set V) (Z : Set (Σ c,A c)) : Set ((Fin n×V)⊕(Σ c,A c)) :=
    joinVertexSet (removedOld Y) Z

def available {Y : Fin n→Set V} {K : Fin n→Type r}
    (old : ∀ i,(deleteVertices J (Y i)).Coloring (K i))
    (a : Σ c,A c) (i : Fin n) (k : K i) : Prop :=
    ∀ z : ((Y i)ᶜ : Set V),z.val∈D.localNeighborhood a i → old i z≠k

omit [Fintype V] [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
theorem assemble_coloring {Y : Fin n→Set V} {Z : Set (Σ c,A c)} {K : Fin n→Type r}
    (old : ∀ i,(deleteVertices J (Y i)).Coloring (K i))
    (hnew : ∀ a : (Zᶜ : Set (Σ c,A c)),∃ i,∃ k : K i,D.available old a.val i k) :
    Nonempty ((deleteVertices D.simultaneousGraph (removedAll Y Z)).Coloring (Σ i,K i)) := by
  classical
  choose pick color hcolor using hnew
  let col : ((removedAll Y Z)ᶜ : Set ((Fin n×V)⊕(Σ c,A c)))→(Σ i,K i) :=
    fun x=>match x with
      | ⟨Sum.inl (i,v),hv⟩=>⟨i,old i ⟨v,hv⟩⟩
      | ⟨Sum.inr a,ha⟩=>⟨pick ⟨a,ha⟩,color ⟨a,ha⟩⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  rintro ⟨x|a,hx⟩ ⟨y|b,hy⟩ hadj he
  · rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    change (⟨i,old i ⟨x,hx⟩⟩ : Σ k,K k)=⟨j,old j ⟨y,hy⟩⟩ at he
    have hij := (Sigma.mk.inj_iff.mp he).1
    subst j
    rcases hadj with h | h
    · exact h rfl
    · exact (old i).valid (show (deleteVertices J (Y i)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from h) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  · rcases x with ⟨i,x⟩
    let b₀ : (Zᶜ : Set (Σ c,A c)) := ⟨b,hy⟩
    change (⟨i,old i ⟨x,hx⟩⟩ : Σ k,K k)=⟨pick b₀,color b₀⟩ at he
    have hi : i=pick b₀ := (Sigma.mk.inj_iff.mp he).1
    subst i
    exact hcolor b₀ ⟨x,hx⟩ hadj (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  · rcases y with ⟨i,y⟩
    let a₀ : (Zᶜ : Set (Σ c,A c)) := ⟨a,hx⟩
    change (⟨pick a₀,color a₀⟩ : Σ k,K k)=⟨i,old i ⟨y,hy⟩⟩ at he
    have hi : i=pick a₀ := (Sigma.mk.inj_iff.mp he).1.symm
    subst i
    exact hcolor a₀ ⟨y,hy⟩ hadj (eq_of_heq (Sigma.mk.inj_iff.mp he).2).symm
  · exact hadj

omit [DecidableEq C] in
theorem assemble_optimal_palette_bound {Y : Fin n→Set V} {Z : Set (Σ c,A c)}
    (old : ∀ i,(deleteVertices J (Y i)).Coloring (Fin (chi (deleteVertices J (Y i)))))
    (hnew : ∀ a : (Zᶜ : Set (Σ c,A c)),∃ i,∃ k : Fin (chi (deleteVertices J (Y i))),
      D.available old a.val i k) :
    chi (deleteVertices D.simultaneousGraph (removedAll Y Z))≤
      ∑ i : Fin n,chi (deleteVertices J (Y i)) := by
  classical
  obtain ⟨col⟩ := D.assemble_coloring old hnew
  simpa [Fintype.card_sigma,Fintype.card_fin] using
    chi_le_of_coloring (deleteVertices D.simultaneousGraph (removedAll Y Z)) col

omit [Fintype C] [DecidableEq C] [(c : C) → Fintype (A c)] in
/-- An optimum blocking only one bit makes the other bit available.
An unblocked new vertex has an actual color absent from its neighborhood. -/
theorem unblocked_available (K : J.Coloring (Fin (chi J))) (N : A c→Set V) (a : A c)
    (h : ¬Blocked K N a) :
    ∃ k : Fin (chi J),∀ v : V,v∈N a → K v≠k := by
  classical
  by_contra hn
  apply h
  intro k
  by_contra hm
  apply hn
  exact ⟨k,fun v hv he=>hm ⟨v,hv,he⟩⟩

end DoubleCritical.Cube.CellExtensions
