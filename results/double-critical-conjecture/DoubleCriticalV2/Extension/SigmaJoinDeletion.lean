module

public import DoubleCriticalV2.Extension.SigmaJoinPalette
public import DoubleCritical.ProductEndpoint
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Prod
import Lean.Elab.Tactic.Omega

/-! Literal deletion of heterogeneous factors and one reusable palette
assembly theorem for the new direct stable extension. No selector is
assumed to exist here. The avoidance witness is a genuinely retained
local class for each surviving added occurrence. -/
@[expose] public section
namespace DoubleCritical.V2

open scoped BigOperators
open DoubleCritical.ProductIsolation

def sigmaDeleted {I : Type*} {V : I → Type*} (X : ∀ i,Set (V i)) :
    Set (Σ i,V i) := {z | z.2 ∈ X z.1}

def sigmaFibre {I : Type*} {V : I → Type*}
    (Z : Set (Σ i,V i)) (i : I) : Set (V i) :=
  {x | (⟨i,x⟩ : Σ j,V j) ∈ Z}

theorem sigmaDeleted_fibre {I : Type*} {V : I → Type*}
    (Z : Set (Σ i,V i)) : sigmaDeleted (sigmaFibre Z) = Z := by
  ext z
  cases z
  rfl

def sigmaDeleteEquiv {I : Type*} {V : I → Type*} (X : ∀ i,Set (V i)) :
    ((sigmaDeleted X)ᶜ : Set (Σ i,V i)) ≃ (Σ i,((X i)ᶜ : Set (V i))) where
  toFun z := ⟨z.val.1,⟨z.val.2,z.property⟩⟩
  invFun z := ⟨⟨z.1,z.2.val⟩,z.2.property⟩
  left_inv := by rintro ⟨⟨i,x⟩,hx⟩; rfl
  right_inv := by rintro ⟨i,⟨x,hx⟩⟩; rfl

def sigmaDeleteIso {I : Type*} {V : I → Type*}
    (F : ∀ i,SimpleGraph (V i)) (X : ∀ i,Set (V i)) :
    deleteVertices (sigmaJoin F) (sigmaDeleted X) ≃g
      sigmaJoin (fun i => deleteVertices (F i) (X i)) where
  toEquiv := sigmaDeleteEquiv X
  map_rel_iff' := by
    rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩
    by_cases h : i=j
    · subst j
      change (sigmaJoin (fun i => deleteVertices (F i) (X i))).Adj
        ⟨i,⟨x,hx⟩⟩ ⟨i,⟨y,hy⟩⟩ ↔ (sigmaJoin F).Adj ⟨i,x⟩ ⟨i,y⟩
      rw [sigmaJoin_adj_same,sigmaJoin_adj_same]
      rfl
    · change (sigmaJoin (fun i => deleteVertices (F i) (X i))).Adj
        ⟨i,⟨x,hx⟩⟩ ⟨j,⟨y,hy⟩⟩ ↔ (sigmaJoin F).Adj ⟨i,x⟩ ⟨j,y⟩
      exact iff_of_true (sigmaJoin_adj_cross _ _ _ h) (sigmaJoin_adj_cross F _ _ h)

theorem chi_sigmaJoin_delete {I : Type*} {V : I → Type*}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i,SimpleGraph (V i))
    (X : ∀ i,Set (V i)) :
    chi (deleteVertices (sigmaJoin F) (sigmaDeleted X)) =
      ∑ i,chi (deleteVertices (F i) (X i)) := by
  classical
  let _ : ∀ i,Fintype ((X i)ᶜ : Set (V i)) := fun i => Fintype.ofFinite _
  rw [chi_congr (sigmaDeleteIso F X),chi_sigmaJoin]

theorem loss_sigmaJoin_delete {I : Type*} {V : I → Type*}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i,SimpleGraph (V i))
    (X : ∀ i,Set (V i)) :
    loss (sigmaJoin F) (sigmaDeleted X) = ∑ i,loss (F i) (X i) := by
  classical
  have h := loss_add_deleted_chi (sigmaJoin F) (sigmaDeleted X)
  rw [chi_sigmaJoin_delete,chi_sigmaJoin] at h
  have hs : (∑ i,loss (F i) (X i)) + (∑ i,chi (deleteVertices (F i) (X i))) =
      ∑ i,chi (F i) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => loss_add_deleted_chi (F i) (X i))
  omega

theorem loss_sigmaJoin_fibres {I : Type*} {V : I → Type*}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i,SimpleGraph (V i))
    (Z : Set (Σ i,V i)) :
    loss (sigmaJoin F) Z = ∑ i,loss (F i) (sigmaFibre Z i) := by
  simpa only [sigmaDeleted_fibre] using loss_sigmaJoin_delete F (sigmaFibre Z)

/-- The tagged coloring on the actual subtype surviving old deletion. -/
def sigmaDeletedColoring {I : Type*} {V K : I → Type*}
    {F : ∀ i,SimpleGraph (V i)} {X : ∀ i,Set (V i)}
    (C : ∀ i,(deleteVertices (F i) (X i)).Coloring (K i)) :
    (deleteVertices (sigmaJoin F) (sigmaDeleted X)).Coloring (Σ i,K i) :=
  SimpleGraph.Coloring.mk
    (fun z => ⟨z.val.1,C z.val.1 ⟨z.val.2,z.property⟩⟩)
    (by
      rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ ha hc
      change (Sigma.mk i (C i ⟨x,hx⟩) : Σ k,K k) = ⟨j,C j ⟨y,hy⟩⟩ at hc
      have hij : i=j := congrArg Sigma.fst hc
      subst j
      have hlocal : (F i).Adj x y := (sigmaJoin_adj_same F i x y).mp ha
      exact (C i).valid (v:=⟨x,hx⟩) (w:=⟨y,hy⟩) hlocal
        (eq_of_heq (Sigma.mk.inj_iff.mp hc).2))

/-- If every surviving added vertex has a retained class in one factor
which misses its neighborhood, the actual extended graph uses just the
sum of the local palettes. The hypothesis is local, not a pre-assumed
coloring or loss conclusion for the extended graph. -/
theorem sigma_extension_palette {I : Type*} {V : I → Type*} {A : Type*}
    [Fintype I] (F : ∀ i,SimpleGraph (V i))
    (N : A→Set (Σ i,V i)) (X : ∀ i,Set (V i)) (Y : Set A)
    (C : ∀ i,(deleteVertices (F i) (X i)).Coloring
      (Fin (chi (deleteVertices (F i) (X i)))))
    (h : ∀ a : (Yᶜ : Set A), ∃ i, ∃ v : ((X i)ᶜ : Set (V i)),
      ∀ x : ((X i)ᶜ : Set (V i)), C i x=C i v →
        (⟨i,x.val⟩ : Σ j,V j) ∉ N a.val) :
    (deleteVertices (extensionGraph (sigmaJoin F) N)
      (joinVertexSet (sigmaDeleted X) Y)).Colorable
      (∑ i,chi (deleteVertices (F i) (X i))) := by
  classical
  let K := Σ i,Fin (chi (deleteVertices (F i) (X i)))
  let oldC := sigmaDeletedColoring C
  have hav (a : (Yᶜ : Set A)) :
      ∃ c : K,∀ z : ((sigmaDeleted X)ᶜ : Set (Σ i,V i)),
        z.val∈N a.val → oldC z≠c := by
    obtain ⟨i,v,hv⟩ := h a
    refine ⟨⟨i,C i v⟩,?_⟩
    rintro ⟨⟨j,x⟩,hx⟩ hadj hc
    change (Sigma.mk j (C j ⟨x,hx⟩) : K) = ⟨i,C i v⟩ at hc
    have he : j=i := congrArg Sigma.fst hc
    subst j
    exact hv ⟨x,hx⟩ (eq_of_heq (Sigma.mk.inj_iff.mp hc).2) hadj
  choose c hc using hav
  obtain ⟨D⟩ := extend_after_deletion (sigmaDeleted X) Y oldC c hc
  simpa only [K,Fintype.card_sigma,Fintype.card_fin] using D.colorable

/-- The retained old subgraph supplies the lower bound as well. This is
not inferred merely from the upper coloring in the preceding theorem. -/
theorem sigma_extension_old_lower {I : Type*} {V : I → Type*} {A : Type*}
    [Fintype I] [∀ i,Fintype (V i)] [Finite A] (F : ∀ i,SimpleGraph (V i))
    (N : A→Set (Σ i,V i)) (X : ∀ i,Set (V i)) (Y : Set A) :
    chi (deleteVertices (sigmaJoin F) (sigmaDeleted X)) ≤
      chi (deleteVertices (extensionGraph (sigmaJoin F) N)
        (joinVertexSet (sigmaDeleted X) Y)) := by
  apply chi_le_of_hom
  exact ⟨fun z => ⟨Sum.inl z.val,z.property⟩,fun h => h⟩

/-- Exact target-loss gain from the old extra-color equality and the
literal local retained-class availability. -/
theorem sigma_extension_loss_gain {I : Type*} {V : I → Type*} {A : Type*}
    [Fintype I] [∀ i,Fintype (V i)] [Finite A] (F : ∀ i,SimpleGraph (V i))
    (N : A→Set (Σ i,V i)) (X : ∀ i,Set (V i))
    (hextra : chi (extensionGraph (sigmaJoin F) N)=chi (sigmaJoin F)+1)
    (C : ∀ i,(deleteVertices (F i) (X i)).Coloring
      (Fin (chi (deleteVertices (F i) (X i)))))
    (h : ∀ a : ((∅ : Set A)ᶜ : Set A), ∃ i, ∃ v : ((X i)ᶜ : Set (V i)),
      ∀ x : ((X i)ᶜ : Set (V i)), C i x=C i v →
        (⟨i,x.val⟩ : Σ j,V j) ∉ N a.val) :
    loss (extensionGraph (sigmaJoin F) N) (joinVertexSet (sigmaDeleted X) ∅) =
      loss (sigmaJoin F) (sigmaDeleted X)+1 := by
  have hupper := (chi_le_iff_colorable _ _).mpr
    (sigma_extension_palette F N X ∅ C h)
  rw [←chi_sigmaJoin_delete F X] at hupper
  have hlower := sigma_extension_old_lower F N X ∅
  have he := le_antisymm hupper hlower
  have hE := loss_add_deleted_chi (extensionGraph (sigmaJoin F) N)
    (joinVertexSet (sigmaDeleted X) (∅ : Set A))
  have hJ := loss_add_deleted_chi (sigmaJoin F) (sigmaDeleted X)
  omega

/-- Exact incidence local supply in the target factor when the deleted
old endpoint lies in a different factor. No obstruction transversal is
assumed served in an intact optimum. Restore a vertex genuinely outside
the deleted occurrence's request, preserving all other served classes. -/
theorem intact_request_incidence {V L I : Type*} [Finite V]
    {F : SimpleGraph V} {X : Set V} {B : I→Finset L} {Q : L→Set V}
    (hF : VertexCritical F) (hReq : RequestConditions F X B Q) (l : L) :
    ∃ D : Set L,l∈D ∧ Transversal B D ∧
      ∃ C : (deleteVertices F (∅ : Set V)).Coloring
          (Fin (chi (deleteVertices F (∅ : Set V)))),
        ∀ k∈D,k≠l → ServedAfterDeletion C (Q k) := by
  obtain ⟨z,hz⟩ := hReq.proper l
  obtain ⟨D,hl,hD,C,hC⟩ := hReq.incidences l z hz
  obtain ⟨C',hC'⟩ := restore_served_optimum hF z C
  obtain ⟨C'',hC''⟩ := empty_deleted_optimum_served F C'
  exact ⟨D,hl,hD,C'',fun k hk hn => hC'' _ (hC' _ (hC k hk hn))⟩

end DoubleCritical.V2
