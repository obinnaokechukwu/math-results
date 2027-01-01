module

public import DoubleCriticalV2.Extension.LayoutEndpointPalette
public import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega

/-! Revised Theorem 2.1, exact stable extension of a heterogeneous
join. All edge conditions use the actual new graph. Loss-one old
edges are covered by the specified targets; loss-two old edges retain
their loss by the general stable-addition upper coloring. -/
@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.ProductIsolation
open scoped BigOperators

/-- Deleting only old vertices of a stable extension leaves a stable
extension of the actually retained old graph, up to this literal iso. -/
def extensionDeleteOldIso {V A : Type*} (J : SimpleGraph V)
    (N : A→Set V) (Z : Set V) :
    deleteVertices (extensionGraph J N) (joinVertexSet Z (∅:Set A)) ≃g
      extensionGraph (deleteVertices J Z)
        (fun a => {z : (Zᶜ : Set V) | z.val∈N a}) where
  toEquiv :=
    { toFun := fun z => match z with
        | ⟨Sum.inl x,hx⟩ => Sum.inl ⟨x,hx⟩
        | ⟨Sum.inr a,_⟩ => Sum.inr a
      invFun := fun z => match z with
        | Sum.inl x => ⟨Sum.inl x.val,x.property⟩
        | Sum.inr a => ⟨Sum.inr a,by simp [joinVertexSet]⟩
      left_inv := by rintro ⟨x|a,h⟩ <;> rfl
      right_inv := by rintro (⟨x,h⟩|a) <;> rfl }
  map_rel_iff' := by
    rintro ⟨x|a,hx⟩ ⟨y|b,hy⟩ <;> rfl

theorem extension_old_deletion_upper {V A : Type*} [Finite V] [Finite A]
    (J : SimpleGraph V) (N : A→Set V) (Z : Set V) :
    chi (deleteVertices (extensionGraph J N) (joinVertexSet Z ∅)) ≤
      chi (deleteVertices J Z)+1 := by
  rw [chi_congr (extensionDeleteOldIso J N Z)]
  exact extension_chi_le (deleteVertices J Z) (fun a => {z : (Zᶜ : Set V) | z.val∈N a})

theorem extension_old_loss_preserved {V A : Type*} [Finite V] [Finite A]
    (J : SimpleGraph V) (N : A→Set V) (Z : Set V)
    (hextra : chi (extensionGraph J N)=chi J+1) :
    loss J Z ≤ loss (extensionGraph J N) (joinVertexSet Z ∅) := by
  have hu := extension_old_deletion_upper J N Z
  have hl := loss_add_deleted_chi (extensionGraph J N) (joinVertexSet Z (∅:Set A))
  have hj := loss_add_deleted_chi J Z
  omega

theorem old_pair_deleted_set {V A : Type*} (x y : V) :
    joinVertexSet ({x,y}:Set V) (∅:Set A) = {Sum.inl x,Sum.inl y} := by
  ext z
  cases z <;> simp [joinVertexSet]

theorem vertexCritical_pair_loss {V : Type*} [Finite V]
    (J : SimpleGraph V) (hJ : VertexCritical J) (x y : V) :
    1≤loss J {x,y} ∧ loss J {x,y}≤2 := by
  have hsub : ({x,y}ᶜ : Set V) ⊆ {x}ᶜ := by
    intro z hz h
    exact hz (Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp h)))
  have hm := chi_induce_mono J hsub
  change chi (deleteVertices J {x,y})≤chi (deleteVertices J {x}) at hm
  have hx := hJ.2 x
  have hl := loss_add_deleted_chi J {x,y}
  have hu := chi_delete_pair_bound J x y
  omega

/-- A connected old graph and a genuine neighbor of each new stable
vertex suffice for connectedness, independently of the chosen layout. -/
theorem extension_connected_of_neighbors {V A : Type*}
    (J : SimpleGraph V) (N : A→Set V) (hJ : J.Connected)
    (hn : ∀ a,(N a).Nonempty) : (extensionGraph J N).Connected := by
  obtain ⟨x⟩ := hJ.nonempty
  let f : J →g extensionGraph J N := ⟨Sum.inl,fun h => h⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Sum.inl x,?_⟩
  intro z
  cases z with
  | inl y => exact (hJ x y).map f
  | inr a =>
    obtain ⟨y,hy⟩ := hn a
    exact ((hJ x y).map f).trans
      (show (extensionGraph J N).Adj (Sum.inl y) (Sum.inr a) from hy).reachable

/-- Any actual stable extension satisfying the stated old loss-one
condition is double-critical. This uses old loss preservation for loss
two, exact target gain for loss one, and the actual incident endpoints. -/
theorem extension_doubleCritical_of_old_one {V A : Type*} [Finite V] [Finite A]
    (J : SimpleGraph V) (N : A→Set V) (h : IsExtension J N)
    (htarget : ∀ x y : V,J.Adj x y → loss J {x,y}=1 →
      loss (extensionGraph J N) (joinVertexSet {x,y} (∅:Set A))=2) :
    IsDoubleCritical (extensionGraph J N) := by
  classical
  have hJ := h.2.2.1
  have hextra := h.2.2.2.1
  have hincident := h.2.2.2.2
  refine ⟨extension_connected_of_neighbors J N (vertexCritical_connected J hJ) h.2.1,?_⟩
  rintro (x|a) (y|b) hadj
  · have hbound := vertexCritical_pair_loss J hJ x y
    have he : joinVertexSet ({x,y}:Set V) (∅:Set A)={Sum.inl x,Sum.inl y} :=
      old_pair_deleted_set x y
    have hl : 2≤loss (extensionGraph J N) (joinVertexSet {x,y} (∅:Set A)) := by
      by_cases h1 : loss J {x,y}=1
      · exact (htarget x y hadj h1).ge
      · have h2 : loss J {x,y}=2 := by omega
        rw [←h2]
        exact extension_old_loss_preserved J N {x,y} hextra
    have hs := loss_add_deleted_chi (extensionGraph J N) {Sum.inl x,Sum.inl y}
    have hu := chi_delete_pair_bound (extensionGraph J N) (Sum.inl x) (Sum.inl y)
    rw [he] at hl
    omega
  · have hh := hincident b x hadj
    have he : ({Sum.inl x,Sum.inr b}:Set (V⊕A))={Sum.inr b,Sum.inl x} := by
      ext z
      simp [or_comm]
    rwa [he]
  · exact hincident a y hadj
  · exact False.elim hadj

namespace TargetLayout

variable {n : ℕ} {I : Type*} {V : I→Type*} {T : Type*}
variable {J : T→Type*} {L : T→Type*} {B : ∀ t,J t→Finset (L t)}
variable (slot : Fin n↪I) (factor : T→I)
variable (D : TargetLayout B (targetBits slot factor))
variable (Q : ∀ t,L t→Set (V (factor t)))
variable (F : ∀ i,SimpleGraph (V i)) (X : ∀ t,Set (V (factor t)))
variable (β : ∀ k,V (slot k)→Bool)
variable [Fintype I] [∀ i,Fintype (V i)] [Fintype T]

theorem layout_incident_loss_two (hn : 0<n)
    (hF : ∀ i,VertexCritical (F i))
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t))
    (a : D.Occurrence) (z : Σ i,V i) (hz : z∈D.neighborhood slot factor Q β a) :
    chi (deleteVertices (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β))
      {Sum.inr a,Sum.inl z})+2 =
      chi (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β)) := by
  let _ : Finite D.Occurrence := D.occurrence_finite
  let _ : Nonempty I := ⟨slot ⟨0,hn⟩⟩
  have hJ := sigmaJoin_vertexCritical F hF
  have he := D.layout_extra_of_requests slot factor Q F X β hbit hReq
  rcases a with a|y
  · obtain ⟨C,hC⟩ := D.target_endpoint_palette slot factor Q F X β hF hbit hReq a.1 a.2 z hz
    exact sigma_extension_endpoint_from_palette F (D.neighborhood slot factor Q β)
      (Sum.inl a) z hJ he C hC
  · obtain ⟨C,hC⟩ := D.leftover_endpoint_palette slot factor Q F β hbit y z hz
    exact sigma_extension_endpoint_from_palette F (D.neighborhood slot factor Q β)
      (Sum.inr y) z hJ he C hC

/-- All five extension fields are now derived on the very same
actual occurrence graph. The block-index nonemptiness follows from
the actual local obstruction condition at an optimum (no padding or
extra existence premise). -/
theorem layout_isExtension (hn : 0<n)
    (hF : ∀ i,VertexCritical (F i))
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t)) :
    IsExtension (sigmaJoin F) (D.neighborhood slot factor Q β) := by
  classical
  let _ : Finite D.Occurrence := D.occurrence_finite
  let _ : Nonempty I := ⟨slot ⟨0,hn⟩⟩
  have hj (t : T) : Nonempty (J t) := by
    obtain ⟨C⟩ := colorable_chi (F (factor t))
    obtain ⟨g,_⟩ := (hReq t).obstruction C
    exact ⟨g⟩
  obtain ⟨a,_⟩ := D.active_occurrence_exists hj (fun _ => false)
  refine ⟨⟨a⟩,?_,sigmaJoin_vertexCritical F hF,
    D.layout_extra_of_requests slot factor Q F X β hbit hReq,?_⟩
  · exact D.neighborhood_nonempty slot factor Q β hn
      (fun t => (hReq t).proper) (fun k => (hbit k).2.1)
  · exact D.layout_incident_loss_two slot factor Q F X β hn hF hbit hReq

/-- Every old loss-one edge resides within one factor. If its exact
tagged image is among the targets, the actual extension is connected
and double-critical, including old loss-two and new-old edges. -/
theorem layout_doubleCritical (hn : 0<n)
    (hF : ∀ i,VertexCritical (F i))
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t))
    (hcover : ∀ i (x y : V i),(F i).Adj x y → loss (F i) {x,y}=1 →
      ∃ t,(fun z : V (factor t) => (⟨factor t,z⟩ : Σ j,V j)) '' X t =
        {⟨i,x⟩,⟨i,y⟩}) :
    IsDoubleCritical (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β)) := by
  classical
  let _ : Finite D.Occurrence := D.occurrence_finite
  apply extension_doubleCritical_of_old_one _ _
    (D.layout_isExtension slot factor Q F X β hn hF hbit hReq)
  intro u v hadj h1
  obtain ⟨i,x,y,hu,hv,ha,hl⟩ := sigmaJoin_loss_one_targets F hF u v hadj h1
  obtain ⟨t,ht⟩ := hcover i x y ha hl
  have hg := D.layout_target_loss_gain slot factor Q F X β hbit hReq t
  rw [ht,←hu,←hv,h1] at hg
  exact hg

end TargetLayout

/-- The tagged target's old loss is exactly the loss in its own
factor, not merely bounded by it. -/
theorem sigmaJoin_loss_factorImage {I : Type*} {V : I→Type*}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i,SimpleGraph (V i))
    (i : I) (X : Set (V i)) :
    loss (sigmaJoin F) ((fun x : V i => (⟨i,x⟩ : Σ j,V j)) '' X) =
      loss (F i) X := by
  classical
  let f := fun j => loss (F j) (oneFactorDeletion i X j)
  have hz : (∑ j ∈ (Finset.univ : Finset I).erase i,f j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    dsimp [f]
    rw [oneFactorDeletion_other i j X (Finset.mem_erase.mp hj).1]
    simp [loss,chi_delete_empty]
  have he := Finset.sum_erase_add (Finset.univ : Finset I) f (Finset.mem_univ i)
  rw [hz,zero_add] at he
  rw [←sigmaDeleted_oneFactor,loss_sigmaJoin_delete]
  change (∑ j,f j)=loss (F i) X
  rw [←he]
  exact congrArg (loss (F i)) (oneFactorDeletion_same i X)

/-- The manuscript uses j = ceil(log₂(s0(b+4))); this canonical natural
ceiling log provides precisely its power capacity. -/
theorem selector_capacity_clog (s0 b : ℕ) :
    s0*(b+4)≤2^(Nat.clog 2 (s0*(b+4))) :=
  Nat.le_pow_clog (by decide) _

/-- Revised direct simultaneous extension theorem. Actual heterogeneous
factor carriers, target/request data, finite selector capacity and the
strict reserved-cell bound are the manuscript hypotheses. The result
provides the real unique layout and its stable extension, exact gain
for every target, and the optional all-loss-one-edge consequence. -/
theorem direct_simultaneous_extension_theorem {n : ℕ}
    {I T : Type*} {V : I→Type*} {J L : T→Type*}
    [Fintype I] [∀ i,Fintype (V i)] [Fintype T] [∀ t,Fintype (J t)]
    (F : ∀ i,SimpleGraph (V i)) (slot : Fin n↪I) (β : ∀ k,V (slot k)→Bool)
    (factor : T→I) (X : ∀ t,Set (V (factor t)))
    (B : ∀ t,J t→Finset (L t)) (Q : ∀ t,L t→Set (V (factor t)))
    (b s0 j : ℕ)
    (hF : ∀ i,VertexCritical (F i))
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t))
    (hJ : ∀ t,Fintype.card (J t)≤b) (hsize : ∀ t g,(B t g).card≤s0)
    (hcap : s0*(b+4)≤2^j)
    (hn : 2*(1+b*(6*j+2))≤n)
    (hcount : Fintype.card T<2^(n-2*(1+b*(6*j+2)))) :
    ∃ D : TargetLayout B (targetBits slot factor),
      IsExtension (sigmaJoin F) (D.neighborhood slot factor Q β) ∧
      chi (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β)) =
        (∑ i,chi (F i))+1 ∧
      (∀ t,
        loss (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β))
          (joinVertexSet ((fun x : V (factor t) => (⟨factor t,x⟩ : Σ i,V i)) '' X t) ∅) =
          loss (F (factor t)) (X t)+1) ∧
      ((∀ i (x y : V i),(F i).Adj x y → loss (F i) {x,y}=1 →
        ∃ t,(fun z : V (factor t) => (⟨factor t,z⟩ : Σ k,V k)) '' X t =
          {⟨i,x⟩,⟨i,y⟩}) →
        IsDoubleCritical (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β))) := by
  classical
  obtain ⟨D⟩ := target_layout_exists B (targetBits slot factor) b s0 j
    hJ (fun t => (hReq t).block_nonempty) hsize hcap hn hcount
  have hp : 0<n := by omega
  have hE := D.layout_isExtension slot factor Q F X β hp hF hbit hReq
  refine ⟨D,hE,?_,?_,D.layout_doubleCritical slot factor Q F X β hp hF hbit hReq⟩
  · rw [hE.2.2.2.1,chi_sigmaJoin]
  · intro t
    rw [D.layout_target_loss_gain slot factor Q F X β hbit hReq t,
      sigmaJoin_loss_factorImage]

end DoubleCritical.V2
