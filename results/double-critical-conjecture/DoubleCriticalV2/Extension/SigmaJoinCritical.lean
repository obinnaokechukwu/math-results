module

public import DoubleCriticalV2.Extension.SigmaJoinDeletion
import Lean.Elab.Tactic.Omega

/-! Exact finite heterogeneous old-join losses. A loss-one old edge
lies in one factor, not across two critical factors. The endpoint
lemma consumes literal local palette witnesses, not a pre-assumed
criticality statement for the direct stable extension. -/
@[expose] public section
namespace DoubleCritical.V2

open scoped BigOperators

theorem sigmaFibre_singleton_same {I : Type*} {V : I→Type*}
    (i : I) (x : V i) :
    sigmaFibre ({⟨i,x⟩} : Set (Σ j,V j)) i = {x} := by
  ext y
  change (Sigma.mk i y : Σ j,V j) = ⟨i,x⟩ ↔ y=x
  constructor
  · intro h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  · rintro rfl
    rfl

theorem sigmaFibre_singleton_other {I : Type*} {V : I→Type*}
    (i j : I) (x : V i) (hne : j≠i) :
    sigmaFibre ({⟨i,x⟩} : Set (Σ k,V k)) j = ∅ := by
  ext y
  change (Sigma.mk j y : Σ k,V k) = ⟨i,x⟩ ↔ False
  constructor
  · intro h
    exact hne (congrArg Sigma.fst h)
  · exact False.elim

theorem sigmaFibre_union {I : Type*} {V : I→Type*}
    (X Y : Set (Σ i,V i)) (i : I) :
    sigmaFibre (X∪Y) i = sigmaFibre X i ∪ sigmaFibre Y i := by
  ext x
  rfl

theorem sigmaFibre_pair_same {I : Type*} {V : I→Type*}
    (i : I) (x y : V i) :
    sigmaFibre ({⟨i,x⟩,⟨i,y⟩} : Set (Σ k,V k)) i = {x,y} := by
  have he : ({⟨i,x⟩,⟨i,y⟩} : Set (Σ k,V k)) = {⟨i,x⟩} ∪ {⟨i,y⟩} := by
    ext z
    simp [or_comm]
  rw [he,sigmaFibre_union,sigmaFibre_singleton_same,sigmaFibre_singleton_same]
  ext z
  simp [or_comm]

theorem sigmaFibre_pair_other {I : Type*} {V : I→Type*}
    (i j k : I) (x : V i) (y : V j) (hi : k≠i) (hj : k≠j) :
    sigmaFibre ({⟨i,x⟩,⟨j,y⟩} : Set (Σ t,V t)) k = ∅ := by
  have he : ({⟨i,x⟩,⟨j,y⟩} : Set (Σ t,V t)) = {⟨i,x⟩} ∪ {⟨j,y⟩} := by
    ext z
    simp [or_comm]
  rw [he,sigmaFibre_union,sigmaFibre_singleton_other i k x hi,
    sigmaFibre_singleton_other j k y hj]
  exact Set.empty_union _

theorem sigmaFibre_pair_cross_left {I : Type*} {V : I→Type*}
    (i j : I) (x : V i) (y : V j) (hne : i≠j) :
    sigmaFibre ({⟨i,x⟩,⟨j,y⟩} : Set (Σ t,V t)) i = {x} := by
  have he : ({⟨i,x⟩,⟨j,y⟩} : Set (Σ t,V t)) = {⟨i,x⟩} ∪ {⟨j,y⟩} := by
    ext z
    simp [or_comm]
  rw [he,sigmaFibre_union,sigmaFibre_singleton_same,
    sigmaFibre_singleton_other j i y hne,Set.union_empty]

theorem sigmaFibre_pair_cross_right {I : Type*} {V : I→Type*}
    (i j : I) (x : V i) (y : V j) (hne : i≠j) :
    sigmaFibre ({⟨i,x⟩,⟨j,y⟩} : Set (Σ t,V t)) j = {y} := by
  have he : ({⟨i,x⟩,⟨j,y⟩} : Set (Σ t,V t)) = {⟨i,x⟩} ∪ {⟨j,y⟩} := by
    ext z
    simp [or_comm]
  rw [he,sigmaFibre_union,sigmaFibre_singleton_other i j x hne.symm,
    sigmaFibre_singleton_same,Set.empty_union]

theorem sigmaJoin_loss_singleton {I : Type*} {V : I→Type*}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i,SimpleGraph (V i))
    (i : I) (x : V i) :
    loss (sigmaJoin F) {⟨i,x⟩}=loss (F i) {x} := by
  classical
  let L := fun j => loss (F j) (sigmaFibre ({⟨i,x⟩} : Set (Σ k,V k)) j)
  have hz : (∑ j ∈ (Finset.univ : Finset I).erase i,L j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    dsimp [L]
    rw [sigmaFibre_singleton_other i j x (Finset.mem_erase.mp hj).1]
    simp [loss,chi_delete_empty]
  have he := Finset.sum_erase_add (Finset.univ : Finset I) L (Finset.mem_univ i)
  rw [hz,zero_add] at he
  rw [loss_sigmaJoin_fibres]
  change (∑ j,L j)=loss (F i) {x}
  rw [←he]
  exact congrArg (loss (F i)) (sigmaFibre_singleton_same i x)

theorem sigmaJoin_vertexCritical {I : Type*} {V : I→Type*}
    [Fintype I] [∀ i,Fintype (V i)] [Nonempty I]
    (F : ∀ i,SimpleGraph (V i)) (hF : ∀ i,VertexCritical (F i)) :
    VertexCritical (sigmaJoin F) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨x⟩ := (hF i).1
  refine ⟨⟨⟨i,x⟩⟩,?_⟩
  rintro ⟨j,y⟩
  have hj := (hF j).2 y
  have hl := loss_add_deleted_chi (F j) {y}
  have h := loss_add_deleted_chi (sigmaJoin F) {⟨j,y⟩}
  rw [sigmaJoin_loss_singleton F j y] at h
  omega

theorem sigmaJoin_loss_pair_same {I : Type*} {V : I→Type*}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i,SimpleGraph (V i))
    (i : I) (x y : V i) :
    loss (sigmaJoin F) {⟨i,x⟩,⟨i,y⟩}=loss (F i) {x,y} := by
  classical
  let L := fun j => loss (F j) (sigmaFibre ({⟨i,x⟩,⟨i,y⟩} : Set (Σ k,V k)) j)
  have hz : (∑ j ∈ (Finset.univ : Finset I).erase i,L j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    dsimp [L]
    rw [sigmaFibre_pair_other i i j x y hn hn]
    simp [loss,chi_delete_empty]
  have he := Finset.sum_erase_add (Finset.univ : Finset I) L (Finset.mem_univ i)
  rw [hz,zero_add] at he
  rw [loss_sigmaJoin_fibres]
  change (∑ j,L j)=loss (F i) {x,y}
  rw [←he]
  exact congrArg (loss (F i)) (sigmaFibre_pair_same i x y)

theorem sigmaJoin_loss_pair_cross {I : Type*} {V : I→Type*}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i,SimpleGraph (V i))
    (i j : I) (x : V i) (y : V j) (hne : i≠j) :
    loss (sigmaJoin F) {⟨i,x⟩,⟨j,y⟩}=loss (F i) {x}+loss (F j) {y} := by
  classical
  let L := fun k => loss (F k) (sigmaFibre ({⟨i,x⟩,⟨j,y⟩} : Set (Σ t,V t)) k)
  let S := (Finset.univ : Finset I).erase i
  have hj : j∈S := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩
  have hz : (∑ k ∈ S.erase j,L k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hj' := (Finset.mem_erase.mp hk).1
    have hi' := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    dsimp [L]
    rw [sigmaFibre_pair_other i j k x y hi' hj']
    simp [loss,chi_delete_empty]
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset I) L (Finset.mem_univ i)
  change (∑ k∈S,L k)+L i=(∑ k,L k) at h₁
  have h₂ := Finset.sum_erase_add S L hj
  rw [hz,zero_add] at h₂
  have hiL : L i=loss (F i) {x} :=
    congrArg (loss (F i)) (sigmaFibre_pair_cross_left i j x y hne)
  have hjL : L j=loss (F j) {y} :=
    congrArg (loss (F j)) (sigmaFibre_pair_cross_right i j x y hne)
  rw [loss_sigmaJoin_fibres]
  change (∑ k,L k)=loss (F i) {x}+loss (F j) {y}
  omega

theorem sigmaJoin_cross_critical_loss {I : Type*} {V : I→Type*}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i,SimpleGraph (V i))
    (hF : ∀ i,VertexCritical (F i)) (i j : I) (x : V i) (y : V j)
    (hne : i≠j) : loss (sigmaJoin F) {⟨i,x⟩,⟨j,y⟩}=2 := by
  rw [sigmaJoin_loss_pair_cross F i j x y hne]
  have hi := (hF i).2 x
  have hj := (hF j).2 y
  have hix := loss_add_deleted_chi (F i) {x}
  have hjy := loss_add_deleted_chi (F j) {y}
  omega

theorem sigmaJoin_loss_one_targets {I : Type*} {V : I→Type*}
    [Fintype I] [∀ i,Fintype (V i)] (F : ∀ i,SimpleGraph (V i))
    (hF : ∀ i,VertexCritical (F i)) (u v : Σ i,V i)
    (ha : (sigmaJoin F).Adj u v) (hl : loss (sigmaJoin F) {u,v}=1) :
    ∃ i : I, ∃ x y : V i,u=⟨i,x⟩ ∧ v=⟨i,y⟩ ∧ (F i).Adj x y ∧
      loss (F i) {x,y}=1 := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  by_cases h : i=j
  · subst j
    refine ⟨i,x,y,rfl,rfl,(sigmaJoin_adj_same F i x y).mp ha,?_⟩
    rwa [←sigmaJoin_loss_pair_same F i x y]
  · have he := sigmaJoin_cross_critical_loss F hF i j x y h
    omega

/-- Actual incidence deletion, given the chosen local palettes. The
retained old join is critical, so its exact palette after deleting z
has one less color. The stable extension's extra color makes the
endpoint loss two by the general finite deletion bound. -/
theorem sigma_extension_endpoint_from_palette {I : Type*} {V : I→Type*} {A : Type*}
    [Fintype I] [∀ i,Fintype (V i)] [Finite A] (F : ∀ i,SimpleGraph (V i))
    (N : A→Set (Σ i,V i)) (a : A) (z : Σ i,V i)
    (hJ : VertexCritical (sigmaJoin F))
    (hextra : chi (extensionGraph (sigmaJoin F) N)=chi (sigmaJoin F)+1)
    (C : ∀ i,
      (deleteVertices (F i) (sigmaFibre ({z} : Set (Σ j,V j)) i)).Coloring
        (Fin (chi (deleteVertices (F i) (sigmaFibre ({z} : Set (Σ j,V j)) i)))))
    (h : ∀ b : ({a}ᶜ : Set A), ∃ i,
      ∃ v : ((sigmaFibre ({z} : Set (Σ j,V j)) i)ᶜ : Set (V i)),
      ∀ x : ((sigmaFibre ({z} : Set (Σ j,V j)) i)ᶜ : Set (V i)),
        C i x=C i v → (⟨i,x.val⟩ : Σ j,V j) ∉ N b.val) :
    chi (deleteVertices (extensionGraph (sigmaJoin F) N) {Sum.inr a,Sum.inl z})+2 =
      chi (extensionGraph (sigmaJoin F) N) := by
  let X := sigmaFibre ({z} : Set (Σ j,V j))
  have hc := sigma_extension_palette F N X {a} C h
  rw [←chi_sigmaJoin_delete F X,sigmaDeleted_fibre] at hc
  have hs : joinVertexSet ({z} : Set (Σ j,V j)) ({a} : Set A) =
      {Sum.inr a,Sum.inl z} := by
    ext x
    cases x <;> simp [joinVertexSet]
  rw [hs] at hc
  have hcrit := hJ.2 z
  have hk : chi (extensionGraph (sigmaJoin F) N) =
      chi (deleteVertices (sigmaJoin F) {z})+2 := by omega
  exact endpoint_critical_of_colorable (extensionGraph (sigmaJoin F) N) hk hc

end DoubleCritical.V2
