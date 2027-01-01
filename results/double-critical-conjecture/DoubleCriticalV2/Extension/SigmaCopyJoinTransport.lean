module

public import DoubleCriticalV2.Extension.SigmaJoinPalette
public import DoubleCritical.ExtensionTransport
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Prod

/-! Relabel the constant-family sigma join to the ordinary copy join.
The transport preserves the same added-vertex type and the exact
deleted target sets; no new extension or target gain is assumed. -/

@[expose] public section
namespace DoubleCritical.V2

open ProductIsolation

/-- The constant-family sigma carrier is the product carrier, with
exactly the same cross-factor and within-factor adjacency. -/
def sigmaCopyJoinIso {I V : Type*} (F : SimpleGraph V) :
    sigmaJoin (fun _ : I => F) ≃g copyJoin (I:=I) F where
  toEquiv := {
    toFun := fun x => (x.1,x.2)
    invFun := fun x => ⟨x.1,x.2⟩
    left_inv := by rintro ⟨i,x⟩; rfl
    right_inv := by rintro ⟨i,x⟩; rfl }
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change (i≠j ∨ F.Adj x y) ↔
      (sigmaJoin (fun _ : I => F)).Adj ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i=j
    · subst j
      rw [sigmaJoin_adj_same]
      simp
    · exact iff_of_true (Or.inl h) (sigmaJoin_adj_cross _ _ _ h)

/-- A tagged target is carried to exactly its corresponding product
copy, without adding or removing vertices. -/
theorem sigmaCopyJoinIso_factor_image {I V : Type*} (F : SimpleGraph V)
    (i : I) (X : Set V) :
    sigmaCopyJoinIso (I:=I) F '' ((fun x : V => (⟨i,x⟩ : Σ _ : I,V)) '' X) =
      (fun x : V => (i,x)) '' X := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨i,x⟩,⟨x,hx,rfl⟩,rfl⟩

/-- Arbitrary old-target losses are preserved by the existing exact
extension transport (the added vertices retain their identities). -/
theorem extension_old_loss_transport {V W A : Type*} [Finite V] [Finite W] [Finite A]
    {J : SimpleGraph V} {K : SimpleGraph W} (e : J ≃g K)
    (N : A→Set V) (X : Set V) :
    loss (extensionGraph K (transportNeighborhood e N))
        (joinVertexSet (e '' X) (∅:Set A)) =
      loss (extensionGraph J N) (joinVertexSet X (∅:Set A)) := by
  have he := chi_congr (deleteIso (extensionTransportIso e N) (joinVertexSet X (∅:Set A)))
  rw [extensionTransport_image_target] at he
  unfold loss
  rw [← chi_congr (extensionTransportIso e N),← he]

/-- Exact graph, double-criticality, and each supplied target gain
transport together to the ordinary copy join. All premises here are
certificates supplied by the actual direct sigma extension. -/
theorem same_copy_extension_certificate {I V A T : Type*}
    [Finite I] [Finite V] [Finite A] (F : SimpleGraph V)
    (N : A→Set (Σ _ : I,V)) (factor : T→I) (X : T→Set V)
    (hE : IsExtension (sigmaJoin (fun _ : I => F)) N)
    (hDC : IsDoubleCritical (extensionGraph (sigmaJoin (fun _ : I => F)) N))
    (hGain : ∀ t,
      loss (extensionGraph (sigmaJoin (fun _ : I => F)) N)
        (joinVertexSet ((fun x : V => (⟨factor t,x⟩ : Σ _ : I,V)) '' X t) (∅:Set A)) =
        loss F (X t)+1) :
    let N' := transportNeighborhood (sigmaCopyJoinIso (I:=I) F) N
    IsExtension (copyJoin (I:=I) F) N' ∧
      IsDoubleCritical (extensionGraph (copyJoin (I:=I) F) N') ∧
      (∀ t,loss (extensionGraph (copyJoin (I:=I) F) N')
        (joinVertexSet ((fun x : V => (factor t,x)) '' X t) (∅:Set A)) =
        loss F (X t)+1) := by
  let e := sigmaCopyJoinIso (I:=I) F
  refine ⟨isExtension_transport e N hE,
    doubleCritical_of_iso (extensionTransportIso e N) hDC,?_⟩
  intro t
  have h := extension_old_loss_transport e N
    ((fun x : V => (⟨factor t,x⟩ : Σ _ : I,V)) '' X t)
  change loss (extensionGraph (copyJoin (I:=I) F) (transportNeighborhood e N))
    (joinVertexSet (e '' ((fun x : V => (⟨factor t,x⟩ : Σ _ : I,V)) '' X t)) (∅:Set A)) =
      loss (extensionGraph (sigmaJoin (fun _ : I => F)) N)
        (joinVertexSet ((fun x : V => (⟨factor t,x⟩ : Σ _ : I,V)) '' X t) (∅:Set A)) at h
  rw [show e '' ((fun x : V => (⟨factor t,x⟩ : Σ _ : I,V)) '' X t) =
    (fun x : V => (factor t,x)) '' X t from sigmaCopyJoinIso_factor_image F (factor t) (X t)] at h
  exact h.trans (hGain t)

end DoubleCritical.V2
