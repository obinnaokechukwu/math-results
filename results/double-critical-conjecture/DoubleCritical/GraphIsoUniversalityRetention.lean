module

public import DoubleCritical.MarkedJoinPreservation
public import DoubleCritical.Relabel
public import DoubleCritical.JoinMinorAndDegree

/-! All marked universality invariants survive a graph isomorphism.
In particular the final finite relabeling retains the actual minor
branch sets, the exact degree margin, and every marked deletion loss. -/

@[expose] public section
namespace DoubleCritical

universe u v w
variable {L : Type u} {V : Type v} {W : Type w}
variable {G : SimpleGraph V} {H : SimpleGraph W}

theorem loss_iso_image [Finite V] [Finite W] (e : G ≃g H) (X : Set V) :
    loss H (e '' X)=loss G X := by
  unfold loss
  rw [←chi_congr e,←chi_congr (deleteIso e X)]

theorem marked_profile_iso [Finite V] [Finite W]
    (K : SimpleGraph L) (e : G ≃g H) (m : L↪V) (r : Set L→ℕ)
    (hp : MarkedProfile K G m r) :
    MarkedProfile K H (m.trans (⟨e,e.toEquiv.injective⟩ : V↪W)) r := by
  refine ⟨fun x y => (hp.1 x y).trans e.map_adj_iff.symm,?_⟩
  intro X
  calc
    loss H ((m.trans (⟨e,e.toEquiv.injective⟩ : V↪W)) '' X) =
      loss H (e '' (m '' X)) :=
        congrArg (loss H) (Set.image_image e m X).symm
    _ = loss G (m '' X) := loss_iso_image e _
    _ = r X := hp.2 X

theorem neighbor_ncard_iso (e : G ≃g H) (x : V) :
    (G.neighborSet x).ncard=(H.neighborSet (e x)).ncard := by
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr (e.mapNeighborSet x)

theorem degree_margin_iso [Finite V] [Finite W] (e : G ≃g H)
    (h : ∀ x : V,chi G+1≤(G.neighborSet x).ncard) :
    ∀ y : W,chi H+1≤(H.neighborSet y).ncard := by
  intro y
  obtain ⟨x,rfl⟩ := e.toEquiv.surjective y
  calc
    chi H+1 = chi G+1 := congrArg (fun n : ℕ => n+1) (chi_congr e).symm
    _ ≤ (G.neighborSet x).ncard := h x
    _ = (H.neighborSet (e x)).ncard := neighbor_ncard_iso e x

theorem hasCliqueMinor_iso (e : G ≃g H) {k : ℕ} (h : HasCliqueMinor G k) :
    HasCliqueMinor H k := by
  obtain ⟨B⟩ := h
  let f : V↪W := ⟨e,e.toEquiv.injective⟩
  refine ⟨⟨fun i => (B.branch i).map f,?_,?_,?_⟩⟩
  · intro i
    let g : G.induce (B.branch i:Set V) →g H.induce ((B.branch i).map f:Set W) :=
      ⟨fun x => ⟨f x.val,Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩,
        fun hx => e.map_adj_iff.mpr hx⟩
    apply (B.connected i).map g
    intro y
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  · intro i j hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hz
    obtain ⟨y,hy,he'⟩ := Finset.mem_map.mp hz'
    have hxy : x=y := f.injective (he.trans he'.symm)
    exact Finset.disjoint_left.mp (B.disjoint i j hne) hx (hxy.symm ▸ hy)
  · intro i j hne
    obtain ⟨x,hx,y,hy,he⟩ := B.between i j hne
    exact ⟨f x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,
      f y,Finset.mem_map.mpr ⟨y,hy,rfl⟩,e.map_adj_iff.mpr he⟩

theorem marked_counterexample_relabel_fin [Fintype V]
    (K : SimpleGraph L) (G : SimpleGraph V) (m : L↪V) (r : Set L→ℕ)
    (hDC : IsDoubleCritical G) (hn : G≠⊤)
    (hno : ∀ x : V,¬G.IsUniversal x)
    (hd : ∀ x : V,chi G+1≤(G.neighborSet x).ncard)
    (hminor : HasCliqueMinor G (chi G)) (hp : MarkedProfile K G m r) :
    ∃ n : ℕ,∃ G' : SimpleGraph (Fin n),∃ m' : L↪Fin n,
      IsDoubleCritical G' ∧ G'≠⊤ ∧ chi G'=chi G ∧
      (∀ x : Fin n,¬G'.IsUniversal x) ∧
      (∀ x : Fin n,chi G'+1≤(G'.neighborSet x).ncard) ∧
      HasCliqueMinor G' (chi G') ∧ MarkedProfile K G' m' r := by
  let n := Fintype.card V
  let G' := G.overFin (n:=n) rfl
  let e : G ≃g G' := G.overFinIso (n:=n) rfl
  let m' : L↪Fin n := m.trans ⟨e,e.toEquiv.injective⟩
  have he : chi G'=chi G := (chi_congr e).symm
  refine ⟨n,G',m',doubleCritical_of_iso e hDC,noncomplete_of_iso e hn,he,
    ?_,degree_margin_iso e hd,?_,marked_profile_iso K e m r hp⟩
  · intro y hu
    obtain ⟨x,rfl⟩ := e.toEquiv.surjective y
    exact hno x ((universal_congr e x).mpr hu)
  · rw [he]
    exact hasCliqueMinor_iso e hminor

end DoubleCritical
