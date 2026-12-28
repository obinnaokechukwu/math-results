module

public import DoubleCritical.FixedPointRequests

@[expose] public section
namespace DoubleCritical.FixedPointRequests
open ProductIsolation
variable {V U A : Type*}

theorem optimal_extension_pieces [Finite V] [Finite U]
    (F : SimpleGraph V) (G : SimpleGraph U) (N : A → Set (V ⊕ U))
    (X : Set V) (Y : Set A)
    (C : (deleteVertices (extensionGraph (join F G) N)
      (joinVertexSet (joinVertexSet X ∅) Y)).Coloring
        (Fin (chi (deleteVertices F X) + chi G))) :
    ∃ CF : (deleteVertices F X).Coloring (Fin (chi (deleteVertices F X))),
    ∃ CU : G.Coloring (Fin (chi G)),
      ∀ a : A, a ∉ Y → ¬ Served CU (requestU N a) →
        ServedAfterDeletion CF (requestF N a) := by
  classical
  let K := Fin (chi (deleteVertices F X) + chi G)
  let R := joinVertexSet (joinVertexSet X (∅ : Set U)) Y
  let _ := Fintype.ofFinite ↥(Xᶜ : Set V)
  let _ := Fintype.ofFinite U
  let keepF : (Xᶜ : Set V) → (Rᶜ : Set ((V ⊕ U) ⊕ A)) :=
    fun x => ⟨Sum.inl (Sum.inl x.val),x.property⟩
  let keepU : U → (Rᶜ : Set ((V ⊕ U) ⊕ A)) :=
    fun y => ⟨Sum.inl (Sum.inr y), by simp [R,joinVertexSet]⟩
  let keepA : (Yᶜ : Set A) → (Rᶜ : Set ((V ⊕ U) ⊕ A)) :=
    fun a => ⟨Sum.inr a.val,a.property⟩
  let DF : (deleteVertices F X).Coloring K :=
    SimpleGraph.Coloring.mk (fun x => C (keepF x)) (fun h => C.valid h)
  let DU : G.Coloring K :=
    SimpleGraph.Coloring.mk (fun y => C (keepU y)) (fun h => C.valid h)
  let PF := Finset.univ.image DF
  let PU := Finset.univ.image DU
  have disj : Disjoint PF PU := by
    apply Finset.disjoint_left.mpr
    intro c hF hU
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hF
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hU
    exact C.valid (show (deleteVertices (extensionGraph (join F G) N) R).Adj
      (keepF x) (keepU y) from True.intro) (hx.trans hy.symm)
  have hlF : chi (deleteVertices F X) ≤ PF.card := chi_le_used_palette _ DF
  have hlU : chi G ≤ PU.card := chi_le_used_palette _ DU
  have hu := Finset.card_le_univ (PF ∪ PU)
  rw [Finset.card_union_of_disjoint disj,Fintype.card_fin] at hu
  have hF : PF.card = chi (deleteVertices F X) := by dsimp [K] at hu; omega
  have hU : PU.card = chi G := by dsimp [K] at hu; omega
  have hUnion : PF ∪ PU = (Finset.univ : Finset K) := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,Finset.card_union_of_disjoint disj,Fintype.card_fin,hF,hU]
  obtain ⟨CF,hCF⟩ := optimal_from_used_palette _ DF hF
  obtain ⟨CU,hCU⟩ := optimal_from_used_palette _ DU hU
  refine ⟨CF,CU,?_⟩
  intro a ha hb
  let c := C (keepA ⟨a,ha⟩)
  have hc : c ∈ PF ∪ PU := by rw [hUnion];exact Finset.mem_univ _
  rcases Finset.mem_union.mp hc with hf|hu
  · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hf
    refine ⟨x,?_⟩
    intro y hy hN
    have hcol := (hCF y x).mp hy
    exact C.valid (show (deleteVertices (extensionGraph (join F G) N) R).Adj
      (keepF y) (keepA ⟨a,ha⟩) from hN) (hcol.trans hx)
  · obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hu
    exfalso
    apply hb
    refine ⟨y,?_⟩
    intro x hx hN
    have hcol := (hCU x y).mp hx
    exact C.valid (show (deleteVertices (extensionGraph (join F G) N) R).Adj
      (keepU x) (keepA ⟨a,ha⟩) from hN) (hcol.trans hy)

theorem extension_requests_passing [Finite V] [Finite U] [Finite A]
    (F : SimpleGraph V) (G : SimpleGraph U) (N : A→Set (V⊕U))
    (hF : VertexCritical F) (hW : IsExtension (join F G) N) :
    Passing F (properRequests N) := by
  classical
  have : Finite ((V ⊕ U) ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite U
    have := Fintype.ofFinite A
    infer_instance
  refine ⟨fun Q hQ => hQ.1,?_⟩
  intro Q hQ z hz
  obtain ⟨_,a,hQa⟩ := hQ
  have hN : Sum.inl z ∈ N a := by
    by_contra hn
    rw [hQa] at hz
    exact hz hn
  have hdel := hW.2.2.2.2 a (Sum.inl z) hN
  have hextra := hW.2.2.2.1
  have heq : ({(Sum.inr a : (V⊕U)⊕A),Sum.inl (Sum.inl z)} : Set ((V⊕U)⊕A)) =
      joinVertexSet (joinVertexSet {z} (∅ : Set U)) ({a} : Set A) := by
    ext x
    rcases x with (x|x)|x <;> simp [joinVertexSet,eq_comm]
  rw [heq,hextra,chi_join] at hdel
  have hcost : chi (deleteVertices (extensionGraph (join F G) N)
        (joinVertexSet (joinVertexSet {z} (∅ : Set U)) ({a} : Set A))) =
      chi (deleteVertices F {z})+chi G := by
    have hcrit := hF.2 z
    omega
  have hc : (deleteVertices (extensionGraph (join F G) N)
        (joinVertexSet (joinVertexSet {z} (∅ : Set U)) ({a} : Set A))).Colorable
      (chi (deleteVertices F {z})+chi G) := by rw [←hcost];exact colorable_chi _
  obtain ⟨C⟩ := hc
  obtain ⟨CF,CU,hpieces⟩ := optimal_extension_pieces F G N {z} {a} C
  let D := blockedUFamily G N CU
  have hImpossible : Impossible F D :=
    fixed_U_family_impossible F G N hF.1 hextra CU
  have hs : ∀ R ∈ D, R ≠ Q → ServedAfterDeletion CF R := by
    intro R hR hne
    obtain ⟨_,b,hRb,hb⟩ := hR
    have hba : b ≠ a := by
      intro e
      subst b
      exact hne (hRb.trans hQa.symm)
    rw [hRb]
    exact hpieces b (by simpa using hba) hb
  have hmem : Q ∈ D := by
    by_contra hn
    obtain ⟨E,hE⟩ := restore_served_optimum hF z CF
    obtain ⟨R,hR,hfail⟩ := hImpossible E
    apply hfail
    apply hE
    exact hs R hR (fun he => hn (he ▸ hR))
  exact ⟨D,fixed_U_family_subset G N CU,hmem,hImpossible,CF,hs⟩

theorem extension_loss_sandwich [Finite V] [Finite U] [Finite A]
    (F : SimpleGraph V) (G : SimpleGraph U) (N : A→Set (V⊕U))
    (X : Set V) (hW : IsExtension (join F G) N) :
    loss F X ≤ loss (extensionGraph (join F G) N)
        (joinVertexSet (joinVertexSet X (∅ : Set U)) (∅ : Set A)) ∧
    loss (extensionGraph (join F G) N)
        (joinVertexSet (joinVertexSet X (∅ : Set U)) (∅ : Set A)) ≤ loss F X+1 := by
  have : Finite (V ⊕ U) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite U
    infer_instance
  have : Finite ((V ⊕ U) ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite U
    have := Fintype.ofFinite A
    infer_instance
  let J := join F G
  let R := joinVertexSet X (∅ : Set U)
  let T := joinVertexSet R (∅ : Set A)
  have hlow : chi (deleteVertices J R) ≤ chi (deleteVertices (extensionGraph J N) T) := by
    let i : (deleteVertices J R) →g (deleteVertices (extensionGraph J N) T) :=
      ⟨fun x => ⟨Sum.inl x.val,x.property⟩,fun h => h⟩
    exact chi_le_of_hom i
  have hu := stable_extension_delete_upper J N R
  have he : chi (deleteVertices J R) = chi (deleteVertices F X)+chi G := by
    exact (chi_delete_join F G X ∅).trans (by rw [chi_delete_empty])
  have hχ : chi (extensionGraph J N) = chi F+chi G+1 :=
    hW.2.2.2.1.trans (by rw [chi_join])
  have hFχ := loss_add_deleted_chi F X
  have hWχ := loss_add_deleted_chi (extensionGraph J N) T
  change chi (deleteVertices (extensionGraph J N) T) ≤ chi (deleteVertices J R)+1 at hu
  rw [he] at hlow hu
  change loss F X ≤ loss (extensionGraph J N) T ∧ loss (extensionGraph J N) T ≤ loss F X+1
  omega

theorem extension_loss_upper [Finite V] [Finite U] [Finite A]
    (F : SimpleGraph V) (G : SimpleGraph U) (N : A→Set (V⊕U))
    (X : Set V) (hF : VertexCritical F) (hW : IsExtension (join F G) N) :
    loss (extensionGraph (join F G) N)
        (joinVertexSet (joinVertexSet X (∅ : Set U)) (∅ : Set A)) ≤ loss F X + epsilon F X := by
  classical
  have : Finite ((V ⊕ U) ⊕ A) := by
    have := Fintype.ofFinite V
    have := Fintype.ofFinite U
    have := Fintype.ofFinite A
    infer_instance
  let J := join F G
  let T := joinVertexSet (joinVertexSet X (∅ : Set U)) (∅ : Set A)
  have hs := extension_loss_sandwich F G N X hW
  by_cases h : Qualifies F X
  · simpa [epsilon,h] using hs.2
  · have he : epsilon F X = 0 := by simp [epsilon,h]
    rw [he,Nat.add_zero]
    by_contra hn
    have hg : loss (extensionGraph J N) T = loss F X+1 := by
      change ¬ loss (extensionGraph J N) T ≤ loss F X at hn
      have hsUpper := hs.2
      change loss (extensionGraph J N) T ≤ loss F X+1 at hsUpper
      omega
    have hχ : chi (extensionGraph J N) = chi F+chi G+1 :=
      hW.2.2.2.1.trans (by rw [chi_join])
    have hFχ := loss_add_deleted_chi F X
    have hWχ := loss_add_deleted_chi (extensionGraph J N) T
    have hcost : chi (deleteVertices (extensionGraph J N) T) = chi (deleteVertices F X)+chi G := by omega
    have hc : (deleteVertices (extensionGraph J N) T).Colorable
        (chi (deleteVertices F X)+chi G) := by rw [←hcost];exact colorable_chi _
    obtain ⟨C⟩ := hc
    obtain ⟨CF,CU,hpieces⟩ := optimal_extension_pieces F G N X ∅ C
    let D := blockedUFamily G N CU
    have hΓ := passing_subset_star F (extension_requests_passing F G N hF hW)
    apply h
    refine ⟨D,fun R hR => hΓ (fixed_U_family_subset G N CU hR),
      fixed_U_family_impossible F G N hF.1 hW.2.2.2.1 CU,CF,?_⟩
    intro R hR
    obtain ⟨_,a,hR',ha⟩ := hR
    rw [hR']
    exact hpieces a (by simp) ha

end DoubleCritical.FixedPointRequests
