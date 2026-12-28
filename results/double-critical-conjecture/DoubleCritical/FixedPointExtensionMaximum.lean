module

public import DoubleCritical.FixedPointCommonBase
public import DoubleCritical.FixedPointUpperBridge
public import DoubleCritical.MarkedOuterLoss
public import DoubleCritical.GraphIsoUniversalityRetention
public import Mathlib.Logic.Equiv.Set

@[expose] public section
namespace DoubleCritical.FixedPointRequests
open ProductIsolation Cube
variable {V W O U A : Type}

def remainderGraph (K : SimpleGraph O) (i : V↪O) :
    SimpleGraph ((Set.range i)ᶜ : Set O) := K.induce (Set.range i)ᶜ

noncomputable def splitOriginalIso (F : SimpleGraph V) (K : SimpleGraph O) (i : V↪O)
    (hAdj : ∀ x y,K.Adj (i x) (i y) ↔ F.Adj x y)
    (hCross : ∀ x : V,∀ y : ((Set.range i)ᶜ : Set O),K.Adj (i x) y.val) :
    join F (remainderGraph K i) ≃g K := by
  classical
  exact {
    toEquiv := (Equiv.sumCongr (Equiv.ofInjective i i.injective)
      (Equiv.refl ((Set.range i)ᶜ : Set O))).trans (Equiv.Set.sumCompl (Set.range i))
    map_rel_iff' := by
      rintro (x|x) (y|y)
      · exact hAdj x y
      · exact iff_true_intro (hCross x y)
      · exact iff_true_intro (K.adj_symm (hCross y x))
      · rfl }

theorem splitOriginalIso_target (F : SimpleGraph V) (K : SimpleGraph O) (i : V↪O)
    (hAdj : ∀ x y,K.Adj (i x) (i y) ↔ F.Adj x y)
    (hCross : ∀ x : V,∀ y : ((Set.range i)ᶜ : Set O),K.Adj (i x) y.val)
    (X : Set V) :
    splitOriginalIso F K i hAdj hCross '' joinVertexSet X ∅ = i '' X := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases y with x|y
    · exact ⟨x,hy,rfl⟩
    · exact False.elim hy
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Sum.inl x,hx,rfl⟩

theorem split_remainder_deletion [Finite V] [Finite O]
    (F : SimpleGraph V) (K : SimpleGraph O) (i : V↪O)
    (hAdj : ∀ x y,K.Adj (i x) (i y) ↔ F.Adj x y)
    (hCross : ∀ x : V,∀ y : ((Set.range i)ᶜ : Set O),K.Adj (i x) y.val)
    (hK : VertexCritical K) :
    ∀ z : ((Set.range i)ᶜ : Set O),
      chi (deleteVertices (remainderGraph K i) {z})+1=chi (remainderGraph K i) := by
  have hJ := vertexCritical_transport (splitOriginalIso F K i hAdj hCross).symm hK
  intro z
  have hz := hJ.2 (Sum.inr z)
  rw [chi_delete_join_singleton_right,chi_join] at hz
  omega

def originalCopyEmbedding {n m : ℕ} (i₀ : Fin n) :
    V ↪ (Fin n × (V⊕(Fin (m+1)×W))) where
  toFun x := (i₀,Sum.inl x)
  inj' := fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)

theorem originalCopy_adj (F : SimpleGraph V) (P : SimpleGraph W) {n m : ℕ}
    (i₀ : Fin n) (x y : V) :
    (copyJoin (I:=Fin n) (join F (copyJoin (I:=Fin (m+1)) P))).Adj
      (originalCopyEmbedding i₀ x) (originalCopyEmbedding i₀ y) ↔ F.Adj x y := by
  change (i₀≠i₀ ∨ F.Adj x y) ↔ F.Adj x y
  simp

theorem originalCopy_cross (F : SimpleGraph V) (P : SimpleGraph W) {n m : ℕ}
    (i₀ : Fin n) (x : V)
    (z : ((Set.range (originalCopyEmbedding (V:=V) (W:=W) (m:=m) i₀))ᶜ :
      Set (Fin n×(V⊕(Fin (m+1)×W))))) :
    (copyJoin (I:=Fin n) (join F (copyJoin (I:=Fin (m+1)) P))).Adj
      (originalCopyEmbedding i₀ x) z.val := by
  rcases z with ⟨⟨j,y|y⟩,hz⟩
  · have hne : i₀≠j := by
      intro h
      subst j
      exact hz ⟨y,rfl⟩
    exact Or.inl hne
  · exact Or.inr True.intro

theorem originalCopy_target {n m : ℕ} (i₀ : Fin n) (X : Set V) :
    copyVertexMark i₀ '' joinVertexSet X (∅ : Set (Fin (m+1)×W)) =
      (originalCopyEmbedding i₀) '' X := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases y with x|y
    · exact ⟨x,hy,rfl⟩
    · exact False.elim hy
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Sum.inl x,hx,rfl⟩

theorem contains_bit_noncomplete {n m : ℕ} (F : SimpleGraph V) (P : SimpleGraph W)
    (i₀ : Fin n) (j₀ : Fin (m+1))
    (N : A→Set (Fin n×(V⊕(Fin (m+1)×W)))) (hP : P≠⊤) :
    extensionGraph (copyJoin (I:=Fin n) (join F (copyJoin (I:=Fin (m+1)) P))) N ≠ ⊤ := by
  intro htop
  apply hP
  ext x y
  constructor
  · exact fun ha => P.ne_of_adj ha
  · intro hxy
    have ha : (extensionGraph (copyJoin (I:=Fin n) (join F (copyJoin (I:=Fin (m+1)) P))) N).Adj
        (Sum.inl (i₀,Sum.inr (j₀,x))) (Sum.inl (i₀,Sum.inr (j₀,y))) := by
      rw [htop]
      intro he
      exact hxy (congrArg Prod.snd (Sum.inr.inj (congrArg Prod.snd (Sum.inl.inj he))))
    change i₀≠i₀ ∨ j₀≠j₀ ∨ P.Adj x y at ha
    simpa using ha

/-- The original condition is exactly every edge of loss one qualifies. -/
def EdgesQualify (F : SimpleGraph V) : Prop :=
  ∀ x y : V,F.Adj x y → loss F {x,y}=1 → Qualifies F {x,y}

noncomputable def OriginalLoss (F : SimpleGraph V) (H : SimpleGraph U)
    (N : A→Set (V⊕U)) (X : Set V) : ℕ :=
  loss (extensionGraph (join F H) N)
    (joinVertexSet (joinVertexSet X ∅) ∅)

theorem fixed_point_simultaneous_maxima [Fintype V] (F : SimpleGraph V)
    (hF : VertexCritical F) (_ht : 2≤chi F) :
    ∃ (U A : Type) (_ : Fintype U) (_ : Fintype A)
      (H : SimpleGraph U) (N : A→Set (V⊕U)),
      (∀ u : U,chi (deleteVertices H {u})+1=chi H) ∧
      IsExtension (join F H) N ∧
      (∀ X : Set V, OriginalLoss F H N X=loss F X+epsilon F X) ∧
      (EdgesQualify F → IsDoubleCritical (extensionGraph (join F H) N) ∧
        extensionGraph (join F H) N≠⊤) := by
  classical
  obtain ⟨W,enumW,P,β,hbit,hSupply⟩ := fixed96_bit_request_supply
  let _ : Fintype W := enumW
  obtain ⟨m,hm,hLoc⟩ := all_common_target_locals F P β hF hbit hSupply
  let J := join F (copyJoin (I:=Fin (m+1)) P)
  let Q := CommonTargets F P m
  let enumQ := Fintype.ofFinite Q
  let _ : Fintype Q := enumQ
  let Xq := commonTarget F P m
  obtain ⟨Nbit,hNbit⟩ := common_bit_extension F P β hF hbit m hm
  have each (t : Q) : LocalCost J (Xq t) := hLoc t
  choose Aline enumLine NX hNX hcost using each
  let _ : ∀ t, Fintype (Aline t) := enumLine
  obtain ⟨n,hn,hbound,_⟩ := exists_consecutive_cube_dimensions_for_targets (Fintype.card Q)
  obtain ⟨S,hExt,_,htarget,hDC⟩ := simultaneous_extension_theorem
    J Xq Nbit NX n hNbit hNX hcost (by omega) hbound
  let D := S.builtData J Nbit NX hNX
  let K := copyJoin (I:=Fin n) J
  let i₀ : Fin n := ⟨0,by omega⟩
  let j₀ : Fin (m+1) := ⟨0,by omega⟩
  let i : V↪(Fin n×(V⊕(Fin (m+1)×W))) := originalCopyEmbedding i₀
  let U := ((Set.range i)ᶜ : Set (Fin n×(V⊕(Fin (m+1)×W))))
  let enumU := Fintype.ofFinite U
  let _ : Fintype U := enumU
  let H := remainderGraph K i
  let es := splitOriginalIso F K i (originalCopy_adj F P i₀) (originalCopy_cross F P i₀)
  let N := transportNeighborhood es.symm D.simultaneousNeighborhood
  let E := extensionTransportIso es.symm D.simultaneousNeighborhood
  have hW := isExtension_transport es.symm D.simultaneousNeighborhood hExt
  refine ⟨U,Σ c,S.scheduledAdded Aline c,enumU,inferInstance,H,N,
    split_remainder_deletion F K i (originalCopy_adj F P i₀)
      (originalCopy_cross F P i₀) hExt.2.2.1,hW,?_,?_⟩
  · intro X
    by_cases hX : Qualifies F X
    · obtain ⟨q,hq⟩ := common_targets_cover_F F P m X hX
      change Xq q = joinVertexSet X ∅ at hq
      have hT := htarget i₀ q
      rw [simultaneous_removed_target_image,hq,originalCopy_target i₀ X] at hT
      have hL : loss J (joinVertexSet X ∅) = loss F X := by
        rw [loss_join]
        simp [loss,chi_delete_empty]
      rw [hL] at hT
      have hI := splitOriginalIso_target F K i (originalCopy_adj F P i₀)
        (originalCopy_cross F P i₀) X
      change es '' joinVertexSet X (∅ : Set U) = i '' X at hI
      have hI' : es.symm '' (i '' X) = joinVertexSet X (∅ : Set U) := by
        rw [←hI]
        exact Equiv.symm_image_image es.toEquiv (joinVertexSet X (∅ : Set U))
      change loss (extensionGraph K D.simultaneousNeighborhood) (joinVertexSet (i '' X) ∅) = loss F X+1 at hT
      have htrans := loss_iso_image E (joinVertexSet (i '' X) ∅)
      rw [extensionTransport_image_target,hI',hT] at htrans
      change OriginalLoss F H N X = loss F X+1 at htrans
      change OriginalLoss F H N X=loss F X+epsilon F X
      simpa [epsilon,hX] using htrans
    · have hu := extension_loss_upper F H N X hF hW
      have hl := (extension_loss_sandwich F H N X hW).1
      change OriginalLoss F H N X ≤ loss F X+epsilon F X at hu
      change loss F X ≤ OriginalLoss F H N X at hl
      have hzero : epsilon F X=0 := by simp [epsilon,hX]
      omega
  · intro hqual
    have hcover := common_targets_cover_loss_one F P hF hbit.1 m hqual
    have hD := hDC hcover
    have hnc := contains_bit_noncomplete F P i₀ j₀ D.simultaneousNeighborhood
      (bit_graph_noncomplete P β hbit)
    exact ⟨doubleCritical_of_iso E hD,noncomplete_of_iso E hnc⟩

theorem double_critical_requires_qualifying_edges [Finite V] [Finite U] [Finite A]
    (F : SimpleGraph V) (H : SimpleGraph U) (N : A→Set (V⊕U))
    (hF : VertexCritical F) (hW : IsExtension (join F H) N)
    (hDC : IsDoubleCritical (extensionGraph (join F H) N)) : EdgesQualify F := by
  intro x y ha hl
  have ha' : (extensionGraph (join F H) N).Adj
      (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) := ha
  have hdel := hDC.2 _ _ ha'
  have he : ({Sum.inl (Sum.inl x),Sum.inl (Sum.inl y)} : Set ((V⊕U)⊕A)) =
        joinVertexSet (joinVertexSet {x,y} ∅) ∅ := by
    ext z
    rcases z with (z|z)|z <;> simp [joinVertexSet]
  rw [he] at hdel
  have hg : OriginalLoss F H N {x,y}=2 := by
    unfold OriginalLoss loss
    omega
  have hu := extension_loss_upper F H N {x,y} hF hW
  change OriginalLoss F H N {x,y}≤loss F {x,y}+epsilon F {x,y} at hu
  by_contra hnot
  have heps : epsilon F {x,y}=0 := by simp [epsilon,hnot]
  omega

/-- Manuscript Theorem 9.1: a universal upper bound and one simultaneous
attainer, with exactly the stated necessary and sufficient DC condition.
The residual old factor may be empty; its deletion equality is exactly
vertex-criticality when nonempty. -/
theorem theorem91_fixedpoint_extension_maxima [Fintype V] (F : SimpleGraph V)
    (hF : VertexCritical F) (ht : 2≤chi F) :
    (∀ (U A : Type) [Fintype U] [Fintype A] (H : SimpleGraph U)
      (N : A→Set (V⊕U)), (∀ u : U,chi (deleteVertices H {u})+1=chi H) →
      IsExtension (join F H) N →
      ∀ X : Set V, OriginalLoss F H N X≤loss F X+epsilon F X) ∧
    (∃ (U A : Type) (_ : Fintype U) (_ : Fintype A)
      (H : SimpleGraph U) (N : A→Set (V⊕U)),
      (∀ u : U,chi (deleteVertices H {u})+1=chi H) ∧
      IsExtension (join F H) N ∧
      (∀ X : Set V,OriginalLoss F H N X=loss F X+epsilon F X) ∧
      (EdgesQualify F → IsDoubleCritical (extensionGraph (join F H) N) ∧
        extensionGraph (join F H) N≠⊤)) ∧
    ((∃ (U A : Type) (_ : Fintype U) (_ : Fintype A)
      (H : SimpleGraph U) (N : A→Set (V⊕U)),
      (∀ u : U,chi (deleteVertices H {u})+1=chi H) ∧
      IsExtension (join F H) N ∧ IsDoubleCritical (extensionGraph (join F H) N) ∧
      extensionGraph (join F H) N≠⊤) ↔ EdgesQualify F) := by
  classical
  refine ⟨?_,fixed_point_simultaneous_maxima F hF ht,?_⟩
  · intro U A enumU enumA H N hH hW X
    let _ : Fintype U := enumU
    let _ : Fintype A := enumA
    exact extension_loss_upper F H N X hF hW
  · constructor
    · rintro ⟨U,A,enumU,enumA,H,N,_,hW,hDC,_⟩
      let _ : Fintype U := enumU
      let _ : Fintype A := enumA
      exact double_critical_requires_qualifying_edges F H N hF hW hDC
    · intro h
      obtain ⟨U,A,enumU,enumA,H,N,hH,hW,_,hDC⟩ :=
        fixed_point_simultaneous_maxima F hF ht
      exact ⟨U,A,enumU,enumA,H,N,hH,hW,(hDC h).1,(hDC h).2⟩

theorem edges_qualify_iff_epsilon (F : SimpleGraph V) :
    EdgesQualify F ↔ ∀ x y : V,F.Adj x y → loss F {x,y}=1 → epsilon F {x,y}=1 := by
  classical
  constructor
  · intro h x y ha hl
    simp [epsilon,h x y ha hl]
  · intro h x y ha hl
    have he := h x y ha hl
    by_contra hn
    simp [epsilon,hn] at he

end DoubleCritical.FixedPointRequests
