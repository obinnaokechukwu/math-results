module

public import DoubleCriticalV2.FixedPoint.DirectFixedPointAssembly
import Lean.Elab.Tactic.Omega

/-! Revised Theorem 8.1. The attainer uses the direct heterogeneous join
constructed above, and the general upper and converse arguments are the
unchanged verified statements. -/

@[expose] public section
namespace DoubleCritical.FixedPointRequests

open ProductIsolation V2 Cube

variable {V W : Type}

def fixedOriginalEmbedding {n : ℕ} :
    V ↪ (Σ i : Option (Fin n),fixedFactorVertex V W i) where
  toFun x := ⟨none,x⟩
  inj' := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem fixed_original_adj (F : SimpleGraph V) (P : SimpleGraph W) {n : ℕ} (x y : V) :
    (sigmaJoin (fixedFactorGraph F P (N:=n))).Adj
      (fixedOriginalEmbedding x) (fixedOriginalEmbedding y) ↔ F.Adj x y :=
  sigmaJoin_adj_same (fixedFactorGraph F P (N:=n)) none x y

theorem fixed_original_cross (F : SimpleGraph V) (P : SimpleGraph W) {n : ℕ}
    (x : V) (z : ((Set.range (fixedOriginalEmbedding (V:=V) (W:=W) (n:=n)))ᶜ : Set _)) :
    (sigmaJoin (fixedFactorGraph F P (N:=n))).Adj (fixedOriginalEmbedding x) z.val := by
  rcases z with ⟨⟨i,y⟩,hz⟩
  cases i with
  | none => exact (hz ⟨y,rfl⟩).elim
  | some i => exact sigmaJoin_adj_cross (i:=none) (j:=some i) (fixedFactorGraph F P (N:=n)) x y (by simp)

theorem fixed_contains_bit_noncomplete (F : SimpleGraph V) (P : SimpleGraph W) {n : ℕ}
    (i : Fin n) {A : Type} (N : A→Set (Σ k : Option (Fin n),fixedFactorVertex V W k))
    (hP : P≠⊤) :
    extensionGraph (sigmaJoin (fixedFactorGraph F P)) N≠⊤ := by
  intro htop
  apply hP
  ext x y
  constructor
  · exact fun ha => P.ne_of_adj ha
  · intro hxy
    have ha : (extensionGraph (sigmaJoin (fixedFactorGraph F P)) N).Adj
        (Sum.inl ⟨some i,x⟩) (Sum.inl ⟨some i,y⟩) := by
      rw [htop]
      intro he
      exact hxy (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj he)).2)
    exact (sigmaJoin_adj_same (fixedFactorGraph F P) (some i) x y).mp ha

theorem direct_fixed_point_simultaneous_maxima [Fintype V] (F : SimpleGraph V)
    (hF : VertexCritical F) (_ht : 2≤chi F) :
    ∃ (U A : Type) (_ : Fintype U) (_ : Fintype A)
      (H : SimpleGraph U) (N : A→Set (V⊕U)),
      (∀ u : U,chi (deleteVertices H {u})+1=chi H) ∧
      IsExtension (join F H) N ∧
      (∀ X : Set V, OriginalLoss F H N X=loss F X+epsilon F X) ∧
      (EdgesQualify F → IsDoubleCritical (extensionGraph (join F H) N) ∧
        extensionGraph (join F H) N≠⊤) := by
  classical
  obtain ⟨W,enumW,P,β,hbit,hSupply⟩ := direct96_bit_request_supply
  let _ : Fintype W := enumW
  obtain ⟨n,hn,A,enumA,Nbase,hExt,hGain,hDC⟩ :=
    direct_fixed_point_extension F P β hF hbit hSupply
  let _ : Fintype A := enumA
  let K := sigmaJoin (fixedFactorGraph F P (N:=n))
  let i := fixedOriginalEmbedding (V:=V) (W:=W) (n:=n)
  let U := ((Set.range i)ᶜ : Set (Σ k : Option (Fin n),fixedFactorVertex V W k))
  let enumU := Fintype.ofFinite U
  let _ : Fintype U := enumU
  let H := remainderGraph K i
  let es := splitOriginalIso F K i (fixed_original_adj F P) (fixed_original_cross F P)
  let N := transportNeighborhood es.symm Nbase
  let E := extensionTransportIso es.symm Nbase
  have hW := isExtension_transport es.symm Nbase hExt
  refine ⟨U,A,enumU,enumA,H,N,
    split_remainder_deletion F K i (fixed_original_adj F P)
      (fixed_original_cross F P) hExt.2.2.1,hW,?_,?_⟩
  · intro X
    by_cases hX : Qualifies F X
    · have hT := hGain X hX
      change loss (extensionGraph K Nbase) (joinVertexSet (i '' X) ∅) = loss F X+1 at hT
      have hI := splitOriginalIso_target F K i (fixed_original_adj F P)
        (fixed_original_cross F P) X
      change es '' joinVertexSet X (∅ : Set U) = i '' X at hI
      have hI' : es.symm '' (i '' X) = joinVertexSet X (∅ : Set U) := by
        rw [←hI]
        exact Equiv.symm_image_image es.toEquiv (joinVertexSet X (∅ : Set U))
      have htrans := loss_iso_image E (joinVertexSet (i '' X) ∅)
      rw [extensionTransport_image_target,hI',hT] at htrans
      change OriginalLoss F H N X = loss F X+1 at htrans
      simpa [epsilon,hX] using htrans
    · have hu := extension_loss_upper F H N X hF hW
      have hl := (extension_loss_sandwich F H N X hW).1
      change OriginalLoss F H N X ≤ loss F X+epsilon F X at hu
      change loss F X ≤ OriginalLoss F H N X at hl
      have hzero : epsilon F X=0 := by simp [epsilon,hX]
      omega
  · intro hqual
    have hD := hDC hqual
    let i₀ : Fin n := ⟨0,by omega⟩
    have hnc := fixed_contains_bit_noncomplete F P i₀ Nbase (bit_graph_noncomplete P β hbit)
    exact ⟨doubleCritical_of_iso E hD,noncomplete_of_iso E hnc⟩

theorem theorem81_direct_fixedpoint_extension_maxima [Fintype V] (F : SimpleGraph V)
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
  refine ⟨?_,direct_fixed_point_simultaneous_maxima F hF ht,?_⟩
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
        direct_fixed_point_simultaneous_maxima F hF ht
      exact ⟨U,A,enumU,enumA,H,N,hH,hW,(hDC h).1,(hDC h).2⟩

end DoubleCritical.FixedPointRequests
