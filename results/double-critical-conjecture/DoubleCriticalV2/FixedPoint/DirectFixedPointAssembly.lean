module

public import DoubleCriticalV2.FixedPoint.DirectFixedPointFamilies
public import DoubleCriticalV2.Extension.DirectSimultaneousExtension

/-! Apply the revised simultaneous extension once on the heterogeneous
family. The local obstruction budgets are selected on the fixed template
types before the number of auxiliary copies is chosen. -/

@[expose] public section
namespace DoubleCritical.FixedPointRequests

open ProductIsolation V2

variable {V W : Type} [Fintype V] [Fintype W]

theorem direct_fixed_point_extension (F : SimpleGraph V) (P : SimpleGraph W) (β : W→Bool)
    (hF : VertexCritical F) (hbit : BitProperty P β) (hSupply : EdgeRequestSupply P) :
    ∃ n : ℕ, 3≤n ∧
      ∃ (A : Type) (_ : Fintype A)
        (N : A → Set (Σ i : Option (Fin n),fixedFactorVertex V W i)),
        IsExtension (sigmaJoin (fixedFactorGraph F P)) N ∧
        (∀ X : Set V,Qualifies F X →
          loss (extensionGraph (sigmaJoin (fixedFactorGraph F P)) N)
            (joinVertexSet ((fun x : V =>
              (⟨none,x⟩ : Σ i : Option (Fin n),fixedFactorVertex V W i)) '' X) ∅)
            = loss F X+1) ∧
        (EdgesQualify F →
          IsDoubleCritical (extensionGraph (sigmaJoin (fixedFactorGraph F P)) N)) := by
  classical
  choose J L enumJ enumL B Q hReq using
    fixed_template_requests F P hF hSupply
  let _ : ∀ t,Fintype (J t) := enumJ
  let _ : ∀ t,Fintype (L t) := enumL
  obtain ⟨b,s0,j,hJ,hsize,hcap⟩ := uniform_template_bounds B
  obtain ⟨n,hn,hwidth,hcount,_⟩ := exists_direct_consecutive_dimensions
    (directFreeWidth b j) (Fintype.card W) (Fintype.card V)
  let T := DirectFixedPointTargets F P n
  let f := fixedTargetFactor F P (N:=n)
  let X := fixedTargetSet F P (N:=n)
  let G := fixedFactorGraph F P (N:=n)
  let ι := fixedBitSlot n
  let β' : ∀ k : Fin n, fixedFactorVertex V W (ι k) → Bool := fun _ => β
  let J' : T → Type := fun t => J (fixedTargetTemplate F P t)
  let L' : T → Type := fun t => L (fixedTargetTemplate F P t)
  let _ : ∀ t,Fintype (J' t) := fun t => enumJ (fixedTargetTemplate F P t)
  let _ : ∀ t,Fintype (L' t) := fun t => enumL (fixedTargetTemplate F P t)
  let B' : ∀ t,J' t → Finset (L' t) := fun t => B (fixedTargetTemplate F P t)
  let Q' : ∀ t,L' t → Set (fixedFactorVertex V W (f t)) := fixedTargetAllowed F P Q
  have hG : ∀ i,VertexCritical (G i) := fixed_factor_critical F P hF hbit.1
  have hb : ∀ k,BitProperty (G (ι k)) (β' k) := fun _ => hbit
  have hR : ∀ t,RequestConditions (G (f t)) (X t) (B' t) (Q' t) :=
    fixed_target_requests F P B Q hReq
  have hJ' : ∀ t,Fintype.card (J' t)≤b := fun t => hJ (fixedTargetTemplate F P t)
  have hsize' : ∀ t g,(B' t g).card≤s0 := fun t => hsize (fixedTargetTemplate F P t)
  have hc : Fintype.card T < 2^(n-2*(1+b*(6*j+2))) :=
    (direct_fixed_point_target_count F P n).trans_lt hcount
  obtain ⟨D,hExt,_,hGain,hDC⟩ := direct_simultaneous_extension_theorem
    G ι β' f X B' Q' b s0 j hG hb hR hJ' hsize' hcap hwidth hc
  let _ : Finite D.Occurrence := D.occurrence_finite
  let enum : Fintype D.Occurrence := Fintype.ofFinite _
  refine ⟨n,hn,D.Occurrence,enum,D.neighborhood ι f Q' β',hExt,?_,?_⟩
  · intro Y hY
    exact hGain (Sum.inr ⟨Y,hY⟩)
  · intro hqual
    exact hDC (fixed_loss_one_covered F P hqual)

end DoubleCritical.FixedPointRequests
