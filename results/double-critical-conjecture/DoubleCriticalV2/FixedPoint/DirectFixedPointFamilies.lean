module

public import DoubleCriticalV2.FixedPoint.DirectFixedPointTargets
public import DoubleCriticalV2.FixedPoint.DirectBitRequestSupply

/-! Fixed local templates independent of N and heterogeneous factor family.
The original graph is present exactly once, at none. -/

@[expose] public section
namespace DoubleCritical.FixedPointRequests

open ProductIsolation V2

variable {V W : Type} [Fintype V] [Fintype W]

abbrev FixedPointTemplates (F : SimpleGraph V) (P : SimpleGraph W) :=
  LossOneEdges P ⊕ QualifyingTargets F

def fixedTemplateVertex (F : SimpleGraph V) (P : SimpleGraph W) :
    FixedPointTemplates F P → Type
  | Sum.inl _ => W
  | Sum.inr _ => V

def fixedTemplateGraph (F : SimpleGraph V) (P : SimpleGraph W) :
    (a : FixedPointTemplates F P) → SimpleGraph (fixedTemplateVertex F P a)
  | Sum.inl _ => P
  | Sum.inr _ => F

def fixedTemplateSet (F : SimpleGraph V) (P : SimpleGraph W) :
    (a : FixedPointTemplates F P) → Set (fixedTemplateVertex F P a)
  | Sum.inl e => {e.val.1,e.val.2}
  | Sum.inr a => a.val

omit [Fintype W] in
theorem fixed_template_requests (F : SimpleGraph V) (P : SimpleGraph W)
    (hF : VertexCritical F) (hSupply : EdgeRequestSupply P)
    (a : FixedPointTemplates F P) :
    ∃ (J L : Type) (_ : Fintype J) (_ : Fintype L)
      (B : J→Finset L) (Q : L→Set (fixedTemplateVertex F P a)),
      RequestConditions (fixedTemplateGraph F P a) (fixedTemplateSet F P a) B Q := by
  classical
  cases a with
  | inl e =>
    exact hSupply e.val.1 e.val.2 e.property.1 e.property.2
  | inr a =>
    let _ : Fintype (StarLabel F) := Fintype.ofFinite _
    exact ⟨Optimum F,StarLabel F,Fintype.ofFinite _,inferInstance,
      failureBlock F,(fun l => l.val),lower_request_conditions F hF.1 a.val a.property⟩

def fixedFactorVertex (V W : Type) {N : ℕ} : Option (Fin N) → Type
  | none => V
  | some _ => W

noncomputable instance {N : ℕ} (i : Option (Fin N)) :
    Fintype (fixedFactorVertex V W i) := by
  cases i with
  | none => change Fintype V; infer_instance
  | some _ => change Fintype W; infer_instance

def fixedFactorGraph (F : SimpleGraph V) (P : SimpleGraph W) {N : ℕ} :
    (i : Option (Fin N)) → SimpleGraph (fixedFactorVertex V W i)
  | none => F
  | some _ => P

def fixedBitSlot (N : ℕ) : Fin N ↪ Option (Fin N) :=
  ⟨some,fun _ _ h => Option.some.inj h⟩

def fixedTargetTemplate (F : SimpleGraph V) (P : SimpleGraph W) {N : ℕ} :
    DirectFixedPointTargets F P N → FixedPointTemplates F P
  | Sum.inl e => Sum.inl e.2
  | Sum.inr a => Sum.inr a

def fixedTargetFactor (F : SimpleGraph V) (P : SimpleGraph W) {N : ℕ} :
    DirectFixedPointTargets F P N → Option (Fin N)
  | Sum.inl e => some e.1
  | Sum.inr _ => none

omit [Fintype V] [Fintype W] in
theorem fixed_template_vertex_eq (F : SimpleGraph V) (P : SimpleGraph W) {N : ℕ}
    (a : DirectFixedPointTargets F P N) :
    fixedTemplateVertex F P (fixedTargetTemplate F P a) =
      fixedFactorVertex V W (fixedTargetFactor F P a) := by
  cases a <;> rfl

def fixedTargetSet (F : SimpleGraph V) (P : SimpleGraph W) {N : ℕ} :
    (a : DirectFixedPointTargets F P N) →
      Set (fixedFactorVertex V W (fixedTargetFactor F P a))
  | Sum.inl e => {e.2.val.1,e.2.val.2}
  | Sum.inr a => a.val

def fixedTargetAllowed (F : SimpleGraph V) (P : SimpleGraph W) {N : ℕ}
    {L : FixedPointTemplates F P → Type}
    (Q : ∀ t,L t → Set (fixedTemplateVertex F P t)) :
    (a : DirectFixedPointTargets F P N) →
      L (fixedTargetTemplate F P a) → Set (fixedFactorVertex V W (fixedTargetFactor F P a))
  | Sum.inl e => Q (Sum.inl e.2)
  | Sum.inr a => Q (Sum.inr a)

omit [Fintype V] [Fintype W] in
theorem fixed_target_requests (F : SimpleGraph V) (P : SimpleGraph W) {N : ℕ}
    {J L : FixedPointTemplates F P → Type}
    (B : ∀ t,J t → Finset (L t))
    (Q : ∀ t,L t → Set (fixedTemplateVertex F P t))
    (h : ∀ t,RequestConditions (fixedTemplateGraph F P t) (fixedTemplateSet F P t) (B t) (Q t))
    (a : DirectFixedPointTargets F P N) :
    RequestConditions (fixedFactorGraph F P (fixedTargetFactor F P a))
      (fixedTargetSet F P a) (B (fixedTargetTemplate F P a))
      (fixedTargetAllowed F P Q a) := by
  cases a with
  | inl e => exact h (Sum.inl e.2)
  | inr a => exact h (Sum.inr a)

omit [Fintype V] [Fintype W] in
theorem fixed_loss_one_covered (F : SimpleGraph V) (P : SimpleGraph W) {N : ℕ}
    (hqual : EdgesQualify F) (i : Option (Fin N)) (x y : fixedFactorVertex V W i)
    (ha : (fixedFactorGraph F P i).Adj x y) (hl : loss (fixedFactorGraph F P i) {x,y}=1) :
    ∃ t : DirectFixedPointTargets F P N,
      (fun z : fixedFactorVertex V W (fixedTargetFactor F P t) =>
         (⟨fixedTargetFactor F P t,z⟩ : Σ k : Option (Fin N),fixedFactorVertex V W k)) ''
          fixedTargetSet F P t = {⟨i,x⟩,⟨i,y⟩} := by
  cases i with
  | none =>
    have hq : Qualifies F {x,y} := hqual x y ha hl
    refine ⟨Sum.inr ⟨{x,y},hq⟩,?_⟩
    change (fun z : V => (⟨none,z⟩ : Σ k : Option (Fin N),fixedFactorVertex V W k)) ''
      {x,y} = {⟨none,x⟩,⟨none,y⟩}
    exact Set.image_pair _ _ _
  | some i =>
    refine ⟨Sum.inl (i,⟨(x,y),ha,hl⟩),?_⟩
    change (fun z : W => (⟨some i,z⟩ : Σ k : Option (Fin N),fixedFactorVertex V W k)) ''
      {x,y} = {⟨some i,x⟩,⟨some i,y⟩}
    exact Set.image_pair _ _ _

omit [Fintype V] [Fintype W] in
theorem fixed_factor_critical (F : SimpleGraph V) (P : SimpleGraph W) {N : ℕ}
    (hF : VertexCritical F) (hP : VertexCritical P) :
    ∀ i : Option (Fin N),VertexCritical (fixedFactorGraph F P i) := by
  intro i
  cases i with
  | none => exact hF
  | some _ => exact hP

end DoubleCritical.FixedPointRequests
