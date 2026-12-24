module
public import Mathlib.Topology.Instances.Real.Lemmas

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.ProjIcc

open Set

namespace TuranConvex

/-- A continuous injective compact real arc has a continuous inverse on
its literal image interval. Extending that inverse by endpoint clamping
gives a continuous full-line height function with exact arc values. -/
public theorem manuscript_compact_arc_continuous_height
    (a b L U : ℝ) (hLU : L≤U) (X Y : ℝ → ℝ)
    (hX : ContinuousOn X (Icc a b)) (hY : ContinuousOn Y (Icc a b))
    (hInj : InjOn X (Icc a b)) (hImage : X '' Icc a b=Icc L U) :
    ∃ H : ℝ → ℝ, Continuous H ∧
      (∀ t∈Icc a b, H (X t)=Y t) ∧
      (∀ x∈Icc L U, ∃ t∈Icc a b, X t=x ∧ H x=Y t) := by
  classical
  let f : Icc a b → Icc L U := fun t => ⟨X t.val,by
    rw [← hImage]
    exact ⟨t.val,t.property,rfl⟩⟩
  have hf : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.mp hX).subtype_mk _
  have hfi : Function.Injective f := by
    intro t u htu
    apply Subtype.ext
    exact hInj t.property u.property (congrArg Subtype.val htu)
  have hfs : Function.Surjective f := by
    intro x
    have hx : x.val∈X '' Icc a b := by rw [hImage]; exact x.property
    obtain ⟨t,ht,htx⟩ := hx
    exact ⟨⟨t,ht⟩,Subtype.ext htx⟩
  let e := Equiv.ofBijective f ⟨hfi,hfs⟩
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : Icc a b ≃ₜ Icc L U :=
    Continuous.homeoOfEquivCompactToT2 (f := e) hf
  let H := fun x : ℝ => Y (g.symm (projIcc L U hLU x)).val
  have hH : Continuous H :=
    (continuousOn_iff_continuous_domRestrict.mp hY).comp
      (g.symm.continuous.comp continuous_projIcc)
  have hGraph (t : ℝ) (ht : t∈Icc a b) : H (X t)=Y t := by
    have hxt : X t∈Icc L U := by
      rw [← hImage]
      exact ⟨t,ht,rfl⟩
    change Y (g.symm (projIcc L U hLU (X t))).val=Y t
    rw [projIcc_of_mem hLU hxt]
    have heq : (⟨X t,hxt⟩ : Icc L U)=g ⟨t,ht⟩ := rfl
    rw [heq,g.symm_apply_apply]
  refine ⟨H,hH,hGraph,?_⟩
  intro x hx
  have hx' : x∈X '' Icc a b := by rw [hImage]; exact hx
  obtain ⟨t,ht,htx⟩ := hx'
  refine ⟨t,ht,htx,?_⟩
  rw [← htx]
  exact hGraph t ht

end TuranConvex
