module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open MeasureTheory

namespace TuranConvex

/-- The literal integral product on continuous maps on a compact domain
with a finite open-positive measure is an anisotropic symmetric bilinear
form. This provides the finite polynomial span projection without an L²
space or its orthogonal projection instance. -/
public theorem continuous_integral_product_bilinear
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    ∃ B : C(X,ℝ) →ₗ[ℝ] C(X,ℝ) →ₗ[ℝ] ℝ,
      (∀ f g, B f g = ∫ x, f x*g x ∂μ) ∧
      (∀ f g, B f g = B g f) ∧
      (∀ f : C(X,ℝ), f ≠ 0 → 0 < B f f) := by
  have hI (f g : C(X,ℝ)) : Integrable (fun x => f x*g x) μ :=
    (f.continuous.mul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let B₀ (f : C(X,ℝ)) : C(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ x, f x*g x ∂μ
      map_add' := by
        intro g h
        change (∫ x, f x*(g x+h x) ∂μ) =
          (∫ x, f x*g x ∂μ)+(∫ x, f x*h x ∂μ)
        simp_rw [mul_add]
        exact integral_add (hI f g) (hI f h)
      map_smul' := by
        intro c g
        change (∫ x, f x*(c*g x) ∂μ) = c*(∫ x, f x*g x ∂μ)
        simp_rw [show ∀ x, f x*(c*g x) = c*(f x*g x) from fun x => by ring]
        exact integral_const_mul _ _ }
  let B : C(X,ℝ) →ₗ[ℝ] C(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := B₀
      map_add' := by
        intro f g
        ext h
        change (∫ x, (f x+g x)*h x ∂μ) =
          (∫ x, f x*h x ∂μ)+(∫ x, g x*h x ∂μ)
        simp_rw [add_mul]
        exact integral_add (hI f h) (hI g h)
      map_smul' := by
        intro c f
        ext g
        change (∫ x, (c*f x)*g x ∂μ)=c*(∫ x, f x*g x ∂μ)
        simp_rw [mul_assoc]
        exact integral_const_mul _ _ }
  refine ⟨B,fun _ _ => rfl,?_,?_⟩
  · intro f g
    change (∫ x, f x*g x ∂μ)=(∫ x, g x*f x ∂μ)
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  · intro f hf
    change 0 < ∫ x, f x*f x ∂μ
    have hExists : ∃ x, f x ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hf
      ext x
      exact hn x
    obtain ⟨x,hx⟩ := hExists
    let U := {x:X | 0 < f x*f x}
    have hU : IsOpen U := isOpen_lt continuous_const (f.continuous.mul f.continuous)
    have hUn : U.Nonempty := ⟨x,mul_self_pos.mpr hx⟩
    have hSub : U ⊆ Function.support (fun x => f x*f x) := fun _ hz => ne_of_gt hz
    apply (integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => mul_self_nonneg (f x))) (hI f f)).mpr
    exact lt_of_lt_of_le (hU.measure_pos μ hUn) (measure_mono hSub)

end TuranConvex
