module
public import TuranConvex.CompareShapeVariationNormalizedWeightEvaluationContraction
public import TuranConvex.CompareShapeVariationNormalizedWeightTransport
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

public section
open MeasureTheory

namespace TuranConvex

/-- Differentiate the transported exact normalized kernel by its bounded
evaluation map; no derivative is moved inside an integral. -/
theorem compareShapeVariation_normalizedWeight_transportDerivative
    {T : Type*} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T]
    [BorelSpace T] (σ : Measure T) [IsFiniteMeasure σ]
    (K : T → C(T,ℝ)) (q : ℝ → T → T)
    (hMP : ∀ t, MeasurePreserving (q t) σ σ)
    (hKq : ∀ t x y, K (q t x) (q t y) = K x y)
    (hK : ∀ x y, 0 ≤ K x y) (hZ : ∀ x, 0 < ∫ y, K x y ∂σ)
    (f df : C(T,ℝ)) (U : ℝ → C(T,ℝ))
    (hU : ∀ t y, U t y = f (q t y)) (hder : HasDerivAt U df 0)
    (x : T) :
    let A (v : C(T,ℝ)) (z : T) := (∫ y, K z y * v y ∂σ) / (∫ y, K z y ∂σ)
    HasDerivAt (fun t => A f (q t x)) (A df x) 0 := by
  let A (v : C(T,ℝ)) (z : T) := (∫ y, K z y * v y ∂σ) / (∫ y, K z y ∂σ)
  obtain ⟨L,hL,_⟩ :=
    compareShapeVariation_normalizedWeight_evaluationContraction σ (K x) (hK x) (hZ x)
  have hLoc (v : C(T,ℝ)) : L v = A v x := hL v
  have heq : (fun t => L (U t)) = (fun t => A f (q t x)) := by
    funext t
    calc
      L (U t) = A (U t) x := hLoc (U t)
      _ = (∫ y, K x y * f (q t y) ∂σ) / (∫ y, K x y ∂σ) := by
        unfold A
        simp_rw [hU t]
      _ = A f (q t x) :=
        (compareShapeVariation_normalizedWeight_transport σ (q t) (hMP t)
          (K x) (K (q t x)) f (hKq t x)).symm
  have hLL : HasFDerivAt L L (U 0) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    exact Filter.Eventually.of_forall (fun h => by
      rw [map_add, add_sub_cancel_left, sub_self, norm_zero]
      exact mul_nonneg hc.le (norm_nonneg h))
  have hC : HasDerivAt (fun t => L (U t)) (L df) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hLL hder
  rw [heq, hLoc df] at hC
  exact hC

end TuranConvex
