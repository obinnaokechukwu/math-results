module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

public section
open MeasureTheory

namespace TuranConvex

/-- Exact change of variables for a transported normalized weight. Positivity
is not needed for this equality; it is needed separately for contraction. -/
theorem compareShapeVariation_normalizedWeight_transport
    {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    (σ : Measure T) (q : T → T) (hq : MeasurePreserving q σ σ)
    (K K' f : C(T,ℝ)) (hK : ∀ y, K' (q y) = K y) :
    (∫ y, K' y * f y ∂σ) / (∫ y, K' y ∂σ) =
      (∫ y, K y * f (q y) ∂σ) / (∫ y, K y ∂σ) := by
  have hSub (A : T → ℝ) (hA : Measurable A) :
      (∫ y, A y ∂σ) = ∫ y, A (q y) ∂σ := by
    have hh := integral_map hq.measurable.aemeasurable
      (hA.aestronglyMeasurable (μ := Measure.map q σ))
    rw [hq.map_eq] at hh
    exact hh
  have hDen : (∫ y, K' y ∂σ) = ∫ y, K y ∂σ := by
    calc
      _ = ∫ y, K' (q y) ∂σ := hSub K' K'.continuous.measurable
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hK)
  have hNum : (∫ y, K' y * f y ∂σ) = ∫ y, K y * f (q y) ∂σ := by
    calc
      _ = ∫ y, K' (q y) * f (q y) ∂σ :=
        hSub (fun y => K' y * f y) (K'.continuous.measurable.mul f.continuous.measurable)
      _ = _ := integral_congr_ae
        (Filter.Eventually.of_forall (fun y => congrArg (· * f (q y)) (hK y)))
  rw [hDen, hNum]

end TuranConvex
