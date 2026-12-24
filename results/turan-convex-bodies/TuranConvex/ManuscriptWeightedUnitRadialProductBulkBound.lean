module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Prod

open Set MeasureTheory
namespace TuranConvex

/-- The measured angular lift of the original physical bulk error, on
the exact unit radial product measure. -/
public theorem manuscript_weighted_unit_radial_product_bulk_bound
    {S : Type*} [MeasurableSpace S]
    (σ : Measure S) [IsFiniteMeasure σ]
    (Fε F : S × ℝ → ℂ) (A : S → ℝ) (ε : ℝ)
    (hIA : Integrable (fun w : S => |A w|) σ) :
    let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
    ∀ (_hFε : Integrable Fε (σ.prod ν)) (_hF : Integrable F (σ.prod ν)),
      (∀ w : S, ‖(∫ r : ℝ, Fε (w,r) ∂ν)-(∫ r : ℝ, F (w,r) ∂ν)‖≤ε*|A w|) →
      ‖(∫ v, Fε v ∂σ.prod ν)-(∫ v, F v ∂σ.prod ν)‖≤(∫ w, |A w| ∂σ)*ε := by
  intro ν hFε hF hPoint
  rw [integral_prod _ hFε,integral_prod _ hF,
    ← integral_sub hFε.integral_prod_left hF.integral_prod_left]
  calc
    _ ≤ ∫ w, ‖(∫ r, Fε (w,r) ∂ν)-(∫ r, F (w,r) ∂ν)‖ ∂σ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ w, ε*|A w| ∂σ := integral_mono_ae
      (hFε.integral_prod_left.sub hF.integral_prod_left).norm (hIA.const_mul ε)
      (Filter.Eventually.of_forall hPoint)
    _ = _ := by rw [integral_const_mul,mul_comm]

end TuranConvex
