module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Prod

open Set MeasureTheory
namespace TuranConvex

/-- The measured angular lift of the physical boundary-shell error,
using the literal normalized unit radial product measure. -/
public theorem manuscript_weighted_unit_radial_product_boundary_bound
    {S : Type*} [MeasurableSpace S]
    (σ : Measure S) [IsFiniteMeasure σ]
    (Gε : S × ℝ → ℂ) (G : S → ℂ) (B : S → ℝ) (L ε : ℝ)
    (hIB : Integrable (fun w : S => |B w|) σ) (hG : Integrable G σ) :
    let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
    ∀ (_hGε : Integrable Gε (σ.prod ν)),
      (∀ w : S, ‖(∫ r : ℝ, Gε (w,r) ∂ν)-G w‖≤(L*ε)*|B w|) →
      ‖(∫ v, Gε v ∂σ.prod ν)-(∫ w, G w ∂σ)‖≤((∫ w, |B w| ∂σ)*L)*ε := by
  intro ν hGε hPoint
  rw [integral_prod _ hGε,← integral_sub hGε.integral_prod_left hG]
  calc
    _ ≤ ∫ w, ‖(∫ r, Gε (w,r) ∂ν)-G w‖ ∂σ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, (L*ε)*|B w| ∂σ :=
      integral_mono_ae (hGε.integral_prod_left.sub hG).norm (hIB.const_mul (L*ε))
        (Filter.Eventually.of_forall hPoint)
    _ = _ := by rw [integral_const_mul,mul_comm (L*ε),← mul_assoc]

end TuranConvex
