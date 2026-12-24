module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TuranConvex.ManuscriptContinuousUnitRadialProductIntegrable
import TuranConvex.ManuscriptWeightedUnitRadialProductBulkBound
import TuranConvex.ManuscriptActualWeightedInnerBulkPointwise
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set MeasureTheory
namespace TuranConvex

/-- The original weighted inner cutoff bulk error on the actual normalized
radial product. This is the first conjunct of the physical two-error estimate. -/
public theorem manuscript_actual_weighted_inner_bulk_error
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (σ : Measure S) [IsFiniteMeasure σ]
    (A : S → ℝ) (hA : Continuous A)
    (f : S × ℝ → ℂ) (hf : Continuous f)
    (hBound : ∀ w : S, ∀ r ∈ Ioc (0:ℝ) 1, ‖f (w,r)‖≤1)
    (ε : ℝ) (hε : 0<ε) (hε₁ : ε≤1) :
    let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    let Iε := ∫ v : S × ℝ, (A v.1) • (C v.2 • f v) ∂σ.prod ν
    let I := ∫ v : S × ℝ, (A v.1) • f v ∂σ.prod ν
    ‖Iε-I‖ ≤ (∫ w : S, |A w| ∂σ)*ε := by
  intro ν C Iε I
  let Fε := fun v : S × ℝ => (A v.1) • (C v.2 • f v)
  let F := fun v : S × ℝ => (A v.1) • f v
  have hCc : Continuous C :=
    (Real.smoothTransition.contDiff (n := 0)).continuous.comp
      ((continuous_const.sub continuous_id).div_const ε)
  have hFε : Integrable Fε (σ.prod ν) :=
    manuscript_continuous_unit_radial_product_integrable σ Fε
      ((hA.comp continuous_fst).smul ((hCc.comp continuous_snd).smul hf))
  have hF : Integrable F (σ.prod ν) :=
    manuscript_continuous_unit_radial_product_integrable σ F ((hA.comp continuous_fst).smul hf)
  have hIA : Integrable (fun w : S => |A w|) σ :=
    hA.abs.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hPoint (w : S) :
      ‖(∫ r : ℝ, Fε (w,r) ∂ν)-(∫ r : ℝ, F (w,r) ∂ν)‖≤ε*|A w| :=
    manuscript_actual_weighted_inner_bulk_pointwise (A w) (fun r => f (w,r))
      (hf.comp (continuous_const.prodMk continuous_id)) (hBound w) ε hε hε₁
  exact manuscript_weighted_unit_radial_product_bulk_bound σ Fε F A ε hIA hFε hF hPoint

end TuranConvex
