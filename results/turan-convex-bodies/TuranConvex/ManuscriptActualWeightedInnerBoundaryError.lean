module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TuranConvex.ManuscriptContinuousUnitRadialProductIntegrable
import TuranConvex.ManuscriptActualInnerSmoothRadialBoundaryLayerFromFTC
import TuranConvex.ManuscriptWeightedUnitRadialProductBoundaryBound
import TuranConvex.ManuscriptActualWeightedInnerBoundaryPointwise
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set MeasureTheory
namespace TuranConvex

/-- The original weighted physical boundary-layer error on the actual normalized
radial product. This is the second conjunct of the physical two-error estimate. -/
public theorem manuscript_actual_weighted_inner_boundary_error
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (σ : Measure S) [IsFiniteMeasure σ]
    (B : S → ℝ) (hB : Continuous B)
    (f : S × ℝ → ℂ) (hf : Continuous f) (L : ℝ) (hL : 0≤L)
    (hLip : ∀ w : S, ∀ r ∈ Icc (0:ℝ) 1, ‖f (w,r)-f (w,1)‖≤L*(1-r))
    (ε : ℝ) (hε : 0<ε) (hε₁ : ε≤1) :
    let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
    let D := fun r : ℝ => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
    let Jε := ∫ v : S × ℝ, (B v.1) • (D v.2 • f v) ∂σ.prod ν
    let J := ∫ w : S, (B w) • f (w,1) ∂σ
    ‖Jε-J‖ ≤ ((∫ w : S, |B w| ∂σ)*L)*ε := by
  intro ν D Jε J
  let Gε := fun v : S × ℝ => (B v.1) • (D v.2 • f v)
  let G := fun w : S => (B w) • f (w,1)
  obtain ⟨_,hDc,_,_,_,_,_⟩ := manuscript_actual_inner_smooth_radial_boundary_layer_from_FTC ε hε hε₁
  have hGε : Integrable Gε (σ.prod ν) :=
    manuscript_continuous_unit_radial_product_integrable σ Gε
      ((hB.comp continuous_fst).smul ((hDc.comp continuous_snd).smul hf))
  have hGG : Continuous G := hB.smul (hf.comp (continuous_id.prodMk continuous_const))
  have hG : Integrable G σ :=
    hGG.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hIB : Integrable (fun w : S => |B w|) σ :=
    hB.abs.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hPoint (w : S) : ‖(∫ r, Gε (w,r) ∂ν)-G w‖≤(L*ε)*|B w| :=
    manuscript_actual_weighted_inner_boundary_pointwise (B w) (fun r => f (w,r))
      (hf.comp (continuous_const.prodMk continuous_id)) L hL (hLip w) ε hε hε₁
  exact manuscript_weighted_unit_radial_product_boundary_bound σ Gε G B L ε hIB hG hGε hPoint

end TuranConvex
