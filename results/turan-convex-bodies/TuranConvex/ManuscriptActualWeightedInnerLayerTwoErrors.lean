module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TuranConvex.ManuscriptActualWeightedInnerBulkError
import TuranConvex.ManuscriptActualWeightedInnerBoundaryError

open Set MeasureTheory
namespace TuranConvex

/-- The two actual inner-cutoff errors after angular integration.
Compact true Fubini supplies integrability of the terms being
subtracted. The two errors are quantitative and simultaneous,
so their limit preserves the physical cutoff flux identity. -/
public theorem manuscript_actual_weighted_inner_layer_two_errors
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (σ : Measure S) [IsFiniteMeasure σ]
    (A B : S → ℝ) (hA : Continuous A) (hB : Continuous B)
    (f : S × ℝ → ℂ) (hf : Continuous f) (L : ℝ) (hL : 0≤L)
    (hBound : ∀ w : S, ∀ r ∈ Ioc (0:ℝ) 1, ‖f (w,r)‖≤1)
    (hLip : ∀ w : S, ∀ r ∈ Icc (0:ℝ) 1, ‖f (w,r)-f (w,1)‖≤L*(1-r))
    (ε : ℝ) (hε : 0<ε) (hε₁ : ε≤1) :
    let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    let D := fun r : ℝ => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
    let Iε := ∫ v : S × ℝ, (A v.1) • (C v.2 • f v) ∂σ.prod ν
    let I := ∫ v : S × ℝ, (A v.1) • f v ∂σ.prod ν
    let Jε := ∫ v : S × ℝ, (B v.1) • (D v.2 • f v) ∂σ.prod ν
    let J := ∫ w : S, (B w) • f (w,1) ∂σ
    ‖Iε-I‖ ≤ (∫ w : S, |A w| ∂σ)*ε ∧
      ‖Jε-J‖ ≤ ((∫ w : S, |B w| ∂σ)*L)*ε := by
  exact ⟨manuscript_actual_weighted_inner_bulk_error σ A hA f hf hBound ε hε hε₁,
    manuscript_actual_weighted_inner_boundary_error σ B hB f hf L hL hLip ε hε hε₁⟩

end TuranConvex
