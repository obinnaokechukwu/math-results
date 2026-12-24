module
public import TuranConvex.ManuscriptLpTwoDenseDomain
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory

namespace TuranConvex

public noncomputable def manuscript_extend_integrable_Lp2_map
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : manuscript_Lp2_integrable_submodule μ →ₗ[ℂ] Lp ℂ 2 μ)
    (hn : ∀ u, ‖f u‖ = ‖(u : Lp ℂ 2 μ)‖) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  f.extendOfIsometry (e := (manuscript_Lp2_integrable_submodule μ).subtype)
    (manuscript_Lp2_integrable_submodule_dense_by_threshold μ).denseRange_subtypeVal hn

public theorem manuscript_extend_integrable_Lp2_map_apply
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : manuscript_Lp2_integrable_submodule μ →ₗ[ℂ] Lp ℂ 2 μ)
    (hn : ∀ u, ‖f u‖ = ‖(u : Lp ℂ 2 μ)‖)
    (u : manuscript_Lp2_integrable_submodule μ) :
    manuscript_extend_integrable_Lp2_map μ f hn u = f u :=
  f.extendOfIsometry_eq (e := (manuscript_Lp2_integrable_submodule μ).subtype)
    (manuscript_Lp2_integrable_submodule_dense_by_threshold μ).denseRange_subtypeVal hn u

end TuranConvex
