module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TuranConvex.ManuscriptActualInnerRadialLayerLipschitzLimit

open Set MeasureTheory
namespace TuranConvex

/-- Actual radial shell estimate after multiplying the genuine physical
fibre by its real angular weight. -/
public theorem manuscript_actual_weighted_inner_boundary_pointwise
    (a : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (L : ℝ) (hL : 0≤L)
    (hLip : ∀ r ∈ Icc (0:ℝ) 1, ‖f r-f 1‖≤L*(1-r))
    (ε : ℝ) (hε : 0<ε) (hε₁ : ε≤1) :
    let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
    let D := fun r : ℝ => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
    ‖(∫ r : ℝ, a • (D r • f r) ∂ν)-a • f 1‖≤(L*ε)*|a| := by
  intro ν D
  rw [integral_smul,← smul_sub,norm_smul,Real.norm_eq_abs,mul_comm (L*ε)]
  have hSub : Icc (1-ε) 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left (sub_nonneg.mpr hε₁)
  have hRad : ‖(∫ r : ℝ, D r • f r ∂ν)-f 1‖ ≤ L*ε :=
    manuscript_actual_inner_radial_layer_lipschitz_limit f
      hf ε L hε hε₁ hL (fun r hr => hLip r (hSub hr))
  exact mul_le_mul_of_nonneg_left hRad (abs_nonneg _)

end TuranConvex
