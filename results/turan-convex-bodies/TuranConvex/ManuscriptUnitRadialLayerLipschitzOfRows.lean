module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

open Set MeasureTheory
namespace TuranConvex

/-- The original measured boundary-layer estimate for a real, continuous,
nonnegative normalized density supported in the actual radial shell. -/
public theorem manuscript_unit_radial_layer_lipschitz_of_rows
    (f : ℝ → ℂ) (hf : Continuous f) (ε L : ℝ)
    (hL : 0 ≤ L)
    (hLip : ∀ r ∈ Icc (1-ε) 1, ‖f r-f 1‖ ≤ L*(1-r))
    (D : ℝ → ℝ) (hC : Continuous D) (hPos : ∀ r : ℝ, 0 ≤ D r)
    (hZ : ∀ r : ℝ, r ∉ Icc (1-ε) 1 → D r=0)
    (hMass : (∫ r in Ioc (0:ℝ) 1, D r)=1) :
    ‖(∫ r in Ioc (0:ℝ) 1, D r • f r)-f 1‖ ≤ L*ε := by
  let J := Ioc (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict J
  let F := fun r : ℝ => D r • (f r-f 1)
  have hDom : Integrable (fun r : ℝ => (L*ε)*D r) μ := by
    apply Integrable.const_mul _ _
    have hD₀ : IntegrableOn D (Icc (0:ℝ) 1) := hC.continuousOn.integrableOn_compact isCompact_Icc
    exact hD₀.mono_set Ioc_subset_Icc_self
  have hF : Integrable F μ := by
    have hC₀ : Continuous F := hC.smul (hf.sub continuous_const)
    have hI : IntegrableOn F (Icc (0:ℝ) 1) := hC₀.continuousOn.integrableOn_compact isCompact_Icc
    exact hI.mono_set Ioc_subset_Icc_self
  have hFI : Integrable (fun r : ℝ => D r • f r) μ := by
    have hC₀ : Continuous (fun r : ℝ => D r • f r) := hC.smul hf
    have hI : IntegrableOn (fun r : ℝ => D r • f r) (Icc (0:ℝ) 1) :=
      hC₀.continuousOn.integrableOn_compact isCompact_Icc
    exact hI.mono_set Ioc_subset_Icc_self
  have hF₀ : Integrable (fun r : ℝ => D r • f 1) μ := by
    have hC₀ : Continuous (fun r : ℝ => D r • f 1) := hC.smul continuous_const
    have hI : IntegrableOn (fun r : ℝ => D r • f 1) (Icc (0:ℝ) 1) :=
      hC₀.continuousOn.integrableOn_compact isCompact_Icc
    exact hI.mono_set Ioc_subset_Icc_self
  have hEq : (∫ r, F r ∂μ) = (∫ r, D r • f r ∂μ)-f 1 := by
    change (∫ r, D r • (f r-f 1) ∂μ) = _
    simp_rw [smul_sub]
    rw [integral_sub hFI hF₀,integral_smul_const]
    change _ - (∫ r in J, D r) • f 1 = _
    rw [hMass,one_smul]
  have hBound : ∀ᵐ r ∂μ, ‖F r‖ ≤ (L*ε)*D r := by
    apply Filter.Eventually.of_forall
    intro r
    by_cases hr : r ∈ Icc (1-ε) 1
    · have hr₁ : 1-r ≤ ε := by linarith only [hr.1]
      change ‖D r • (f r-f 1)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hPos r),mul_comm (L*ε)]
      exact mul_le_mul_of_nonneg_left ((hLip r hr).trans (mul_le_mul_of_nonneg_left hr₁ hL)) (hPos r)
    · simp only [F,hZ r hr,zero_smul,norm_zero,mul_zero,le_refl]
  change ‖(∫ r, D r • f r ∂μ)-f 1‖ ≤ L*ε
  rw [← hEq]
  calc
    _ ≤ ∫ r, ‖F r‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ r, (L*ε)*D r ∂μ := integral_mono_ae hF.norm hDom hBound
    _ = _ := by rw [integral_const_mul,hMass,mul_one]

end TuranConvex
