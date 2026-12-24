module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter

namespace TuranConvex

public theorem manuscript_integrate_factor_free_comparison_residual
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (q ℓ z : X → ℝ) (δ M gap : ℝ)
    (hq : Integrable q μ) (hℓ : Integrable ℓ μ) (hz : Integrable (fun x => (z x)^2) μ)
    (hδ : 0 ≤ δ) (hM : μ.real univ ≤ M)
    (hqInt : (∫ x, q x ∂μ) = gap)
    (hℓInt : 0 ≤ ∫ x, ℓ x ∂μ) :
    let R := fun x => q x - ℓ x + 4*(z x)^2 + δ
    (∀ᵐ x ∂μ, ∃ ν : ℝ, 0 ≤ ν ∧ ν/4 ≤ R x) →
    Integrable R μ ∧ 0 ≤ (∫ x, R x ∂μ) ∧
      (∫ x, R x ∂μ) ≤ gap + 4*(∫ x, (z x)^2 ∂μ) + M*δ := by
  intro R hR
  have hqℓ : Integrable (fun x => q x - ℓ x) μ := hq.sub hℓ
  have hz₄ : Integrable (fun x => (4 : ℝ)*(z x)^2) μ := hz.const_mul 4
  have hδI : Integrable (fun _ : X => δ) μ := integrable_const δ
  have hRI : Integrable R μ := (hqℓ.add hz₄).add hδI
  have hR₀ : ∀ᵐ x ∂μ, 0 ≤ R x := by
    filter_upwards [hR] with x hx
    obtain ⟨ν,hν,hνR⟩ := hx
    exact (div_nonneg hν (by positivity)).trans hνR
  refine ⟨hRI, integral_nonneg_of_ae hR₀, ?_⟩
  have hEq : (∫ x, R x ∂μ) =
      gap - (∫ x, ℓ x ∂μ) + 4*(∫ x, (z x)^2 ∂μ) + μ.real univ * δ := by
    change (∫ x, (q x - ℓ x + 4*(z x)^2) + δ ∂μ) = _
    have hBase : Integrable (fun x => q x - ℓ x + 4*(z x)^2) μ := hqℓ.add hz₄
    rw [integral_add hBase hδI, integral_add hqℓ hz₄,
      integral_sub hq hℓ, integral_const_mul, integral_const, smul_eq_mul, hqInt]
  rw [hEq]
  linarith only [hℓInt, mul_le_mul_of_nonneg_right hM hδ]

end TuranConvex
