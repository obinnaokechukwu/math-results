module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Norm
import TuranConvex.ActualIntegratedScaledComplexResidual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ComplexConjugate
namespace TuranConvex

/-- Fubini gives the literal nested real cross/energy expansion
using genuine product square-integrability of both profiles. -/
public theorem actual_nested_scaled_complex_residual
    {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (σ : Measure S) (μ : Measure X) [SFinite σ] [SFinite μ]
    (f g : S × X → ℂ) (hmf : AEStronglyMeasurable f (σ.prod μ))
    (hmg : AEStronglyMeasurable g (σ.prod μ))
    (hf : Integrable (fun p => ‖f p‖^2) (σ.prod μ))
    (hg : Integrable (fun p => ‖g p‖^2) (σ.prod μ))
    (κ s : ℝ) :
    let A := fun θ : S => κ*∫ x, ‖f (θ,x)‖^2 ∂μ
    let B := fun θ : S => κ*∫ x, ‖g (θ,x)‖^2 ∂μ
    let C := fun θ : S => κ*∫ x, (f (θ,x)*conj (g (θ,x))).re ∂μ
    let R := fun θ : S => κ*∫ x, ‖f (θ,x)-(s:ℂ)*g (θ,x)‖^2 ∂μ
    Integrable A σ ∧ Integrable B σ ∧ Integrable C σ ∧ Integrable R σ ∧
      (∫ θ,R θ ∂σ) = (∫ θ,A θ ∂σ)-2*s*(∫ θ,C θ ∂σ)+s^2*(∫ θ,B θ ∂σ) := by
  intro A B C R
  obtain ⟨hp,hr,he⟩ := actual_integrated_scaled_complex_residual f g hmf hmg hf hg s
  have hPre : Integrable (fun p => (f p*conj (g p)).re) (σ.prod μ) :=
    Complex.reCLM.integrable_comp hp
  have hA : Integrable A σ := hf.integral_prod_left.const_mul _
  have hB : Integrable B σ := hg.integral_prod_left.const_mul _
  have hC : Integrable C σ := hPre.integral_prod_left.const_mul _
  have hR : Integrable R σ := hr.integral_prod_left.const_mul _
  refine ⟨hA,hB,hC,hR,?_⟩
  dsimp only [A,B,C,R]
  simp only [integral_const_mul]
  have hRe : (∫ z : S×X, (f z*conj (g z)).re ∂σ.prod μ) =
      (∫ z : S×X,f z*conj (g z) ∂σ.prod μ).re := integral_re hp
  rw [← integral_prod _ hr,← integral_prod _ hf,← integral_prod _ hg,
    ← integral_prod _ hPre,hRe,he]
  ring

end TuranConvex
