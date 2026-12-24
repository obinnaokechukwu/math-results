module
public import TuranConvex.LiteralFourierPointwisePolarization
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem literalFourier_integrated_polarization
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f g : X → ℂ)
    (hmf : AEStronglyMeasurable f μ) (hmg : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x => ‖f x‖^2) μ) (hg : Integrable (fun x => ‖g x‖^2) μ)
    (hrp : Integrable (fun x => ‖f x + g x‖^2) μ)
    (hrm : Integrable (fun x => ‖f x - g x‖^2) μ)
    (hip : Integrable (fun x => ‖f x + Complex.I * g x‖^2) μ)
    (him : Integrable (fun x => ‖f x - Complex.I * g x‖^2) μ) :
    Integrable (fun x => f x * conj (g x)) μ ∧
    ((∫ x, ‖f x + g x‖^2 ∂μ) - (∫ x, ‖f x - g x‖^2 ∂μ) =
      4 * (∫ x, f x * conj (g x) ∂μ).re) ∧
    ((∫ x, ‖f x + Complex.I * g x‖^2 ∂μ) -
        (∫ x, ‖f x - Complex.I * g x‖^2 ∂μ) =
      4 * (∫ x, f x * conj (g x) ∂μ).im) := by
  let P (x : X) := f x * conj (g x)
  let M (x : X) := (‖f x‖^2 + ‖g x‖^2) / 2
  have hM : Integrable M μ := (hf.add hg).div_const 2
  have hmP : AEStronglyMeasurable P μ :=
    hmf.mul (Complex.conjCLE.continuous.comp_aestronglyMeasurable hmg)
  have hP : Integrable P μ := by
    refine hM.mono' hmP (ae_of_all _ fun x => ?_)
    dsimp only [P, M]
    rw [norm_mul, Complex.norm_conj, le_div_iff₀ (zero_lt_two : (0 : ℝ) < 2)]
    calc
      _ = 2 * (‖f x‖ * ‖g x‖) := mul_comm _ _
      _ = 2 * ‖f x‖ * ‖g x‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := two_mul_le_add_sq _ _
  have hre : (∫ x, (P x).re ∂μ) = (∫ x, P x ∂μ).re := integral_re hP
  have him' : (∫ x, (P x).im ∂μ) = (∫ x, P x ∂μ).im := integral_im hP
  refine ⟨hP, ?_, ?_⟩
  · rw [← integral_sub hrp hrm, ← hre, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => (literalFourier_polarization_pointwise (f x) (g x)).1)
  · rw [← integral_sub hip him, ← him', ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => (literalFourier_polarization_pointwise (f x) (g x)).2)

end TuranConvex
