module
public import TuranConvex.ManuscriptPoissonCorrelationJoint
public import TuranConvex.ManuscriptPoissonCorrelationZero

open MeasureTheory

namespace TuranConvex

public theorem manuscript_real_kernel_correlation_zero_one_scale
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : AEStronglyMeasurable f volume)
    (hf₂ : Integrable (fun x => ‖f x‖^2))
    (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : Integrable (fun x => (K x : ℂ)))
    (hz : ∀ η, (∫ y, (K (y - η) : ℂ) * f y) = 0) :
    (∫ x, K x • compareShapeVariation_literalAutocorrelation f x) = 0 := by
  let k (x : EuclideanSpace ℝ (Fin d)) : ℂ := K x
  have hG := manuscript_poisson_correlation_joint_integrable f k hf hf₂ hK
  have h0 := manuscript_poisson_correlation_zero f k hG hz
  simp only [Complex.real_smul]
  exact h0

end TuranConvex
