module
public import Turan.Standalone.PoissonDensityNonnegative
public import Turan.Standalone.PoissonWeight
public import TuranConvex.ManuscriptPoissonCorrelationLimit

open MeasureTheory

namespace TuranLiteralPoisson

public theorem manuscript_actual_poisson_ae_zero_from_correlation_sequence
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : MemLp f 2 volume)
    (hzero : ∀ n, (∫ x, (((poissonScale n)^d)⁻¹ *
      unitDensity ((poissonScale n)⁻¹ • x)) •
      TuranConvex.compareShapeVariation_literalAutocorrelation f x) = 0) :
    f =ᵐ[volume] 0 :=
  TuranConvex.manuscript_correlation_dilation_zero_implies_ae_zero
    (@unitDensity d) (@unitDensity_mass d).1 unitDensity_nonnegative (@unitDensity_mass d).2
    f hf poissonScale poissonScale_pos_tendsto.1 poissonScale_pos_tendsto.2 hzero

end TuranLiteralPoisson
