module
public import Turan.Standalone.PoissonEuclideanDensity
public import TuranConvex.ManuscriptEuclideanL1Dilation

open MeasureTheory

namespace TuranLiteralPoisson

public theorem scaledDensity_integrable_complex_from_unit
    {d : ℕ} (a : ℝ) (ha : 0 < a) (hD : Integrable (@unitDensity d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (((a^d)⁻¹ * unitDensity (a⁻¹ • x) : ℝ) : ℂ)) :=
  Integrable.ofReal ((TuranConvex.manuscript_euclidean_integrable_nonzero_dilation
    (@unitDensity d) hD a⁻¹ (inv_ne_zero ha.ne')).const_mul _)

end TuranLiteralPoisson
