module
public import Turan.Standalone.PoissonEuclideanProduct
public import Turan.Standalone.PoissonEuclideanDensity
public import Turan.Standalone.PoissonCoordinateScaling

open scoped BigOperators

namespace TuranLiteralPoisson

public theorem weight_fourier_normalized {d : ℕ} (a : ℝ) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin d)) :
    TuranConvex.compareShapeVariation_manuscriptLiteralFourier
      (fun ξ : EuclideanSpace ℝ (Fin d) => (weight a ξ : ℂ)) x =
      (((2 * Real.pi)^d * ((a^d)⁻¹ * unitDensity (a⁻¹ • x)) : ℝ) : ℂ) := by
  rw [(weight_fourier_product a ha x).2, ← Complex.ofReal_prod]
  congr 1
  have hPoint (i : Fin d) :
      (2 * a / (a^2 + (x i)^2) : ℝ) =
        ((2 * Real.pi) * a⁻¹) * ((1 / (1 + ((a⁻¹ • x) i)^2)) / Real.pi) :=
    cauchy_coordinate_scaling a (x i) ha
  change (∏ i : Fin d, 2 * a / (a^2 + (x i)^2)) =
    (2 * Real.pi)^d * ((a^d)⁻¹ * ∏ i : Fin d, (1 / (1 + ((a⁻¹ • x) i)^2)) / Real.pi)
  simp_rw [hPoint]
  rw [Finset.prod_mul_distrib, Fin.prod_const, mul_pow, inv_pow, mul_assoc]
end TuranLiteralPoisson
