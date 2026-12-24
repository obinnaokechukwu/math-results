module
public import Turan.Standalone.PoissonPiIntegrand
public import Turan.Standalone.PoissonEuclideanCoordinates
public import Turan.Standalone.PoissonWeight

open scoped BigOperators

namespace TuranLiteralPoisson

public theorem poisson_phase_in_coordinates {d : ℕ} (a : ℝ)
    (ξ x : EuclideanSpace ℝ (Fin d)) :
    Complex.exp ((↑(-inner ℝ ξ x) : ℂ) * Complex.I) * (weight a ξ : ℂ) =
      poissonPiIntegrand a (poissonCoordinates d x) (poissonCoordinates d ξ) := by
  have hi : inner ℝ ξ x = ∑ i : Fin d, x i * ξ i := by
    calc
      _ = ∑ i : Fin d, inner ℝ (ξ i) (x i) := PiLp.inner_apply ξ x
      _ = _ := Finset.sum_congr rfl fun i _ => (Real.inner_apply (ξ i) (x i)).trans (mul_comm _ _)
  have hphase : (↑(-inner ℝ ξ x) : ℂ) * Complex.I =
      ∑ i : Fin d, (↑(-(x i) * ξ i) : ℂ) * Complex.I := by
    simp only [hi, ← Finset.sum_neg_distrib, Complex.ofReal_sum, Finset.sum_mul, neg_mul]
  change _ = ∏ i : Fin d, damped1D a (x i) (ξ i)
  calc
    _ = (∏ i : Fin d, (Real.exp (-a * |ξ i|) : ℂ)) *
        ∏ i : Fin d, Complex.exp (↑(-(x i) * ξ i) * Complex.I) := by
      rw [hphase, Complex.exp_sum, weight, Complex.ofReal_prod, mul_comm]
    _ = _ := by simp only [← Finset.prod_mul_distrib, damped1D]
end TuranLiteralPoisson
