module
public import TuranConvex.ManuscriptPwsBasisInverseNorm

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_complex_chart_inverse_real
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    manuscript_pws_complex_chart_inverse b (fun j => (b.repr v j : ℂ)) =
      fun j => (v j : ℂ) := by
  funext j
  have hcoord := manuscript_pws_basis_inverse_coordinate b (WithLp.ofLp (b.repr v)) j
  rw [WithLp.toLp_ofLp, b.repr.symm_apply_apply] at hcoord
  change v j = ∑ i, b.repr v i * b i j at hcoord
  rw [manuscript_pws_complex_chart_inverse, hcoord, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_mul _ _).symm

end TuranConvex
