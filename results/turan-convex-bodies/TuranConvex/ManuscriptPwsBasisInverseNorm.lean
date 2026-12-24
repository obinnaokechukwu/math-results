module
public import TuranConvex.ManuscriptPwsComplexOrthogonalChartPhase

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_basis_inverse_coordinate
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (x : Fin d → ℝ) (j : Fin d) :
    b.repr.symm (WithLp.toLp 2 x) j = ∑ i, x i * b i j := by
  let P : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin d => ℝ) j
  have H := congrArg P (b.sum_repr_symm (WithLp.toLp 2 x))
  rw [map_sum] at H
  simpa only [P, PiLp.projₗ_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul] using H.symm

public theorem manuscript_pws_complex_chart_inverse_re_vector
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℂ) :
    WithLp.toLp 2 (fun j => (manuscript_pws_complex_chart_inverse b z j).re) =
      b.repr.symm (WithLp.toLp 2 (fun j => (z j).re)) := by
  ext j
  rw [PiLp.toLp_apply, manuscript_pws_complex_chart_inverse_re,
    manuscript_pws_basis_inverse_coordinate]

public theorem manuscript_pws_complex_chart_inverse_im_vector
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℂ) :
    WithLp.toLp 2 (fun j => (manuscript_pws_complex_chart_inverse b z j).im) =
      b.repr.symm (WithLp.toLp 2 (fun j => (z j).im)) := by
  ext j
  rw [PiLp.toLp_apply, manuscript_pws_complex_chart_inverse_im,
    manuscript_pws_basis_inverse_coordinate]

public theorem manuscript_pws_complex_chart_inverse_preserves_real_and_imag_norms
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (z : Fin d → ℂ) :
    ‖(WithLp.toLp 2 (fun j => (manuscript_pws_complex_chart_inverse b z j).re) :
      EuclideanSpace ℝ (Fin d))‖ = ‖(WithLp.toLp 2 (fun j => (z j).re) :
        EuclideanSpace ℝ (Fin d))‖ ∧
    ‖(WithLp.toLp 2 (fun j => (manuscript_pws_complex_chart_inverse b z j).im) :
      EuclideanSpace ℝ (Fin d))‖ = ‖(WithLp.toLp 2 (fun j => (z j).im) :
        EuclideanSpace ℝ (Fin d))‖ :=
  ⟨congrArg norm (manuscript_pws_complex_chart_inverse_re_vector b z) |>.trans (b.repr.symm.norm_map _),
    congrArg norm (manuscript_pws_complex_chart_inverse_im_vector b z) |>.trans (b.repr.symm.norm_map _)⟩

end TuranConvex
