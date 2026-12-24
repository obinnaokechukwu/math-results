module
public import TuranConvex.ManuscriptBoasKacActualCarrierAdmissible
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptPwsActualRadialCarrierRealAxis

namespace TuranConvex

public theorem manuscript_boas_actual_even_trace_orthogonal
    {d : ℕ} (g : ℝ → ℂ)
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier d g) ∘ L) =
      manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier d g) := by
  funext x
  change manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier d g) (L x) =
    manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier d g) x
  have hs :
      (∑ j : Fin d, ((L x) j : ℂ)^2) = ∑ j : Fin d, (x j : ℂ)^2 :=
    (manuscript_radial_square_on_real_carrier (L x)).trans
      ((congrArg (fun y : ℝ => (y : ℂ)^2) (L.norm_map x)).trans
        (manuscript_radial_square_on_real_carrier x).symm)
  let μ := MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)
  let gE := fun s : ℝ => (2 : ℂ)⁻¹ * (g s + g (-s))
  let F : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (E := ℂ)
    (fun n => manuscript_scalar_fourier_moment_coefficient μ gE (2*n))
  change F (∑ j : Fin d, ((L x) j : ℂ)^2) = F (∑ j : Fin d, (x j : ℂ)^2)
  exact congrArg F hs

end TuranConvex
