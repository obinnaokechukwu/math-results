module
public import TuranConvex.ManuscriptBoasKacActualCarrierAdmissible
public import TuranConvex.ManuscriptPwsEntireCarrierInverseBallSupport

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_boas_kac_compact_density_actual_inverse_support
    {d : ℕ} (g : ℝ → ℂ) (W : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Icc (-1 : ℝ) 1)))
    (hW : Function.Even W)
    (hF : ∀ r : ℝ, ‖∫ x, g x * Complex.exp (((-(x : ℂ)) * Complex.I) * (r : ℂ))
      ∂(volume.restrict (Icc (-1 : ℝ) 1))‖ ^ 2 = W r)
    (hWeight : IntegrableOn (fun r : ℝ => r^d • W r) (Ioi 0)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let fE := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier (d+1) g)
    let fO := fun k => manuscript_pws_carrier_real_trace (manuscript_boas_kac_odd_radial_carrier (d+1) g k)
    let Ω := (volume : Measure E).restrict {x | 1 < ‖x‖}
    let U := (manuscript_literalFourier_actual_Lp2_equiv (d+1)).symm
    ∃ (hE : MemLp fE 2 volume) (hO : ∀ k, MemLp (fO k) 2 volume),
      U (hE.toLp fE) =ᵐ[Ω] (fun _ => 0) ∧
      ∀ k, U ((hO k).toLp (fO k)) =ᵐ[Ω] (fun _ => 0) :=
  let h := manuscript_boas_kac_actual_radial_carriers_admissible g W hg hW hF hWeight
  let he := h.1
  let ho := h.2
  let Ce := Classical.choose he.2.2
  let Ge := Classical.choose_spec he.2.2
  ⟨he.2.1, fun k => (ho k).2.1,
    manuscript_pws_entire_carrier_inverse_ae_zero_outside_unit_ball
      (manuscript_boas_kac_even_radial_carrier (d+1) g) he.1 he.2.1 (C := Ce) Ge.1 Ge.2,
    fun k =>
      let K := ho k
      let Co := Classical.choose K.2.2
      let Go := Classical.choose_spec K.2.2
      manuscript_pws_entire_carrier_inverse_ae_zero_outside_unit_ball
        (manuscript_boas_kac_odd_radial_carrier (d+1) g k) K.1 K.2.1 (C := Co) Go.1 Go.2⟩

end TuranConvex
