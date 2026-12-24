module
public import TuranConvex.ManuscriptPwsCarrierRealTrace
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptPwsPhysicalL2FromWeightedRadialLine
import TuranConvex.ManuscriptPwsActualRadialCarrierRealAxis
import TuranConvex.ManuscriptBoasKacParitySquareEnergy

open MeasureTheory Set
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_boas_kac_actual_radial_carriers_memLp2
    {d : ℕ} (hd : 0 < d)
    (F A D : ℂ → ℂ) (W : ℝ → ℝ)
    (hW : Function.Even W) (hF : ∀ r : ℝ, ‖F (r : ℂ)‖^2 = W r)
    (hWeight : IntegrableOn (fun r : ℝ => r^(d-1) • W r) (Ioi 0))
    (hA : ∀ z : ℂ, (2 : ℂ)⁻¹ * (F z + F (-z)) = A (z^2))
    (hD : ∀ z : ℂ, (2 : ℂ)⁻¹ * (F z - F (-z)) = z * D (z^2))
    (hEntireA : AnalyticOnNhd ℂ (fun z : Fin d → ℂ => A (∑ j, (z j)^2)) univ)
    (hEntireD : ∀ k : Fin d,
      AnalyticOnNhd ℂ (fun z : Fin d → ℂ => z k * D (∑ j, (z j)^2)) univ) :
    MemLp (manuscript_pws_carrier_real_trace (fun z : Fin d → ℂ => A (∑ j, (z j)^2))) 2 volume ∧
    ∀ k : Fin d, MemLp (manuscript_pws_carrier_real_trace
      (fun z : Fin d → ℂ => z k * D (∑ j, (z j)^2))) 2 volume := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  have hw : IntegrableOn (fun r : ℝ => r^(Module.finrank ℝ E-1) • W r) (Ioi 0) := by
    simpa [E] using hWeight
  have hdEnergy := manuscript_boas_kac_even_odd_line_square_dominance F W hF hW
  constructor
  · refine manuscript_physical_MemLp2_of_weighted_radial_square_dominator μ _
      (manuscript_pws_carrier_real_trace_continuous _ hEntireA) W hw ?_
    intro x
    change ‖A (∑ j : Fin d, (x j : ℂ)^2)‖^2 ≤ W ‖x‖
    rw [manuscript_even_factor_on_real_carrier _ A hA x]
    exact (hdEnergy ‖x‖).1
  · intro k
    refine manuscript_physical_MemLp2_of_weighted_radial_square_dominator μ _
      (manuscript_pws_carrier_real_trace_continuous _ (hEntireD k)) W hw ?_
    intro x
    have hk := manuscript_odd_coordinate_factor_norm_on_real_carrier _ D hD k x
    unfold manuscript_pws_carrier_real_trace
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hk).trans (hdEnergy ‖x‖).2

end TuranConvex
