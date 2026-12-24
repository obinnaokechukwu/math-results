module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.Algebra.Order.Archimedean
public import TuranConvex.ManuscriptBoasKacRestrictedFourierCoordinate
import TuranConvex.ManuscriptBoasKacCountableCoordinateModulusLimit
import TuranConvex.ManuscriptBoasKacRestrictedFourierZeroExtension
import TuranConvex.ManuscriptLpTwoParallelogram

open MeasureTheory Set Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_boaskac_actual_restricted_fourier_sequence_limit_factor
    (p : ℕ → Lp ℂ 2 manuscript_boaskac_line_measure)
    (R : ℝ) (hR : ∀ n, ‖p n‖ ≤ R) (W : ℝ → ℝ) (hWC : Continuous W)
    (hApprox : ∀ t : ℝ,
      Tendsto (fun n => ‖∫ s : ℝ, p n s * Complex.exp ((-(s*t) : ℝ) * Complex.I)
        ∂manuscript_boaskac_line_measure‖^2) atTop (𝓝 (W t))) :
    ∃ g : ℝ → ℂ, Function.support g ⊆ Icc (-1) 1 ∧ Integrable g ∧ MemLp g 2 volume ∧
      ∀ t : ℝ, ‖∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 = W t := by
  classical
  have H (r : ℚ) := manuscript_boaskac_literal_restricted_fourier_is_continuous_real_linear (r : ℝ)
  choose L hL using H
  have HL (r : ℚ) : Tendsto (fun n => ‖L r (p n)‖^2) atTop (𝓝 (W (r : ℝ))) :=
    (hApprox (r : ℝ)).congr (fun n => congrArg (fun z : ℂ => ‖z‖^2) (hL r (p n)).symm)
  obtain ⟨x,hx⟩ := manuscript_boaskac_countable_fourier_modulus_limit_from_bounded_vectors
    p manuscript_complex_Lp2_parallelogram R hR L (fun r => W (r : ℝ)) HL
  obtain ⟨g,hSupp,h₁,h₂,hG,hCont⟩ := manuscript_boaskac_extend_restricted_Lp2_by_zero_exact_fourier x
  let C (t : ℝ) : ℂ := ∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)
  have hEq : (fun t : ℝ => ‖C t‖^2) = W := by
    apply (Rat.denseRange_cast : DenseRange (fun r : ℚ => (r : ℝ))).equalizer (hCont.norm.pow 2) hWC
    funext r
    change ‖C (r : ℝ)‖^2 = W (r : ℝ)
    rw [show C (r : ℝ) = L r x from (hG (r : ℝ)).trans (hL r x).symm]
    exact hx r
  exact ⟨g,hSupp,h₁,h₂,congrFun hEq⟩

end TuranConvex
