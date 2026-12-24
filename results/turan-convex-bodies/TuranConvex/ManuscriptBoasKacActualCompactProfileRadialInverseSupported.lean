module
public import TuranConvex.ManuscriptBoasKacActualCompactDensityInverseSupport
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Complex.Exponential
import TuranConvex.ManuscriptBoasKacActualHalfSupportFactorExists
import TuranConvex.ManuscriptBoasKacActualHalfSupportRestrictPhase

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace TuranConvex

public theorem manuscript_boaskac_compact_profile_actual_radial_inverse_supported
    {d : ℕ} (φ : ℝ → ℂ) (W : ℝ → ℝ)
    (hφC : Continuous φ) (hWC : Continuous W) (hW0 : W 0 = 1)
    (hZ : ∀ s : ℝ, 2 ≤ |s| → φ s = 0)
    (hHerm : ∀ s : ℝ, φ (-s) = conj (φ s))
    (hPD : ∀ (N : ℕ) (s : Fin N → ℝ) (v : Fin N → ℂ),
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, v i * conj (v j) * φ (s i - s j)).re)
    (hLine : ∀ t : ℝ, (W t : ℂ) = ∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I))
    (hW : Function.Even W) (hWeight : IntegrableOn (fun r : ℝ => r^d • W r) (Ioi 0)) :
    ∃ g : ℝ → ℂ, Function.support g ⊆ Icc (-1) 1 ∧ Integrable g ∧ MemLp g 2 volume ∧
      (∫ s : ℝ, g s) = 1 ∧
      (∀ t : ℝ, ‖∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 = W t) ∧
      let E := EuclideanSpace ℝ (Fin (d+1))
      let fE := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier (d+1) g)
      let fO := fun k => manuscript_pws_carrier_real_trace (manuscript_boas_kac_odd_radial_carrier (d+1) g k)
      let Ω := (volume : Measure E).restrict {x | 1 < ‖x‖}
      let U := (manuscript_literalFourier_actual_Lp2_equiv (d+1)).symm
      ∃ (hE : MemLp fE 2 volume) (hO : ∀ k, MemLp (fO k) 2 volume),
        U (hE.toLp fE) =ᵐ[Ω] (fun _ => 0) ∧
        ∀ k, U ((hO k).toLp (fO k)) =ᵐ[Ω] (fun _ => 0) :=
  let h := manuscript_boaskac_actual_half_support_literal_factor_exists φ W hφC hWC hW0 hZ hHerm hPD hLine
  Exists.elim h fun g hg =>
    let r := manuscript_boaskac_exact_half_support_factor_radial_caller_inputs g W hg.1 hg.2.2.1 hg.2.2.2.2
    ⟨g, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2,
      manuscript_boas_kac_compact_density_actual_inverse_support g W r.1 hW r.2 hWeight⟩

end TuranConvex
