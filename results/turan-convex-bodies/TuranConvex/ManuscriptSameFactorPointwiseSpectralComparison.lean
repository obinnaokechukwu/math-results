module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TuranConvex.ManuscriptLiteralLineRealL2Comparison
import TuranConvex.ManuscriptLiteralLineRealL1Gap
import Mathlib.Tactic.Linarith

open MeasureTheory

namespace TuranConvex

public theorem manuscript_same_factor_pointwise_spectral_comparison
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (F ψ P u R : E → ℝ)
    (hψ : MemLp ψ 2 μ) (hP : MemLp P 2 μ) (hu : MemLp u 2 μ)
    (hR : Integrable R μ) (hRu : ∀ x, (u x)^2 ≤ R x)
    (hF : ∀ x, F x-(ψ x)^2 = 2*ψ x*u x+R x)
    (s : ℝ) (hs : 0 ≤ s)
    (η D K p : ℝ)
    (hMass : s * (∫ x, R x ∂μ) = η)
    (hPair : |s*(∫ x, P x*u x ∂μ)-p| ≤ D*(K*η)) :
    let z := Real.sqrt (s * (∫ x, (ψ x-P x)^2 ∂μ))
    let W := s * (∫ x, (ψ x)^2 ∂μ)
    let G := fun x => |F x-(ψ x)^2|
    0 ≤ η ∧ 2*p + (1-2*D*K)*η - 2*z*Real.sqrt η ≤ s * (∫ x, F x-(ψ x)^2 ∂μ) ∧
      Integrable G μ ∧ s * (∫ x, G x ∂μ) ≤ 2*Real.sqrt W*Real.sqrt η+η := by
  intro z W G
  obtain ⟨hη,hLine⟩ := manuscript_literal_line_real_L2_comparison μ F ψ P u R
    hψ hP hu hR hRu hF s hs
  obtain ⟨hGI,hGap⟩ := manuscript_literal_line_real_L1_gap_from_L2_residual μ F ψ u R
    hψ hu hR hRu hF s hs
  change 0 ≤ s * (∫ x, R x ∂μ) at hη
  change 2*(s*(∫ x, P x*u x ∂μ)) + s*(∫ x, R x ∂μ) -
    2*z*Real.sqrt (s*(∫ x, R x ∂μ)) ≤ s*(∫ x, F x-(ψ x)^2 ∂μ) at hLine
  change s*(∫ x, G x ∂μ) ≤ 2*Real.sqrt W*Real.sqrt (s*(∫ x, R x ∂μ)) +
    s*(∫ x, R x ∂μ) at hGap
  rw [hMass] at hη hLine hGap
  refine ⟨hη,?_,hGI,hGap⟩
  have hlo := (abs_le.mp hPair).1
  nlinarith only [hLine,hlo]

end TuranConvex
