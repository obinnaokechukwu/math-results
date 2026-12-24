module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.ManuscriptBoasKacActualCompactProfileRadialInverseSupported
import TuranConvex.ManuscriptBoasKacOriginalFactorInput

open MeasureTheory Set
open scoped BigOperators ComplexConjugate Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_good_line_radial_inverse_supported
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ y ∈ K, -y ∈ K)
    (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (hbar : 0 < sSup ((fun y => inner ℝ e y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K)
    (hF0 : compareShapeVariation_manuscriptLiteralFourier f 0 = 1) :
    let h := sSup ((fun y => inner ℝ e y) '' K)
    let F := fun t : ℝ => compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e)
    let W := fun t : ℝ => (F t).re
    (∀ t, (F t).im = 0) → (∀ t, 0 ≤ W t) → Function.Even W →
      IntegrableOn (fun t : ℝ => t^d * W t) (Ioi 0) →
    ∃ g : ℝ → ℂ, Function.support g ⊆ Icc (-1) 1 ∧ Integrable g ∧ MemLp g 2 volume ∧
      (∫ s : ℝ, g s) = 1 ∧
      (∀ t : ℝ, F t =
        ((‖∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 : ℝ) : ℂ)) ∧
      let E := EuclideanSpace ℝ (Fin (d+1))
      let fE := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier (d+1) g)
      let fO := fun k => manuscript_pws_carrier_real_trace (manuscript_boas_kac_odd_radial_carrier (d+1) g k)
      let Ω := (volume : Measure E).restrict {x | 1 < ‖x‖}
      let U := (manuscript_literalFourier_actual_Lp2_equiv (d+1)).symm
      ∃ (hE : MemLp fE 2 volume) (hO : ∀ k, MemLp (fO k) 2 volume),
        U (hE.toLp fE) =ᵐ[Ω] (fun _ => 0) ∧
        ∀ k, U ((hO k).toLp (fO k)) =ᵐ[Ω] (fun _ => 0) := by
  intro h F W hIm hNon hEven hWeight
  obtain ⟨hEq,hWC,hW0,B,hφC,hZ,hHerm,hFourier,hPD⟩ :=
    manuscript_boaskac_actual_original_good_line_factor_input
      K hK hSym e he hbar f hf hComp hSupp hF0 hIm hNon hEven hWeight
  let φ (s : ℝ) := h • ∫ y : Fin d → ℝ, f (B (h*s,y))
  have hw : IntegrableOn (fun r : ℝ => r^d • W r) (Ioi 0) := by
    simpa only [smul_eq_mul] using hWeight
  obtain ⟨g,hG,hG₁,hG₂,hc0,hFactor,hSupport⟩ :=
    manuscript_boaskac_compact_profile_actual_radial_inverse_supported
      φ W hφC hWC hW0 hZ hHerm hPD hFourier hEven hw
  exact ⟨g,hG,hG₁,hG₂,hc0,
    fun t => (hEq t).symm.trans (congrArg Complex.ofReal (hFactor t).symm), hSupport⟩

end TuranConvex
