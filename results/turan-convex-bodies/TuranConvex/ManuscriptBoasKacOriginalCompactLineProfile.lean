module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.ManuscriptBoasKacOriginalBodyStripAndProfileDomain
import TuranConvex.ManuscriptBoasKacCompactProjectedLineContinuity
import TuranConvex.ManuscriptBoasKacDirectionalProjectionFubini
import TuranConvex.ManuscriptBoasKacProjectionJacobian

open MeasureTheory Set
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_body_line_projection_compact
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ y ∈ K, -y ∈ K)
    (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (hh : 0 < sSup ((fun y => inner ℝ e y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) :
    let h := sSup ((fun y => inner ℝ e y) '' K)
    ∃ B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))),
      MeasurePreserving B volume volume ∧
      (∀ p : ℝ × (Fin d → ℝ), inner ℝ e (B p) = p.1) ∧
      let φ := fun s : ℝ => h • ∫ y : Fin d → ℝ, f (B (h*s,y))
      Continuous φ ∧ HasCompactSupport φ ∧ Integrable φ ∧ MemLp φ 2 volume ∧
      (∀ s : ℝ, 2 ≤ |s| → φ s = 0) ∧
      ∀ t : ℝ, compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e) =
        ∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I) := by
  let h := sSup ((fun y => inner ℝ e y) '' K)
  let E := EuclideanSpace ℝ (Fin (d+1))
  have hBand := manuscript_original_symmetric_body_support_forces_projected_strip K hK hSym e f hSupp
  obtain ⟨B,hB,hB₀,hC,hZ⟩ :=
    manuscript_actual_compact_projected_line_continuous_and_closed_support e he h hh f hf hComp hBand
  let P (r : ℝ) := ∫ y : Fin d → ℝ, f (B (r,y))
  let φ (s : ℝ) := h • P (h*s)
  obtain ⟨hφK,hφ₁,hφ₂⟩ := manuscript_original_continuous_projected_profile_L1_L2 φ hC hZ
  refine ⟨B,hB,hB₀,hC,hφK,hφ₁,hφ₂,hZ,?_⟩
  intro t
  change (∫ x : E, Complex.exp ((-(inner ℝ x ((t/h) • e)) : ℝ) * Complex.I) * f x) =
    ∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I)
  calc
    _ = ∫ x : E, f x * Complex.exp ((-((t/h) * inner ℝ e x) : ℝ) * Complex.I) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        change Complex.exp ((-(inner ℝ x ((t/h) • e)) : ℝ) * Complex.I) * f x =
          f x * Complex.exp ((-((t/h) * inner ℝ e x) : ℝ) * Complex.I)
        rw [real_inner_smul_right, real_inner_comm e x, mul_comm])
    _ = ∫ r : ℝ, P r * Complex.exp ((-((t/h)*r) : ℝ) * Complex.I) :=
      manuscript_actual_directional_phase_fubini e B hB hB₀ f (hf.integrable_of_hasCompactSupport hComp) (t/h)
    _ = ∫ s : ℝ, h • (P (h*s) * Complex.exp ((-(t*s) : ℝ) * Complex.I)) :=
      manuscript_directional_projection_real_jacobian P h t hh
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun s => by
        change h • (P (h*s) * Complex.exp ((-(t*s) : ℝ) * Complex.I)) =
          (h • P (h*s)) * Complex.exp ((-(s*t) : ℝ) * Complex.I)
        rw [← smul_mul_assoc, mul_comm s t])

end TuranConvex
