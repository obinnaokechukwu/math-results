module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TuranConvex.ManuscriptActualIndicatorProfileRealBallNormalizedAE
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- Thin public view of the actual indicator radial inverse: all witnesses come
from the proved compact-bandlimit inverse for this same body and direction. -/
public theorem manuscript_actual_indicator_variation_bandlimited
    {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hSym : ∀ x ∈ X, -x ∈ X)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real X)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' X)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let S := sphere (0 : E) 1
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let h := fun θ : S => sSup ((fun y => inner ℝ (θ : E) y) '' X)
    let ψ := fun θ : S => fun t : ℝ => Θ ((t / h θ) • (θ : E))
    ∀ᵐ θ : S ∂σ,
      Function.Even (ψ θ) ∧ ψ θ 0 = 1 ∧
      ∃ U : E → ℂ, Integrable U ∧ MemLp U 2 μ ∧ tsupport U ⊆ B ∧
        (∀ L : E ≃ₗᵢ[ℝ] E, (U ∘ L) =ᵐ[μ] U) ∧
        ∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ = (b : ℂ) * ψ θ ‖ξ‖ := by
  intro E μ ν σ B b S Θ h ψ
  obtain ⟨_,_,h0,hEven,_⟩ :=
    manuscript_actual_normalized_indicator_volume_phase_and_symmetry X hX hSym hb
  have H := manuscript_actual_indicator_profile_real_ball_normalized_ae X hX hSym hb hh
  filter_upwards [H] with θ hθ
  obtain ⟨U,hSup,hU₁,hU₂,_,hRot,_,hF⟩ := hθ
  refine ⟨?_,?_,U,hU₁,hU₂,hSup,hRot,hF⟩
  · intro t
    change Θ (((-t) / h θ) • (θ : E)) = Θ ((t / h θ) • (θ : E))
    rw [neg_div,neg_smul]
    exact hEven _
  · change Θ (((0 : ℝ) / h θ) • (θ : E)) = 1
    rw [zero_div,zero_smul]
    exact h0

end TuranConvex
