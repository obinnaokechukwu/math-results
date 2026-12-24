module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TuranConvex.ManuscriptActualOriginalGoodLineResidualWeightedDomainAE

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_good_line_residual_weighted_domain_ae_export
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hf : Integrable f) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let q := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let A := compareShapeVariation_manuscriptLiteralFourier f
    let Ψ := compareShapeVariation_manuscriptLiteralFourier q
    Integrable A → Function.Even A →
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      ∀ g : ℝ → ℂ, Integrable g →
        let c := manuscript_scalar_negative_fourier g
        let F := fun t => A ((t/h θ) • (θ : E))
        let ψ := fun t => Ψ ((t/h θ) • (θ : E))
        let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
        let R := fun t => F t - (a t)^2 + (a t - ψ t)^2
        (∀ t, F t = ((‖c t‖^2 : ℝ) : ℂ)) →
        Integrable R ∧ Integrable (fun t : ℝ => |t|^d * ‖R t‖) ∧
          ∀ t, ‖a t - ψ t‖^2 ≤ ‖R t‖ := by
  exact manuscript_actual_original_good_line_residual_weighted_domain_ae K hK hSym hb hh f hf

end TuranConvex
