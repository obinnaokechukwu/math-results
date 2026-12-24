module
public import TuranConvex.ManuscriptActualEvenCompactL1ProfileRadialInverseSupport
public import TuranConvex.ManuscriptActualNormalizedIndicatorPolarLineEnergyAE
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass
import TuranConvex.ManuscriptActualCompactUnitLineProjection
import TuranConvex.ManuscriptActualEvenSymmetrizationCompactUnitLine

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_indicator_profile_radial_inverse_supported_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      ∃ A : (Fin (d+1) → ℂ) → ℂ,
        let T := manuscript_pws_carrier_real_trace A
        (∀ x : E, T x = Θ ((‖x‖ / h θ) • (θ : E))) ∧
        ∃ hT : MemLp T 2 μ,
          (manuscript_literalFourier_actual_Lp2_equiv (d+1)).symm (hT.toLp T) =ᵐ[
            μ.restrict {x | 1 < ‖x‖}] (fun _ => 0) := by
  intro E μ ν σ Θ h
  let f : E → ℂ := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
  obtain ⟨hf,hSupp,_,hΘeven,_⟩ :=
    manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hb
  have hW := manuscript_actual_normalized_indicator_polar_line_L2_ae K hK hh
  filter_upwards [hW] with θ hEnergy
  let Ψ (t : ℝ) := Θ ((t / h θ) • (θ : E))
  have hΨeven : Function.Even Ψ := by
    intro t
    change Θ (((-t) / h θ) • (θ : E)) = Θ ((t / h θ) • (θ : E))
    rw [neg_div, neg_smul]
    exact hΘeven _
  have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  obtain ⟨B,_,_,hφ,hφS,hφF⟩ :=
    manuscript_actual_compact_unit_line_projection_before_even_symmetrization
      K hK hSym (θ : E) hθ (hh θ) f hf hSupp
  let φ := fun s : ℝ => h θ • ∫ y : Fin d → ℝ, f (B (h θ*s,y))
  obtain ⟨hEven,hρ,hρS,hρF⟩ :=
    manuscript_actual_even_symmetrization_compact_unit_line φ hφ hφS Ψ hΨeven hφF
  have hw : IntegrableOn (fun t : ℝ => t^d * ‖Ψ t‖^2) (Ioi 0) := by
    refine IntegrableOn.congr_fun hEnergy ?_ measurableSet_Ioi
    intro t _
    change t^d * ‖Θ (((h θ)⁻¹*t) • (θ : E))‖^2 =
      t^d * ‖Θ ((t/h θ) • (θ : E))‖^2
    rw [div_eq_mul_inv, mul_comm t (h θ)⁻¹]
  obtain ⟨hEq,hT,hZero⟩ := manuscript_actual_even_compact_L1_profile_radial_inverse_support
    (d := d) (fun s : ℝ => (2 : ℂ)⁻¹ * (φ s + φ (-s))) hρ hEven hρS Ψ hρF hw
  exact ⟨_,hEq,hT,hZero⟩

end TuranConvex
