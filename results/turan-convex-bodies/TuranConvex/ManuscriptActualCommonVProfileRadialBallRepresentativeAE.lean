module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualRealEvenFourierTrace
import TuranConvex.ManuscriptLiteralFourierMemLpActual
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.ManuscriptActualNormalizedPolarLineEnergyAE
import TuranConvex.ManuscriptActualCompactUnitLineProjection
import TuranConvex.ManuscriptActualEvenSymmetrizationCompactUnitLine
import TuranConvex.ManuscriptActualEvenCompactL1ProfileRadialInverseSupport
import TuranConvex.ManuscriptActualRealRadialProfileInverseBallNormalized

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_common_V_profile_radial_ball_representative_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (V : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hVE : Function.Even V)
    (hVS : tsupport V ⊆ ball 0 (1/2)) (hVI : Integrable V)
    (hV₂ : MemLp (fun x => (V x : ℂ)) 2 volume) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := closedBall (0 : E) 1
    let b := μ.real S
    let Vhat := compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      ∃ U : E → ℂ, tsupport U ⊆ S ∧ Integrable U ∧ MemLp U 2 μ ∧
        (∀ x, (U x).im = 0) ∧
        (∀ L : E ≃ₗᵢ[ℝ] E, (U ∘ L) =ᵐ[μ] U) ∧
        ∀ ξ, compareShapeVariation_manuscriptLiteralFourier U ξ =
          (b : ℂ) * Vhat ((‖ξ‖ / h θ) • (θ : E)) := by
  intro E μ ν σ S b Vhat h
  let D : E → ℂ := fun x => (V x : ℂ)
  have hDI : Integrable D := hVI.ofReal
  have hDS : Function.support D ⊆ K := by
    intro x hx
    have hxV : V x ≠ 0 := fun H => (Function.mem_support.mp hx) (by simp [D,H])
    exact hHalf (ball_subset_closedBall (hVS (subset_tsupport V (Function.mem_support.mpr hxV))))
  obtain ⟨hFE,hFR,_hF0⟩ := manuscript_actual_real_even_Fourier_trace V hVE
  have hMem : MemLp Vhat 2 μ := manuscript_literal_Fourier_memLp_actual D hDI hV₂
  have hW := manuscript_memLp2_actual_normalized_polar_line_energy_ae μ Vhat hMem h hh
  have hDim : Module.finrank ℝ E - 1 = d :=
    (congrArg (fun n : ℕ => n - 1)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1))).trans (Nat.add_sub_cancel d 1)
  filter_upwards [hW] with θ hEnergy
  let ψ (t : ℝ) := Vhat ((t / h θ) • (θ : E))
  have hψE : Function.Even ψ := by
    intro t
    change Vhat (((-t) / h θ) • (θ : E)) = Vhat ((t / h θ) • (θ : E))
    rw [neg_div,neg_smul]
    exact hFE _
  have hψR (t : ℝ) : conj (ψ t) = ψ t := hFR _
  have hψC : Continuous ψ :=
    (compareShapeVariation_literalFourier_continuous_bounded D hDI).1.comp
      ((continuous_id.div_const (h θ)).smul continuous_const)
  have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  obtain ⟨B,_,_,hφ,hφS,hφF⟩ :=
    manuscript_actual_compact_unit_line_projection_before_even_symmetrization
      K hK hSym (θ : E) hθ (hh θ) D hDI hDS
  let φ := fun s : ℝ => h θ • ∫ y : Fin d → ℝ, D (B (h θ*s,y))
  obtain ⟨hEven,hρ,hρS,hρF⟩ :=
    manuscript_actual_even_symmetrization_compact_unit_line φ hφ hφS ψ hψE hφF
  have hw : IntegrableOn (fun t : ℝ => t^d * ‖ψ t‖^2) (Ioi 0) := by
    refine IntegrableOn.congr_fun hEnergy ?_ measurableSet_Ioi
    intro t _
    change t^(Module.finrank ℝ E-1) * ‖Vhat (((h θ)⁻¹*t) • (θ : E))‖^2 =
      t^d * ‖Vhat ((t/h θ) • (θ : E))‖^2
    rw [hDim,div_eq_mul_inv,mul_comm t (h θ)⁻¹]
  obtain ⟨hEq,hT,hZero⟩ := manuscript_actual_even_compact_L1_profile_radial_inverse_support
    (d := d) (fun s : ℝ => (2 : ℂ)⁻¹ * (φ s + φ (-s))) hρ hEven hρS ψ hρF hw
  exact manuscript_actual_real_radial_profile_supported_inverse_ball_normalized ψ hψC hψR
    _ hEq hT hZero

end TuranConvex
