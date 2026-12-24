module
public import TuranConvex.ManuscriptBoasKacOriginalCompactLineProfile
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass
import TuranConvex.ManuscriptActualCompactUnitLineProjection

open MeasureTheory Set
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_actual_residual_original_physical_projection_densities
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (hh : 0 < sSup ((fun y => inner ℝ e y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let g := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
    let h := sSup ((fun y => inner ℝ e y) '' K)
    ∃ φ ψ : ℝ → ℂ, Integrable φ ∧ Integrable ψ ∧
      Function.support φ ⊆ Icc (-2) 2 ∧ Function.support ψ ⊆ Icc (-1) 1 ∧
      (∀ t, manuscript_scalar_negative_fourier φ t =
        compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e)) ∧
      (∀ t, manuscript_scalar_negative_fourier ψ t =
        compareShapeVariation_manuscriptLiteralFourier g ((t/h) • e)) := by
  intro E μ g h
  obtain ⟨B,_hB,_hB₀,_hC,_hKφ,hI,_hL2,hBand,hF⟩ :=
    manuscript_actual_original_body_line_projection_compact K hK hSym e he hh f hf hComp hSupp
  let φ := fun s : ℝ => h • ∫ y : Fin d → ℝ, f (B (h*s,y))
  have hφS : Function.support φ ⊆ Icc (-2) 2 := by
    intro x hx
    have hx' : |x| < 2 := by
      by_contra hn
      exact (Function.mem_support.mp hx) (hBand x (le_of_not_gt hn))
    exact ⟨(abs_lt.mp hx').1.le,(abs_lt.mp hx').2.le⟩
  have hG := manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hb
  obtain ⟨C,_hC,_hC₀,hJ,hψS,hΨ⟩ :=
    manuscript_actual_compact_unit_line_projection_before_even_symmetrization
      K hK hSym e he hh g hG.1 hG.2.1
  let ψ := fun s : ℝ => h • ∫ y : Fin d → ℝ, g (C (h*s,y))
  exact ⟨φ,ψ,hI,hJ,hφS,hψS,fun t => (hF t).symm,fun t => (hΨ t).symm⟩

end TuranConvex
