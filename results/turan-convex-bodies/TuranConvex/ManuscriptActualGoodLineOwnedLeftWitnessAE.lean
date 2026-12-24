module
public import TuranConvex.ManuscriptOwnedSpectralWitness
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Data.Finset.Lattice.Fold
public import TuranConvex.ManuscriptResidualSpectralPlateau
import TuranConvex.ManuscriptActualGoodLineSameFactorLeftRepresentativeAE

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate BigOperators

namespace TuranConvex

public theorem manuscript_actual_good_line_owned_left_witness_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) (r : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := closedBall (0 : E) 1
    let b := μ.real S
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let F := compareShapeVariation_manuscriptLiteralFourier f
    Integrable F μ → F 0 = 1 → (∀ x, (F x).im = 0) → (∀ x, 0 ≤ (F x).re) → Function.Even F →
    ∀ Vhat : E → ℂ,
    (∀ (θ : sphere (0 : E) 1) (n : ℕ), n ≤ 2*r →
      iteratedDeriv n (fun t : ℝ => Vhat ((t / h θ) • (θ : E))) 0 =
        iteratedDeriv n (fun t : ℝ =>
          (F ((t / h θ) • (θ : E)) - (Θ ((t / h θ) • (θ : E)))^2) /
            (2 * Θ ((t / h θ) • (θ : E)))) 0) →
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      let A := fun t : ℝ => F ((t/h θ) • (θ : E))
      let ψ := fun t : ℝ => Θ ((t/h θ) • (θ : E))
      let v := fun t : ℝ => Vhat ((t / h θ) • (θ : E))
      let κ := ((2*Real.pi)^(d+1))⁻¹
      let C := (↑(2*r+1) : ℝ)*2^(2*r) + 1
      let χ := fun s => (manuscript_residual_spectral_plateau s : ℂ)
      let k : ℂ := ↑((2*Real.pi)⁻¹)
      let δ := 1 / (4 * (6 * ‖k‖ + 1))
      let Λ := (b*κ) * ((↑(d+1) : ℝ)*b)
      let KJet := ‖(2 : ℂ)⁻¹‖ * ((4+C)^(2*r) *
        ((‖k‖ * ∫ s : ℝ, ‖χ s‖) * ((2/δ^d)*(2/Λ))))
      let Zθ := fun t : ℝ => (F ((t / h θ) • (θ : E))-(ψ t)^2)/(2*ψ t)
      let Γ := (Finset.range (2*r+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos (2*r))⟩
        (fun n => ‖iteratedDeriv n Zθ 0‖)
      Nonempty (ManuscriptLeftSpectralWitness d (2*r) b KJet Γ A ψ v) := by
  intro E μ ν σ S b Θ h F hF₁ hF₀ hFreal hFnonneg hFe Vhat hMatch
  have H := manuscript_actual_good_line_same_factor_left_representative_ae
    K hK hSym hb hh f hf hComp hSupp r hF₁ hF₀ hFreal hFnonneg hFe Vhat hMatch
  filter_upwards [H] with θ Hθ
  obtain ⟨g,_hgS,_hg₁,_hg₂,hg0,hgF,hGamma,hJets,hRLine,Ua,hUa₁,hUa₂,hUaS,hUaR,hUaL,hUaF⟩ := Hθ
  exact ⟨{
    factor := g
    massOne := hg0
    factors := hgF
    representative := ⟨Ua,hUa₁,hUa₂,hUaS,hUaR,hUaL,hUaF⟩
    gammaBound := hGamma
    matched := hJets
    weighted := hRLine }⟩

end TuranConvex
