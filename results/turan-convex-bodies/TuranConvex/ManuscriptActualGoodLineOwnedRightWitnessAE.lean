module
public import TuranConvex.ManuscriptOwnedSpectralWitness
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TuranConvex.ManuscriptActualGoodLineIndicatorAndVRepresentativesAE

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_good_line_owned_right_witness_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (V : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hVE : Function.Even V)
    (hVS : tsupport V ⊆ ball 0 (1/2))
    (hVI : Integrable V) (hV₂ : MemLp (fun x => (V x : ℂ)) 2 volume)
    (hV0 : (∫ x, V x) = 0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := closedBall (0 : E) 1
    let b := μ.real S
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let Vhat := compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      let ψ := fun t : ℝ => Θ ((t / h θ) • (θ : E))
      let v := fun t : ℝ => Vhat ((t / h θ) • (θ : E))
      Nonempty (ManuscriptRightSpectralWitness d b ψ v) := by
  intro E μ ν σ S b Θ h Vhat
  have H := manuscript_actual_good_line_indicator_and_V_representatives_ae
    K hK hSym hHalf hb hh V hVE hVS hVI hV₂ hV0
  filter_upwards [H] with θ Hθ
  obtain ⟨hψ0,hv0,hψR,hψE,hvE,Uψ,Uv,hUψS,hUvS,hUψ₁,hUv₁,hUψ₂,hUv₂,hUψR,
    hUψL,hUvL,hUψF,hUvF⟩ := Hθ
  exact ⟨{
    psiRep := ⟨Uψ,hUψ₁,hUψ₂,hUψS,hUψR,hUψL,hUψF⟩
    vRep := ⟨Uv,hUv₁,hUv₂,hUvS,hUvL,hUvF⟩
    psiZero := hψ0
    vZero := hv0
    psiReal := hψR
    psiEven := hψE
    vEven := hvE }⟩

end TuranConvex
