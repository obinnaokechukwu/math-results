module
public import TuranConvex.ManuscriptActualGoodLineSameFactorResidualJetInputs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import TuranConvex.ManuscriptSameFactorGammaMatchedPointwise
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_good_line_same_factor_Gamma_and_matched_Taylor_error_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) (N : ℕ) :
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
    (∀ (θ : sphere (0 : E) 1) (n : ℕ), n ≤ N →
      iteratedDeriv n (fun t : ℝ => Vhat ((t / h θ) • (θ : E))) 0 =
        iteratedDeriv n (fun t : ℝ =>
          (F ((t / h θ) • (θ : E)) - (Θ ((t / h θ) • (θ : E)))^2) /
            (2 * Θ ((t / h θ) • (θ : E)))) 0) →
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      ∃ g : ℝ → ℂ, Function.support g ⊆ Icc (-1) 1 ∧ Integrable g ∧ MemLp g 2 volume ∧
        (∫ s : ℝ, g s) = 1 ∧
        (∀ t : ℝ, F ((t/h θ) • (θ : E)) =
          ((‖∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 : ℝ) : ℂ)) ∧
        let c := manuscript_scalar_negative_fourier g
        let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
        let ψ := fun t : ℝ => Θ ((t/h θ) • (θ : E))
        let R := fun t : ℝ => F ((t/h θ) • (θ : E)) - (a t)^2 + (a t - ψ t)^2
        let κ := ((2*Real.pi)^(d+1))⁻¹
        let η := (b*κ) * (((↑(d+1) : ℝ)*b) * ∫ t in Ioi (0 : ℝ), t^d * ‖R t‖)
        let u := fun t : ℝ => a t - ψ t
        let C := (↑(N+1) : ℝ)*2^N + 1
        let χ := fun s => (manuscript_residual_spectral_plateau s : ℂ)
        let k : ℂ := ↑((2*Real.pi)⁻¹)
        let δ := 1 / (4 * (6 * ‖k‖ + 1))
        let Λ := (b*κ) * ((↑(d+1) : ℝ)*b)
        let KJet := ‖(2 : ℂ)⁻¹‖ * ((4+C)^N *
          ((‖k‖ * ∫ s : ℝ, ‖χ s‖) * ((2/δ^d)*(2/Λ))))
        let Z := fun t : ℝ => (F ((t / h θ) • (θ : E)) - (ψ t)^2)/(2*ψ t)
        let Γ := (Finset.range (N+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos N)⟩
          (fun n => ‖iteratedDeriv n Z 0‖)
        Γ ≤ Real.sqrt η + KJet * η ∧
        ∀ n ≤ N,
          ‖iteratedDeriv n u 0 -
            iteratedDeriv n (fun t : ℝ => Vhat ((t / h θ) • (θ : E))) 0‖ ≤ KJet * η := by
  intro E μ ν σ S b Θ h F hF₁ hF₀ hFreal hFnonneg hFe Vhat hMatch
  have H := manuscript_actual_good_line_same_factor_residual_jet_inputs
    K hK hSym hb hh f hf hComp hSupp N hF₁ hF₀ hFreal hFnonneg hFe
  have hB : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
  filter_upwards [H] with θ Hθ
  obtain ⟨g,hgS,hg₁,hg₂,hg0,hgF,⟨hψ0,hψA⟩,⟨huA,huJ⟩,⟨hRe,hRA,hRJ⟩,hvJ⟩ := Hθ
  let c := manuscript_scalar_negative_fourier g
  let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
  let ψ := fun t : ℝ => Θ ((t/h θ) • (θ : E))
  let A := fun t : ℝ => F ((t/h θ) • (θ : E))
  let u := fun t : ℝ => a t - ψ t
  let R := fun t : ℝ => A t - (a t)^2 + (u t)^2
  let Z := fun t : ℝ => (A t - (ψ t)^2) / (2*ψ t)
  let κ := ((2*Real.pi)^(d+1))⁻¹
  let J := ∫ t in Ioi (0 : ℝ), t^d * ‖R t‖
  let η := (b*κ) * (((↑(d+1) : ℝ)*b) * J)
  let Λ := (b*κ) * ((↑(d+1) : ℝ)*b)
  let C := (↑(N+1) : ℝ)*2^N + 1
  let χ := fun s => (manuscript_residual_spectral_plateau s : ℂ)
  let k : ℂ := ↑((2*Real.pi)⁻¹)
  let δ := 1 / (4 * (6 * ‖k‖ + 1))
  let W := ∫ t : ℝ, |t|^d * ‖R t‖
  let M := (‖k‖ * ∫ s : ℝ, ‖χ s‖) * ((2/δ^d)*W)
  let KJet := ‖(2 : ℂ)⁻¹‖ * ((4+C)^N *
    ((‖k‖ * ∫ s : ℝ, ‖χ s‖) * ((2/δ^d)*(2/Λ))))
  let w := fun t : ℝ => Vhat ((t / h θ) • (θ : E))
  let Γ := (Finset.range (N+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n => ‖iteratedDeriv n Z 0‖)
  have hNC := manuscript_even_residual_jet_mass_normalization
    d N b hB (‖k‖ * ∫ s : ℝ, ‖χ s‖) δ R hRe
  have hC : 1 ≤ C := hNC.1
  have hMass : ‖(2 : ℂ)⁻¹‖ * ((4+C)^N*M) = KJet*η := hNC.2
  have hBoth := manuscript_pointwise_same_factor_Gamma_and_matched_jets
    A a ψ w N η M C hC hψA hψ0 huA hRA huJ hRJ hvJ (fun n hn => hMatch θ n hn)
  change Γ ≤ Real.sqrt η + ‖(2 : ℂ)⁻¹‖ * ((4+C)^N*M) ∧
    ∀ n ≤ N, ‖iteratedDeriv n u 0-iteratedDeriv n w 0‖ ≤ ‖(2 : ℂ)⁻¹‖ * ((4+C)^N*M) at hBoth
  rw [hMass] at hBoth
  exact ⟨g,hgS,hg₁,hg₂,hg0,hgF,hBoth⟩

end TuranConvex
