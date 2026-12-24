module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.ManuscriptScalarNegativeFourierConjReflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Metric Set

namespace TuranConvex

@[expose] public noncomputable def manuscriptLineEvenFactor (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((((manuscript_scalar_negative_fourier g t + manuscript_scalar_negative_fourier g (-t))/2).re : ℝ) : ℂ)

@[expose] public noncomputable def manuscriptLineActualResidual
    (g A ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  A t - (manuscriptLineEvenFactor g t)^2 + (manuscriptLineEvenFactor g t - ψ t)^2

@[expose] public noncomputable def manuscriptLineActualEta (d : ℕ) (b : ℝ) (R : ℝ → ℂ) : ℝ :=
  (b*((2*Real.pi)^(d+1))⁻¹) * (((↑(d+1) : ℝ)*b) * ∫ t in Ioi (0 : ℝ), t^d*‖R t‖)

public structure ManuscriptRealRadialLineRep (d : ℕ) (b : ℝ) (w : ℝ → ℂ) where
  carrier : EuclideanSpace ℝ (Fin (d+1)) → ℂ
  integrable : Integrable carrier
  memLpTwo : MemLp carrier 2 volume
  supported : tsupport carrier ⊆ closedBall 0 1
  realValued : ∀ x, (carrier x).im = 0
  rotations : ∀ L : EuclideanSpace ℝ (Fin (d+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d+1)),
    (carrier ∘ L) =ᵐ[volume] carrier
  normalized : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier carrier ξ = (b : ℂ) * w ‖ξ‖

public structure ManuscriptRadialLineRep (d : ℕ) (b : ℝ) (w : ℝ → ℂ) where
  carrier : EuclideanSpace ℝ (Fin (d+1)) → ℂ
  integrable : Integrable carrier
  memLpTwo : MemLp carrier 2 volume
  supported : tsupport carrier ⊆ closedBall 0 1
  rotations : ∀ L : EuclideanSpace ℝ (Fin (d+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d+1)),
    (carrier ∘ L) =ᵐ[volume] carrier
  normalized : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier carrier ξ = (b : ℂ) * w ‖ξ‖

public structure ManuscriptLeftSpectralWitness (d N : ℕ) (b KJet Γ : ℝ) (A ψ v : ℝ → ℂ) where
  factor : ℝ → ℂ
  massOne : (∫ s : ℝ, factor s) = 1
  factors : ∀ t : ℝ, A t =
    ((‖∫ s : ℝ, factor s * Complex.exp ((-(s*t) : ℝ)*Complex.I)‖^2 : ℝ) : ℂ)
  representative : ManuscriptRealRadialLineRep d b (manuscriptLineEvenFactor factor)
  gammaBound : Γ ≤ Real.sqrt (manuscriptLineActualEta d b (manuscriptLineActualResidual factor A ψ)) +
    KJet * manuscriptLineActualEta d b (manuscriptLineActualResidual factor A ψ)
  matched : ∀ n ≤ N,
    ‖iteratedDeriv n (fun t => manuscriptLineEvenFactor factor t - ψ t) 0 - iteratedDeriv n v 0‖ ≤
      KJet * manuscriptLineActualEta d b (manuscriptLineActualResidual factor A ψ)
  weighted : Integrable (fun t : ℝ => |t|^d * ‖manuscriptLineActualResidual factor A ψ t‖)

public structure ManuscriptRightSpectralWitness (d : ℕ) (b : ℝ) (ψ v : ℝ → ℂ) where
  psiRep : ManuscriptRealRadialLineRep d b ψ
  vRep : ManuscriptRadialLineRep d b v
  psiZero : ψ 0 = 1
  vZero : v 0 = 0
  psiReal : ∀ t, (ψ t).im = 0
  psiEven : Function.Even ψ
  vEven : Function.Even v

end TuranConvex
