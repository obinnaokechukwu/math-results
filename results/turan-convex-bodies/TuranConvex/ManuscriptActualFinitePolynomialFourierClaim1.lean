module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualFinitePolynomialFourierLowFrequency
import TuranConvex.ManuscriptActualFinitePolynomialFourierHighFrequency

open Set Metric MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- Exact Claim 1 for the complete original finite polynomial path:
one common signed interval and a uniform bound at every derivative
order, low and high frequency for the same literal selected θ and
the same actual normalized body profile. The high-frequency form
has integer powers of sqrt(|t|) and gives t^{−(D+1)/2}, D=d+1. -/
public theorem manuscript_actual_finite_polynomial_fourier_claim1
    (d m : ℕ) (hd : 0<d) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∃ δ>0, ∀ j : ℕ, ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ : S, ∀ t : ℝ,
      (|t|≤1 → ‖iteratedDeriv j (fun u => ψ u t θ) s‖≤C) ∧
      (1≤|t| → ‖iteratedDeriv j (fun u => ψ u t θ) s‖≤C/(|t| * (Real.sqrt |t|)^d)) := by
  intro E S μ h K ψ
  obtain ⟨a,ha,hLow⟩ := manuscript_actual_finite_polynomial_fourier_low_frequency d m P he
  obtain ⟨b,hb,hHigh⟩ := manuscript_actual_finite_polynomial_fourier_high_frequency d m hd P he
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro j
  obtain ⟨B,hB,hLower⟩ := hLow j
  obtain ⟨C,_,hUpper⟩ := hHigh j
  refine ⟨max B C,hB.trans (le_max_left _ _),fun s hs θ t => ⟨?_,?_⟩⟩
  · intro ht
    exact ((hLower t ht θ).2 s (hs.trans_le (min_le_left _ _))).trans (le_max_left _ _)
  · intro ht
    exact (hUpper s (hs.trans_le (min_le_right _ _)) θ t ht).trans
      (div_le_div_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)))

end TuranConvex
