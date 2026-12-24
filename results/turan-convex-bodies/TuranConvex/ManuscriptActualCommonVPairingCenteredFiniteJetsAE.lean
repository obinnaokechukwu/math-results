module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TuranConvex.ManuscriptActualNormalizedRadialPolynomialPairingFiniteJets
import TuranConvex.ManuscriptActualCommonVProfileRadialBallRepresentativeAE
import TuranConvex.ManuscriptActualRealEvenFourierTrace

open MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate

namespace TuranConvex

/-- The literal radial spectral pairing for the actual common test function is,
almost everywhere, the same signed finite jet expression with the constant unit
ball coefficient removed. The radial representative is proved from the body,
not passed to the statement, and mean zero removes exactly its zeroth jet. -/
public theorem manuscript_actual_common_V_pairing_centered_finite_jets_ae
    {d : ℕ} (r : ℕ) (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ K)
    (hPos : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (V : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hVE : Function.Even V)
    (hVS : tsupport V ⊆ ball 0 (1/2)) (hVI : Integrable V)
    (hV₂ : MemLp (fun x => (V x : ℂ)) 2 volume) (hV0 : (∫ x, V x) = 0)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let c := fun j : Fin (r+1) =>
      ∫ y : sphere (0 : E) 1, (inner ℝ (e : E) (y : E))^(2*j.val) ∂σ
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let v := fun (θ : sphere (0 : E) 1) (t : ℝ) => F ((t / h θ) • (θ : E))
    let P := fun (θ : sphere (0 : E) 1) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) r (q θ))
        (t • (e : E))
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      (b * ((2 * Real.pi)^(d+1))⁻¹) * (∫ ξ : E, (v θ ‖ξ‖ * conj (P θ ‖ξ‖)).re ∂μ) =
        ∑ j : Fin (r+1), ((q θ j - if j = 0 then 1 else 0) / c j) *
          ((-1 : ℝ)^j.val * (iteratedDeriv (2*j.val) (v θ) 0).re) := by
  intro E μ b σ c F h v P
  have hRep := manuscript_actual_common_V_profile_radial_ball_representative_ae
    K hK hSym hHalf hPos V hVE hVS hVI hV₂
  obtain ⟨hEven,_,hOrigin⟩ := manuscript_actual_real_even_Fourier_trace V hVE
  change Function.Even F at hEven
  change F 0 = ((∫ x, V x : ℝ) : ℂ) at hOrigin
  rw [hV0,Complex.ofReal_zero] at hOrigin
  filter_upwards [hRep] with θ hθ
  obtain ⟨U,hUS,hUI,hU₂,_,hUR,hUF⟩ := hθ
  have hvE : Function.Even (v θ) := by
    intro t
    change F (((-t)/h θ) • (θ : E)) = F ((t/h θ) • (θ : E))
    rw [neg_div,neg_smul]
    exact hEven _
  have hv0 : v θ 0 = 0 := by
    change F (((0 : ℝ)/h θ) • (θ : E)) = 0
    rw [zero_div,zero_smul,hOrigin]
  have hFin := manuscript_actual_normalized_radial_polynomial_pairing_finite_jets
    (d+1) r (Nat.succ_pos d) (q θ) U hUI hU₂ hUS hUR e (v θ) hvE hUF
  change (b * ((2 * Real.pi)^(d+1))⁻¹) * (∫ ξ : E, (v θ ‖ξ‖ * conj (P θ ‖ξ‖)).re ∂μ) =
    ∑ j : Fin (r+1), (q θ j / c j) *
      ((-1 : ℝ)^j.val * (iteratedDeriv (2*j.val) (v θ) 0).re) at hFin
  rw [hFin]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · subst j
    have hz : (iteratedDeriv (2*(0 : Fin (r+1)).val) (v θ) 0).re = 0 := by
      change (iteratedDeriv 0 (v θ) 0).re = 0
      rw [iteratedDeriv_zero,hv0,Complex.zero_re]
    simp only [hz,mul_zero]
  · rw [ite_eq_right hj,sub_zero]

end TuranConvex
