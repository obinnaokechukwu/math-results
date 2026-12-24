module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.LiteralFourierManuscriptBallPolynomial
import TuranConvex.ManuscriptActualComparisonSupportBounds
import TuranConvex.ManuscriptActualIndicatorVariationBandlimited
import TuranConvex.ManuscriptActualNormalizedRadialPolynomialPairingFiniteJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TuranConvex

/-- Exact degree-zero pairing with the distinguished unit-ball profile.
The projected indicator profile is the same body's literal normalized Fourier
restriction, and the measure is the original normalized sphere law. -/
public theorem manuscript_actual_indicator_variation_cross_one_ae
    {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hSym : ∀ x ∈ X, -x ∈ X)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun θ : S => sSup ((fun y => inner ℝ (θ : E) y) '' X)
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let ψ := fun (θ : S) (t : ℝ) => Θ ((t/h θ) • (θ : E))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ => (1 : ℂ))) (t • (e : E))
    let κ := b * ((2 * Real.pi)^(d+1))⁻¹
    ∀ᵐ θ : S ∂σ, κ * (∫ ξ : E, (ψ θ ‖ξ‖ * conj (Φ ‖ξ‖)).re ∂μ) = 1 := by
  intro E μ B b ν σ S e h Θ ψ Φ κ
  have hXvol : 0 < μ.real X := ENNReal.toReal_pos
    ((measure_closedBall_pos μ (0 : E) (by norm_num : (0 : ℝ) < 1/2)).trans_le
      (measure_mono hHalf)).ne' hX.measure_lt_top.ne
  have hPos (θ : S) : 0 < h θ :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le
      ((manuscript_actual_comparison_support_bounds X hX hHalf hTop).2 θ).1
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have hσ1 : σ univ = 1 := by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]
  let q : Fin 1 → ℝ := fun _ => 1
  let P := fun t : ℝ => Complex.ofReal b⁻¹ *
    compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) 0 q)
      (t • (e : E))
  have hD : manuscriptBallPolynomialDensity (d+1) 0 q = B.indicator (fun _ : E => (1 : ℂ)) := by
    funext x
    change B.indicator (fun y => Complex.ofReal (manuscriptBallPolynomial q y)) x =
      B.indicator (fun _ : E => (1 : ℂ)) x
    apply congrArg (fun a : E → ℂ => B.indicator a x)
    funext y
    simp [manuscriptBallPolynomial,q]
  have hP (t : ℝ) : P t = Φ t := by
    change Complex.ofReal b⁻¹ *
        compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) 0 q)
          (t • (e : E)) = Φ t
    rw [hD]
  let c := fun j : ℕ => ∫ θ : S, (inner ℝ (e : E) (θ : E))^(2*j) ∂σ
  have hc : c 0 = 1 := by
    calc
      c 0 = ∫ _ : S, (1 : ℝ) ∂σ := by
        apply integral_congr_ae
        exact ae_of_all σ fun θ => by
          change (inner ℝ (e : E) (θ : E))^(2*0) = (1 : ℝ)
          simp only [Nat.mul_zero,pow_zero]
      _ = σ.real univ • (1 : ℝ) := MeasureTheory.integral_const (μ := σ) (1 : ℝ)
      _ = 1 := by rw [measureReal_def,hσ1,ENNReal.toReal_one,one_smul]
  have H := manuscript_actual_indicator_variation_bandlimited X hX hSym hXvol hPos
  filter_upwards [H] with θ hθ
  obtain ⟨hE,h0,U,hUI,hU₂,hUclosed,hRot,hFourier⟩ := hθ
  have hpair := manuscript_actual_normalized_radial_polynomial_pairing_finite_jets
    (d+1) 0 (Nat.succ_pos d) q U hUI hU₂ hUclosed hRot e (ψ θ) hE hFourier
  change κ * (∫ ξ : E, (ψ θ ‖ξ‖ * conj (P ‖ξ‖)).re ∂μ) =
    ∑ j : Fin 1, (q j / c j.val) *
        ((-1 : ℝ)^j.val * (iteratedDeriv (2*j.val) (ψ θ) 0).re) at hpair
  have hRight : (∑ j : Fin 1, (q j / c j.val) *
      ((-1 : ℝ)^j.val * (iteratedDeriv (2*j.val) (ψ θ) 0).re)) = 1 := by
    rw [Fin.sum_univ_one]
    change (1 / c 0) * ((-1 : ℝ)^0 * (iteratedDeriv 0 (ψ θ) 0).re) = 1
    have hz : ψ θ 0 = (1 : ℂ) := h0
    have hJet : (iteratedDeriv 0 (ψ θ) 0).re = 1 := by
      rw [iteratedDeriv_zero,hz,Complex.one_re]
    rw [hc,hJet]
    norm_num
  change κ * (∫ ξ : E, (ψ θ ‖ξ‖ * conj (Φ ‖ξ‖)).re ∂μ) = 1
  simpa only [hP] using hpair.trans hRight

end TuranConvex
