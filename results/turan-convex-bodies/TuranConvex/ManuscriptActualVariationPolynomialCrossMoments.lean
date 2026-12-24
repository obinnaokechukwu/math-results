module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptActualIndicatorVariationBandlimited
import TuranConvex.ManuscriptActualComparisonSupportBounds
import TuranConvex.ManuscriptActualIndicatorProjectedEvenJetMoment
import TuranConvex.ManuscriptActualVariationBaselineEvenJet
import TuranConvex.ManuscriptActualLBaselineSpectralRowsAE
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TuranConvex.ManuscriptActualNormalizedRadialPolynomialPairingFiniteJets
import TuranConvex.ManuscriptBallPolynomialLiteralFourierRadial
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TuranConvex

/-- The actual finite directional contrast against a radial polynomial trace
is a finite sum of the same normalized physical moment differences, as used
in §6 lines 1011–1016. No angular limit or prescribed moment law is assumed. -/
public theorem manuscript_actual_variation_polynomial_cross_moments_ae
    {d : ℕ} (r : ℕ) (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hSym : ∀ x ∈ X, -x ∈ X)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2)
    (q : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let B := closedBall (0 : E) 1
    let b := μ.real B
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
    let P := fun (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e : E))
    let κ := b * ((2 * Real.pi)^(d+1))⁻¹
    let c := fun j : ℕ => ∫ θ : S, (inner ℝ (e : E) (θ : E))^(2*j) ∂σ
    let M := fun (θ : S) (j : ℕ) => (∫ x in X, (inner ℝ (θ : E) x)^(2*j) ∂μ) /
      (μ.real X*(h θ)^(2*j))
    let M₀ := fun (θ : S) (j : ℕ) => ((d+1 : ℝ)/(d+1+(2*j : ℕ) : ℝ)) *
      ∫ z : S, (inner ℝ (θ : E) (z : E))^(2*j) ∂σ
    ∀ᵐ θ : S ∂σ,
      κ * (∫ ξ : E, ((ψ θ ‖ξ‖ - Φ ‖ξ‖) * conj (P θ ‖ξ‖)).re ∂μ) =
      ∑ j : Fin (r+1), (q θ j / c j.val)*(M θ j.val - M₀ θ j.val) := by
  intro E μ ν σ B b S e h Θ ψ Φ P κ c M M₀
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hXvol : 0 < μ.real X := ENNReal.toReal_pos
    ((measure_closedBall_pos μ (0 : E) (by norm_num : (0 : ℝ) < 1/2)).trans_le
      (measure_mono hHalf)).ne' hX.measure_lt_top.ne
  have hPos (θ : S) : 0 < h θ :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le
      ((manuscript_actual_comparison_support_bounds X hX hHalf hTop).2 θ).1
  let Q := B.indicator (fun _ : E => (1 : ℂ))
  let G := compareShapeVariation_manuscriptLiteralFourier Q
  have hBtop : μ B ≠ ∞ := (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hQI : Integrable Q := memLp_one_iff_integrable.1
    (memLp_indicator_const 1 measurableSet_closedBall.nullMeasurableSet _ (.inr hBtop))
  have hQ₂ : MemLp Q 2 μ :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _ (.inr hBtop)
  have hQsup : tsupport Q ⊆ B := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    exact (Function.mem_support.mp hx) (indicator_of_notMem hn _)
  have hQR (L : E ≃ₗᵢ[ℝ] E) : (Q ∘ L) =ᵐ[μ] Q := by
    refine ae_of_all μ fun x => ?_
    change B.indicator (fun _ : E => (1 : ℂ)) (L x) = B.indicator (fun _ : E => (1 : ℂ)) x
    have hB (x : E) : L x ∈ B ↔ x ∈ B := by
      change L x ∈ closedBall (0 : E) 1 ↔ x ∈ closedBall (0 : E) 1
      simp only [mem_closedBall_zero_iff,L.norm_map]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem ((hB x).2 hx),indicator_of_mem hx]
    · rw [indicator_of_notMem (fun hz => hx ((hB x).1 hz)),indicator_of_notMem hx]
  have hQ : Q = manuscriptBallPolynomialDensity (d+1) 0 (fun _ => 1) := by
    funext x
    change B.indicator (fun _ : E => (1 : ℂ)) x =
      B.indicator (fun y => Complex.ofReal (manuscriptBallPolynomial (fun _ : Fin 1 => 1) y)) x
    apply congrArg (fun f : E → ℂ => B.indicator f x)
    funext y
    simp [manuscriptBallPolynomial]
  have he : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  have hRad (ξ : E) : G ξ = G (‖ξ‖ • (e : E)) := by
    change compareShapeVariation_manuscriptLiteralFourier Q ξ =
      compareShapeVariation_manuscriptLiteralFourier Q (‖ξ‖ • (e : E))
    rw [hQ]
    exact manuscript_ball_polynomial_literal_Fourier_radial (d+1) 0 (fun _ => 1) (e : E) he ξ
  have hFTQ (ξ : E) : G ξ = (b : ℂ) * Φ ‖ξ‖ := by
    change G ξ = (b : ℂ) * (Complex.ofReal b⁻¹ * G (‖ξ‖ • (e : E)))
    rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hb.ne',Complex.ofReal_one,one_mul]
    exact hRad ξ
  have hEΦ : Function.Even Φ := by
    intro t
    change Complex.ofReal b⁻¹ * G ((-t) • (e : E)) = Complex.ofReal b⁻¹ * G (t • (e : E))
    have hNeg : ‖(-t) • (e : E)‖ = ‖t • (e : E)‖ := by rw [neg_smul,norm_neg]
    have hEq := hRad ((-t) • (e : E))
    rw [hNeg] at hEq
    exact congrArg (Complex.ofReal b⁻¹ * ·) (hEq.trans (hRad (t • (e : E))).symm)
  let V : E → ℝ := 0
  have hVI : Integrable V μ := integrable_zero E ℝ μ
  have hV₂ : MemLp (fun x : E => (V x : ℂ)) 2 μ := by simp [V]
  have hRows := manuscript_actual_L_baseline_spectral_rows_ae r X hX hHalf hTop V hVI hV₂ q
  have hRowsΦ := manuscript_actual_L_baseline_spectral_rows_ae 0 X hX hHalf hTop V hVI hV₂ (fun _ _ => 1)
  let P₀ := fun t : ℝ => Complex.ofReal b⁻¹ *
    compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) 0
      (fun _ => 1)) (t • (e : E))
  have hP₀ (t : ℝ) : P₀ t = Φ t := by
    change Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (manuscriptBallPolynomialDensity (d+1) 0
        (fun _ => 1)) (t • (e : E)) = Complex.ofReal b⁻¹ * G (t • (e : E))
    rw [← hQ]
  have hRowsPair : ∀ᵐ θ : S ∂σ,
      MemLp (fun ξ : E => P θ ‖ξ‖) 2 μ ∧ MemLp (fun ξ : E => ψ θ ‖ξ‖) 2 μ := by
    filter_upwards [hRows] with θ hθ
    exact ⟨hθ.1,hθ.2.1⟩
  have hRowsBaseline : ∀ᵐ _ : S ∂σ, MemLp (fun ξ : E => P₀ ‖ξ‖) 2 μ := by
    filter_upwards [hRowsΦ] with θ hθ
    exact hθ.1
  have H := manuscript_actual_indicator_variation_bandlimited X hX hSym hXvol hPos
  filter_upwards [H,hRowsPair,hRowsBaseline] with θ hθ hrow hrowΦ
  obtain ⟨hE,_,U,hUI,hU₂,hUclosed,hRot,hFT⟩ := hθ
  have hJψ (j : Fin (r+1)) :
      (iteratedDeriv (2*j.val) (ψ θ) 0).re = (-1 : ℝ)^j.val * M θ j.val :=
    manuscript_actual_indicator_projected_even_jet_is_moment X hX hTop θ j.val
  have hJΦ (j : Fin (r+1)) :
      (iteratedDeriv (2*j.val) Φ 0).re = (-1 : ℝ)^j.val * M₀ θ j.val :=
    manuscript_actual_variation_baseline_even_jet d θ j.val
  have hPairψ := manuscript_actual_normalized_radial_polynomial_pairing_finite_jets
    (d+1) r (Nat.succ_pos d) (q θ) U hUI hU₂ hUclosed hRot e (ψ θ) hE hFT
  have hPairΦ := manuscript_actual_normalized_radial_polynomial_pairing_finite_jets
    (d+1) r (Nat.succ_pos d) (q θ) Q hQI hQ₂ hQsup hQR e Φ hEΦ hFTQ
  change κ * (∫ ξ : E, (ψ θ ‖ξ‖ * conj (P θ ‖ξ‖)).re ∂μ) =
    ∑ j : Fin (r+1), (q θ j / c j.val) * ((-1 : ℝ)^j.val * (iteratedDeriv (2*j.val) (ψ θ) 0).re)
    at hPairψ
  change κ * (∫ ξ : E, (Φ ‖ξ‖ * conj (P θ ‖ξ‖)).re ∂μ) =
    ∑ j : Fin (r+1), (q θ j / c j.val) * ((-1 : ℝ)^j.val * (iteratedDeriv (2*j.val) Φ 0).re)
    at hPairΦ
  have hΦRaw : MemLp (fun ξ : E => P₀ ‖ξ‖) 2 μ := hrowΦ
  have hΦMem : MemLp (fun ξ : E => Φ ‖ξ‖) 2 μ := by simpa only [hP₀] using hΦRaw
  have hPMem : MemLp (fun ξ : E => P θ ‖ξ‖) 2 μ := hrow.1
  have hψMem : MemLp (fun ξ : E => ψ θ ‖ξ‖) 2 μ := hrow.2
  let ip := fun ξ : E => (ψ θ ‖ξ‖ * conj (P θ ‖ξ‖)).re
  let iq := fun ξ : E => (Φ ‖ξ‖ * conj (P θ ‖ξ‖)).re
  have hiP : Integrable ip μ := (hψMem.integrable_mul hPMem.star).re
  have hiQ : Integrable iq μ := (hΦMem.integrable_mul hPMem.star).re
  have hContrast :
      (∫ ξ : E, ((ψ θ ‖ξ‖-Φ ‖ξ‖) * conj (P θ ‖ξ‖)).re ∂μ) =
        (∫ ξ, ip ξ ∂μ) - (∫ ξ, iq ξ ∂μ) := by
    calc
      _ = ∫ ξ, ip ξ - iq ξ ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun ξ => by
          change ((ψ θ ‖ξ‖-Φ ‖ξ‖) * conj (P θ ‖ξ‖)).re =
            (ψ θ ‖ξ‖ * conj (P θ ‖ξ‖)).re - (Φ ‖ξ‖ * conj (P θ ‖ξ‖)).re
          rw [sub_mul,Complex.sub_re]
      _ = _ := integral_sub hiP hiQ
  rw [hContrast,mul_sub]
  change κ * (∫ ξ : E, (ψ θ ‖ξ‖ * conj (P θ ‖ξ‖)).re ∂μ) -
    κ * (∫ ξ : E, (Φ ‖ξ‖ * conj (P θ ‖ξ‖)).re ∂μ) = _
  rw [hPairψ,hPairΦ,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hsign : (-1 : ℝ)^j.val * (-1)^j.val = 1 := by
    rw [← mul_pow]
    norm_num
  have hreduce (z : ℝ) : (-1 : ℝ)^j.val * ((-1 : ℝ)^j.val * z) = z := by
    rw [← mul_assoc,hsign,one_mul]
  rw [hJψ j,hJΦ j,hreduce (M θ j.val),hreduce (M₀ θ j.val),mul_sub]

end TuranConvex
