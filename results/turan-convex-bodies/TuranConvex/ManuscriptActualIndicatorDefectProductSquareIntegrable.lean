module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptActualIndicatorRelativeEnergyTransfer
import TuranConvex.ManuscriptActualIndicatorProfileEnergiesForDefect
import TuranConvex.ManuscriptActualComparisonSupportBounds
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.ActualProductSquareIntegrableOfWeightedRows
import TuranConvex.ActualIntegratedScaledComplexResidual
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TuranConvex

/-- Actual original p=0 defect has a genuine product L² law on the unweighted
Haar sphere and physical frequency space, using the literal weight transfer. -/
public theorem manuscript_actual_indicator_defect_product_square_integrable
    {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hc : Convex ℝ X) (hSym : ∀ x ∈ X, -x ∈ X) (hInterior : (interior X).Nonempty)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2) (δ : ℝ) (hδ : δ ≤ 1/2) :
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
    let Z := fun p : S × E => ψ p.1 ‖p.2‖-Φ ‖p.2‖
    (∀ θ : S, |((h θ)^(d+1))⁻¹-1| ≤ δ) →
      Measurable Z ∧ Integrable (fun p => ‖Z p‖^2) (σ.prod μ) := by
  intro E μ B b ν σ S e h Θ ψ Φ Z hClose
  let w : S → ℝ≥0∞ := fun θ:S => ENNReal.ofReal (((h θ)^(d+1))⁻¹)
  let ω := σ.withDensity w
  let κ := b*((2*Real.pi)^(d+1))⁻¹
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0:E) zero_lt_one).ne'
    (isCompact_closedBall (0:E) 1).measure_lt_top.ne
  have hκ : 0 < κ := mul_pos hb (inv_pos.mpr (pow_pos (mul_pos zero_lt_two Real.pi_pos) _))
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  obtain ⟨hhC,hRange⟩ := manuscript_actual_comparison_support_bounds X hX hHalf hTop
  have hh (θ : S) : 0 < h θ := (half_pos zero_lt_one).trans_le (hRange θ).1
  have hwM : Measurable w :=
    ((hhC.pow (d+1)).inv₀ (fun θ => pow_ne_zero _ (hh θ).ne')).measurable.ennreal_ofReal
  have hwpos (θ : S) : w θ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (pow_pos (hh θ) _))
  obtain ⟨_,hA,_,_,_⟩ :=
    manuscript_actual_indicator_relative_energy_transfer X hX hc hSym hInterior hHalf hTop δ hδ hClose
  have hA' : Integrable (fun θ : S => κ*∫ ξ : E, ‖Z (θ,ξ)‖^2 ∂μ) σ := hA
  have hAng : Integrable (fun θ : S => ∫ ξ : E, ‖Z (θ,ξ)‖^2 ∂μ) σ := by
    have hi := hA'.const_mul κ⁻¹
    refine hi.congr (ae_of_all _ fun θ => ?_)
    change κ⁻¹*(κ*∫ ξ:E, ‖Z (θ,ξ)‖^2 ∂μ) = _
    rw [← mul_assoc,inv_mul_cancel₀ hκ.ne',one_mul]
  obtain ⟨_,_,hψ,hψM,hΦ,_,_⟩ := manuscript_actual_indicator_profile_energies_for_defect X hX hHalf hTop
  let D0 := B.indicator (fun _ : E => (1:ℂ))
  have hBtop : μ B ≠ ∞ := (isCompact_closedBall (0:E) 1).measure_lt_top.ne
  have hD0 : Integrable D0 :=
    memLp_one_iff_integrable.1
      (memLp_indicator_const 1 measurableSet_closedBall.nullMeasurableSet _ (.inr hBtop))
  have hΦC : Continuous Φ :=
    (continuous_const : Continuous (fun _ : ℝ => Complex.ofReal b⁻¹)).mul
      ((compareShapeVariation_literalFourier_continuous_bounded D0 hD0).1.comp
        ((continuous_id : Continuous (id : ℝ → ℝ)).smul
          (continuous_const : Continuous (fun _ : ℝ => (e:E)))))
  have hΦM : Measurable (fun p : S × E => Φ ‖p.2‖) :=
    hΦC.measurable.comp (measurable_snd.norm)
  have hZM : Measurable Z := hψM.sub hΦM
  have hrows : ∀ᵐ θ ∂ω, Integrable (fun ξ:E => ‖Z (θ,ξ)‖^2) μ := by
    filter_upwards [hψ] with θ hθ
    have hm : AEStronglyMeasurable (fun ξ:E => ψ θ ‖ξ‖) μ :=
      (hψM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hmf : AEStronglyMeasurable (fun ξ:E => Φ ‖ξ‖) μ :=
      (hΦC.comp continuous_norm).aestronglyMeasurable
    have hres := (actual_integrated_scaled_complex_residual
      (fun ξ:E => ψ θ ‖ξ‖) (fun ξ:E => Φ ‖ξ‖) hm hmf hθ hΦ 1).2.1
    simpa only [Z,Complex.ofReal_one,one_mul] using hres
  exact ⟨hZM,actual_product_square_integrable_of_weighted_rows σ μ w hwM hwpos Z
    hZM.aestronglyMeasurable hrows hAng⟩

end TuranConvex
