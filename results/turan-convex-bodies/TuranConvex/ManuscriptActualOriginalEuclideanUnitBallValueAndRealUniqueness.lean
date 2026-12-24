module
public import TuranConvex.ManuscriptActualComplexAndRealTuranMasses
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
import TuranConvex.ManuscriptOriginalEuclideanUnitBallPolar
import TuranConvex.ManuscriptActualOriginalGlobalStability
import TuranConvex.ManuscriptActualOriginalPointwiseDistanceLeDK
import TuranConvex.ManuscriptActualOriginalBodyVolumePositive
import TuranConvex.ManuscriptActualNormalizedIndicatorRealCompetitive
import TuranConvex.ManuscriptOriginalCompactComplexTuranMassesBounded

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_original_euclidean_unit_ball_value_and_real_uniqueness (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let C_B := fun x : E => ((b : ℂ)⁻¹) *
      compareShapeVariation_literalAutocorrelation (B.indicator (fun _ : E => (1 : ℂ))) x
    manuscriptComplexTuranValue B = b ∧
      ∀ f : E → ℝ, ManuscriptRealTuranAdmissible B f → b ≤ ∫ x, f x →
        ∀ x : E, (f x : ℂ) = C_B x := by
  intro E μ B b C_B
  have hB : IsCompact B := isCompact_closedBall _ _
  have hCv : Convex ℝ B := convex_closedBall _ _
  have hSym : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    change -x ∈ closedBall (0 : E) 1
    rw [mem_closedBall,dist_zero_right,norm_neg]
    exact mem_closedBall_zero_iff.mp hx
  have hInt : (interior B).Nonempty :=
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩
  have hb : 0 < b := manuscript_actual_original_body_volume_positive B hB hInt
  let polarB : Set E := {y | sSup ((fun z : E => inner ℝ z y) '' B) ≤ 1}
  have hPolar : polarB = B := manuscript_original_euclidean_unit_ball_polar_eq d
  let D := fun f : E → ℝ =>
    ((2*Real.pi)^(d+1))⁻¹ * ∫ ξ : E,
      ‖compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ)) ξ -
        compareShapeVariation_manuscriptLiteralFourier C_B ξ‖ ∂μ
  have hUnique (f : E → ℝ) (hf : ManuscriptRealTuranAdmissible B f)
      (hMass : b ≤ ∫ x, f x) (x : E) : (f x : ℂ) = C_B x := by
    have hD : D f ≤ 4*Real.sqrt (1-b*μ.real polarB/b^2) :=
      (manuscript_actual_original_global_stability B hB hCv hSym hInt f hf hMass).2
    rw [hPolar] at hD
    change D f ≤ 4*Real.sqrt (1-b*b/b^2) at hD
    rw [pow_two,div_self (mul_ne_zero hb.ne' hb.ne'),sub_self,Real.sqrt_zero,mul_zero] at hD
    have hx : ‖(f x : ℂ)-C_B x‖ ≤ D f :=
      manuscript_actual_original_pointwise_distance_le_dK B hB hCv hSym hInt f hf x
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hx.trans hD) (norm_nonneg _)))
  refine ⟨?_,hUnique⟩
  have hC := manuscript_actual_normalized_indicator_real_competitive B hB hCv hSym hb
  let g := fun x : E => (C_B x).re
  have hg : ManuscriptRealTuranAdmissible B g := hC.2.1
  have hgMass : (∫ x : E, g x ∂μ) = b := hC.2.2
  have hBase : b ∈ manuscriptRealTuranMasses B := ⟨g,hg,hgMass⟩
  have hBdd := manuscript_original_compact_complex_turan_masses_bounded B hB
  rw [manuscript_actual_complex_and_real_turan_masses_eq B hB] at hBdd
  rw [manuscript_actual_complex_and_real_turan_value_eq B hB]
  change sSup (manuscriptRealTuranMasses B) = b
  refine le_antisymm (csSup_le ⟨b,hBase⟩ ?_) (le_csSup hBdd hBase)
  rintro I ⟨f,hf,hI⟩
  by_cases hlo : I ≤ b
  · exact hlo
  have hMass : b ≤ ∫ x : E, f x ∂μ := by
    rw [hI]
    exact (lt_of_not_ge hlo).le
  have hfg : f = g := by
    funext x
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re (hUnique f hf hMass x))
  have hF : (∫ x : E, f x ∂μ) = b := by rw [hfg,hgMass]
  exact (hI.symm.trans hF).le

end TuranConvex
