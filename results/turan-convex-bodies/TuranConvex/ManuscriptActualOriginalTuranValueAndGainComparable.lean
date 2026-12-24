module
public import TuranConvex.ManuscriptActualComplexAndRealTuranMasses
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualIndicatorCompetitorAttainsBodyVolume
import TuranConvex.ManuscriptActualCompetitiveSupportedVolumeBounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_turan_value_and_gain_comparable
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K)
    (hLo : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ K)
    (hHi : K ⊆ closedBall 0 2) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let vol := μ.real K
    let b := μ.real (closedBall (0 : E) 1)
    let M := (2 : ℝ)^(d+1)
    let T := manuscriptComplexTuranValue K
    vol ≤ T ∧ T ≤ M^2*b ∧
      ∀ η : ℝ, b/vol-b/T ≤ η → 0 ≤ T/vol-1 ∧ T/vol-1 ≤ M^2*η := by
  intro E μ vol b M T
  have hp : (0 : ℝ) < 1/2 := by norm_num
  have hBall : 0 < μ.real (closedBall (0 : E) (1/2)) := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) hp).ne'
    ((isCompact_closedBall (0 : E) (1/2)).measure_lt_top (μ := μ)).ne
  have hv : 0 < vol :=
    hBall.trans_le (measureReal_mono (μ := μ) hLo (hK.measure_lt_top (μ := μ)).ne)
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
  have hAttain : vol ∈ manuscriptRealTuranMasses K :=
    manuscript_actual_indicator_competitor_attains_body_volume K hK hConv hEven hv
  have hMass (I : ℝ) (hI : I ∈ manuscriptRealTuranMasses K) : I ≤ M^2*b := by
    obtain ⟨f,hf,hInt⟩ := hI
    have hFS := manuscript_turan_admissible_has_compact_support K hK f hf
    obtain ⟨hFC,hPD,hf0,hSupp⟩ := hf
    have hFI : Integrable f (volume : Measure E) := hFC.integrable_of_hasCompactSupport hFS
    have hAmp (x : E) : f x ≤ 1 := (le_abs_self _).trans
      ((manuscript_real_positive_definite_even_abs_le_one f hPD hf0).2 x)
    have H := (manuscript_actual_competitive_supported_volume_bounds
      K hK hLo hHi f hFI hSupp hAmp).2
    exact hInt ▸ H
  have hBdd : BddAbove (manuscriptRealTuranMasses K) := ⟨M^2*b,hMass⟩
  have hT : T = manuscriptRealTuranValue K := manuscript_actual_complex_and_real_turan_value_eq K hK
  have hTlo : vol ≤ T := by
    rw [hT]
    exact le_csSup hBdd hAttain
  have hThi : T ≤ M^2*b := by
    rw [hT]
    exact csSup_le ⟨vol,hAttain⟩ hMass
  have ht : 0 < T := hv.trans_le hTlo
  refine ⟨hTlo,hThi,?_⟩
  intro η hη
  have hD0 : 0 ≤ b/vol-b/T := sub_nonneg.mpr (div_le_div_of_nonneg_left hb.le hv hTlo)
  have hη0 : 0 ≤ η := hD0.trans hη
  have hRatio : T/b ≤ M^2 := (div_le_iff₀ hb).mpr hThi
  have hId : T/vol-1 = (T/b)*(b/vol-b/T) := by field_simp [hb.ne',hv.ne',ht.ne']
  refine ⟨?_,?_⟩
  · rw [hId]
    exact mul_nonneg (div_nonneg ht.le hb.le) hD0
  · rw [hId]
    exact (mul_le_mul_of_nonneg_left hη (div_nonneg ht.le hb.le)).trans
      (mul_le_mul_of_nonneg_right hRatio hη0)

end TuranConvex
