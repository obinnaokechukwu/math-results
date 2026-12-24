module

public import TuranConvex.Interface
import all TuranConvex.Interface
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Planar physical Fubini bridge -/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace TuranConvex
private theorem planarPoint_first (x y : ℝ) : planarPoint x y 0 = x := rfl
private theorem planarPoint_second (x y : ℝ) : planarPoint x y 1 = y := rfl

theorem planarStar_mem_coords (x y : ℝ) :
    planarPoint x y ∈ planarStarBody ↔
      x ∈ Set.Icc (-1/2 : ℝ) (1/2) ∧ y ∈ Set.Icc (-planarHeight x) (planarHeight x) := by
  change |planarPoint x y 1| + (planarPoint x y 0)^2 + |planarPoint x y 0| +
      max 0 (|planarPoint x y 0| - 1/4) ≤ 1 ↔ _
  rw [planarPoint_first, planarPoint_second]
  have hg : |y| + x^2 + |x| + max 0 (|x|-1/4) ≤ 1 ↔ |y| ≤ planarHeight x := by
    unfold planarHeight
    constructor <;> intro h <;> linarith
  rw [hg]
  constructor
  · intro h
    have hx : |x| ≤ (1/2 : ℝ) := by
      by_contra hh
      have hgt : (1/2 : ℝ) < |x| := lt_of_not_ge hh
      have hh' : 0 ≤ |x| - (1/4 : ℝ) := by linarith
      have hh'' : planarHeight x < 0 := by
        unfold planarHeight
        rw [max_eq_right hh', ← sq_abs x]
        have hz : 0 < (|x| - (1/2 : ℝ)) * (|x| + (5/2 : ℝ)) :=
          mul_pos (by linarith) (by linarith [abs_nonneg x])
        nlinarith
      linarith [abs_nonneg y]
    refine ⟨⟨?_, (abs_le.mp hx).2⟩, abs_le.mp h⟩
    linarith [(abs_le.mp hx).1]
  · rintro ⟨_, h⟩
    exact abs_le.mpr h

private noncomputable def planarCoordinates : (ℝ × ℝ) ≃ᵐ Ambient 2 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem planarCoordinates_apply (p : ℝ × ℝ) :
    planarCoordinates p = planarPoint p.1 p.2 := rfl

theorem planarPoint_measurePreserving :
    MeasurePreserving (fun p : ℝ × ℝ => planarPoint p.1 p.2)
      (volume : Measure (ℝ × ℝ)) (volume : Measure (Ambient 2)) := by
  change MeasurePreserving (fun p => planarCoordinates p) _ _
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private theorem planarPairPhase (x y s t : ℝ) :
    Complex.exp (-Complex.I * (inner ℝ (planarPoint x y) (planarPoint s t) : ℂ)) =
      panelPhase s x * panelPhase t y := by
  have hi : inner ℝ (planarPoint x y) (planarPoint s t) = x*s+y*t := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, planarPoint]
    ring
  rw [hi, panelPhase, panelPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem verticalPhaseIntegral (t a : ℝ) (ht : t ≠ 0) :
    (∫ y in (-a)..a, panelPhase t y) =
      (2 / (t : ℂ)) * (Real.sin (t*a) : ℂ) := by
  have hn : (-Complex.I * (t : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (by exact_mod_cast ht)
  unfold panelPhase
  rw [integral_exp_mul_complex hn]
  have ho : -Complex.I * (t : ℂ) * (a : ℂ) = (↑(-(t*a)) : ℂ) * Complex.I := by
    push_cast
    ring
  have hi : -Complex.I * (t : ℂ) * ((-a : ℝ) : ℂ) = (↑(t*a) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [ho, hi, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp [htC, Complex.I_ne_zero]
  ring


private theorem planarHeight_le_one (x : ℝ) : planarHeight x ≤ 1 := by
  unfold planarHeight
  linarith [sq_nonneg x, abs_nonneg x, le_max_left (0 : ℝ) (|x|-1/4)]

private theorem planarHeight_nonneg_on (x : ℝ) (hx : x ∈ Set.Icc (-1/2 : ℝ) (1/2)) :
    0 ≤ planarHeight x := by
  have hab : |x| ≤ (1/2 : ℝ) := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have ha := abs_nonneg x
  by_cases h : |x| ≤ (1/4 : ℝ)
  · rw [planarHeight, max_eq_left (by linarith : |x| - (1/4 : ℝ) ≤ 0), ← sq_abs x]
    have hp := mul_nonneg ha (show 0 ≤ 1/4-|x| by linarith)
    nlinarith
  · rw [planarHeight, max_eq_right (by linarith : 0 ≤ |x| - (1/4 : ℝ)), ← sq_abs x]
    have hp := mul_nonneg (show 0 ≤ 1/2-|x| by linarith) (show 0 ≤ |x|+5/2 by linarith)
    nlinarith

theorem planar_slice_fubini (s t : ℝ) (ht : t ≠ 0) :
    (t : ℂ)^2 * planarStarFourier s t = planarVerticalProfile s t := by
  let D : Set (ℝ × ℝ) := {p |
    |p.2| + p.1^2 + |p.1| + max 0 (|p.1| - 1/4) ≤ 1}
  let P : ℝ × ℝ → ℂ := fun p => panelPhase s p.1 * panelPhase t p.2
  have hD : IsClosed D := by
    apply isClosed_le _ continuous_const
    fun_prop
  have hP : Continuous P := by
    unfold P panelPhase
    fun_prop
  have hsects (x y : ℝ) : (x,y) ∈ D ↔
      x ∈ Set.Icc (-1/2 : ℝ) (1/2) ∧ y ∈ Set.Icc (-planarHeight x) (planarHeight x) := by
    have h := planarStar_mem_coords x y
    change |planarPoint x y 1| + (planarPoint x y 0)^2 + |planarPoint x y 0| +
        max 0 (|planarPoint x y 0|-1/4) ≤ 1 ↔ _ at h
    simpa only [D, Set.mem_ofPred_eq, planarPoint_first, planarPoint_second] using h
  have hrect : D ⊆ (Set.Icc (-1/2 : ℝ) (1/2)) ×ˢ (Set.Icc (-1 : ℝ) 1) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := (hsects x y).1 hxy
    exact ⟨hx, ⟨by linarith [hy.1, planarHeight_le_one x],
      hy.2.trans (planarHeight_le_one x)⟩⟩
  have hK : IsCompact D :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hD hrect
  have hInt : Integrable (D.indicator P) (volume : Measure (ℝ × ℝ)) :=
    (integrable_indicator_iff hD.measurableSet).mpr (hP.continuousOn.integrableOn_compact hK)
  have htransform : planarStarFourier s t = ∫ p : ℝ × ℝ, D.indicator P p := by
    unfold planarStarFourier
    rw [← planarPoint_measurePreserving.integral_comp planarCoordinates.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with p
    rcases p with ⟨x,y⟩
    have hh : planarPoint x y ∈ planarStarBody ↔ (x,y) ∈ D := by
      change |planarPoint x y 1| + (planarPoint x y 0)^2 + |planarPoint x y 0| +
          max 0 (|planarPoint x y 0|-1/4) ≤ 1 ↔ _
      simp [D,planarPoint_first,planarPoint_second]
    change planarStarBody.indicator _ (planarPoint x y) = D.indicator P (x,y)
    simp only [Set.indicator, hh]
    split
    · exact planarPairPhase x y s t
    · rfl
  have hslices (x : ℝ) :
      (∫ y : ℝ, D.indicator P (x,y)) =
        (Set.Icc (-1/2 : ℝ) (1/2)).indicator
          (fun x => (2/(t : ℂ)) * (panelPhase s x * (Real.sin (t*planarHeight x) : ℂ))) x := by
    by_cases hx : x ∈ Set.Icc (-1/2 : ℝ) (1/2)
    · rw [Set.indicator_of_mem hx]
      have hf : (fun y : ℝ => D.indicator P (x,y)) =
          (Set.Icc (-planarHeight x) (planarHeight x)).indicator
            (fun y : ℝ => panelPhase s x * panelPhase t y) := by
        funext y
        simp only [Set.indicator, hsects, hx, true_and, P]
      rw [hf, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [planarHeight_nonneg_on x hx]),
        intervalIntegral.integral_const_mul, verticalPhaseIntegral t (planarHeight x) ht]
      ring
    · rw [Set.indicator_of_notMem hx]
      have hf : (fun y : ℝ => D.indicator P (x,y)) = 0 := by
        funext y
        simp only [Set.indicator, hsects, hx, false_and, ite_false, Pi.zero_apply]
      simp [hf]
  have hiter : (∫ p : ℝ × ℝ, D.indicator P p) =
      ∫ x : ℝ, ∫ y : ℝ, D.indicator P (x,y) := integral_prod _ hInt
  rw [htransform, hiter]
  simp_rw [hslices]
  rw [integral_indicator measurableSet_Icc, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (-1/2 : ℝ) ≤ (1/2 : ℝ) by norm_num)]
  unfold planarVerticalProfile
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp [htC]

end TuranConvex
