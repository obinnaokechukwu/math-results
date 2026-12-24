/- The exact Euclidean disk volume and the all-slope branch test. -/
module

public import TuranConvex.ActualPolarUpper
public import TuranConvex.ConcreteStar
public import TuranConvex.ExplicitLower
public import TuranConvex.FixedGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Real.Pi.Bounds
public import TuranConvex.PlanarUpperTangent
import all TuranConvex.PolarBallMoments
import all TuranConvex.PlanarUpperSlope
import all TuranConvex.Interface

public section
open MeasureTheory
open scoped Pointwise ENNReal

namespace TuranConvex

theorem polarUnitBallVolume_two_eq_pi : polarUnitBallVolume 2 = Real.pi := by
  change (volume (Metric.closedBall (0 : Ambient 2) 1)).toReal = Real.pi
  rw [EuclideanSpace.volume_closedBall_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_pos.le]

theorem planarStar_quadratic_fit_branch (x0 x1 : ℝ)
    (h0 : (0.80740:ℝ) ≤ x0) (h1 : (0.19727:ℝ) ≤ x1) :
    ∀ s : ℝ, 0 ≤ s → (2/3:ℝ) ≤ (x0+x1*s^2)/(planarStarSlopeSupport s)^2 := by
  intro s hs
  let H := planarStarSlopeSupport s
  have hx0 : 0 < x0 := lt_of_lt_of_le (by norm_num) h0
  have hx1 : 0 < x1 := lt_of_lt_of_le (by norm_num) h1
  have finite_panel {l r : ℝ} (hl : 0 ≤ l) (hls : l ≤ s)
      (hH : 0 < H) (hh : H ≤ r)
      (hbound : (2/3:ℝ)*r^2 ≤ 0.80740 + 0.19727*l^2) :
      (2/3:ℝ) ≤ (x0+x1*s^2)/H^2 := by
    rw [le_div_iff₀ (pow_pos hH 2)]
    calc
      (2/3:ℝ)*H^2 ≤ (2/3:ℝ)*r^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH.le hh 2) (by norm_num)
      _ ≤ 0.80740 + 0.19727*l^2 := hbound
      _ ≤ x0+x1*s^2 := by
        exact add_le_add h0 (mul_le_mul h1 (pow_le_pow_left₀ hl hls 2) (sq_nonneg l) hx1.le)
  by_cases hOne : s ≤ 1
  · have hH : H = 1 := by simp [H,planarStarSlopeSupport,hOne]
    exact finite_panel (l:=0) (r:=1) (by norm_num) hs (by rw [hH]; norm_num)
      (by rw [hH]) (by norm_num)
  by_cases hTwo : s ≤ 3/2
  · have hH : H = 1+(s-1)^2/4 := by simp [H,planarStarSlopeSupport,hOne,hTwo]
    have hL : 1 ≤ s := le_of_lt (lt_of_not_ge hOne)
    have hC : (s-1)^2 ≤ (1/2:ℝ)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hL) (by linarith only [hTwo]) 2
    exact finite_panel (l:=1) (r:=17/16) (by norm_num) hL
      (by rw [hH]; positivity) (by rw [hH]; linarith only [hC]) (by norm_num)
  by_cases hThree : s ≤ 5/2
  · have hH : H = 11/16+s/4 := by simp [H,planarStarSlopeSupport,hOne,hTwo,hThree]
    exact finite_panel (l:=3/2) (r:=21/16) (by norm_num) (le_of_lt (lt_of_not_ge hTwo))
      (by rw [hH]; positivity) (by rw [hH]; linarith only [hThree]) (by norm_num)
  by_cases hFour : s ≤ 3
  · have hH : H = 5/4+(s-2)^2/4 := by
      simp [H,planarStarSlopeSupport,hOne,hTwo,hThree,hFour]
    have hL : (5/2:ℝ)≤s := le_of_lt (lt_of_not_ge hThree)
    have hC : (s-2)^2 ≤ (1:ℝ)^2 :=
      pow_le_pow_left₀ (by linarith only [hL]) (by linarith only [hFour]) 2
    exact finite_panel (l:=5/2) (r:=3/2) (by norm_num) hL
      (by rw [hH]; positivity) (by rw [hH]; linarith only [hC]) (by norm_num)
  · have hH : H = s/2 := by simp [H,planarStarSlopeSupport,hOne,hTwo,hThree,hFour]
    have hp : 0<s := by linarith only [lt_of_not_ge hFour]
    change (2/3:ℝ) ≤ (x0+x1*s^2)/H^2
    rw [hH,le_div_iff₀ (by positivity : 0 < (s/2)^2)]
    have hg : (1/6:ℝ) ≤ x1 := by linarith only [h1]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg s),hx0]

end TuranConvex
