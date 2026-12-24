module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationQuotientResidual

public section
namespace TuranConvex

theorem compareShapeVariation_quotientScaledResidual
    (a b e t c τ η B D T : ℝ)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (ht : 0 ≤ t) (hc : (1:ℝ)/2 ≤ c) (hc₁ : c ≤ 1) (hcSq : c^2 = 1-t)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (ha : |a| ≤ B*τ) (hb : |b| ≤ D*τ^2)
    (he : |e| ≤ η*τ^2) (hscale : t ≤ T*τ^2) :
    |(1+a+b+e)/c - (1+a+b+t/2)| ≤
      (2*η+(2*T*B+2*T*D+3*T^2)*τ)*τ^2 := by
  have hτsq : τ^2 ≤ τ := by nlinarith only [mul_nonneg hτ (sub_nonneg.mpr hτ₁)]
  have hblin : |b| ≤ D*τ := hb.trans (mul_le_mul_of_nonneg_left hτsq hD)
  have hab : |a|+|b| ≤ (B+D)*τ := by
    linarith only [add_le_add ha hblin, show (B+D)*τ = B*τ+D*τ by ring]
  have hcross : t*(|a|+|b|) ≤ (T*τ^2)*((B+D)*τ) :=
    (mul_le_mul_of_nonneg_left hab ht).trans
      (mul_le_mul_of_nonneg_right hscale (mul_nonneg (add_nonneg hB hD) hτ))
  have htSq : t^2 ≤ (T*τ^2)*(T*τ) := by
    have htlin := hscale.trans (mul_le_mul_of_nonneg_left hτsq hT)
    have hh := mul_le_mul hscale htlin ht (mul_nonneg hT (sq_nonneg τ))
    simpa only [pow_two] using hh
  have hr := compareShapeVariation_quotientResidual a b e t c ht hc hc₁ hcSq
  have hpoly : 2*(η*τ^2)+2*((T*τ^2)*((B+D)*τ))+3*((T*τ^2)*(T*τ)) =
      (2*η+(2*T*B+2*T*D+3*T^2)*τ)*τ^2 := by ring
  linarith only [hr, he, hcross, htSq, hpoly]

end TuranConvex
