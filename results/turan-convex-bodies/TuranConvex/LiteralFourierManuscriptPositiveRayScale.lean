module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set

namespace TuranConvex

/-- Stock positive-ray dilation with the exact Jacobian of the manuscript:
t = h r changes r^n dr into h^(-(n+1)) t^n dt. -/
public theorem manuscript_positive_ray_support_rescale
    (n : ℕ) (h : ℝ) (hh : 0 < h) (f : ℝ → ℂ) :
    (∫ r in Ioi (0 : ℝ), r^n • f r) =
      (h^(n+1))⁻¹ • ∫ t in Ioi (0 : ℝ), t^n • f (h⁻¹ * t) := by
  let g (t : ℝ) : ℂ := t^n • f (h⁻¹ * t)
  have heq (r : ℝ) : g (h * r) = h^n • (r^n • f r) := by
    dsimp only [g]
    rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul, mul_pow, mul_smul]
  let G := (Ioi (0 : ℝ)).indicator g
  have hwhole : (∫ x : ℝ, G (h * x)) = h⁻¹ • ∫ x : ℝ, G x := by
    calc
      _ = ∫ x, G x ∂Measure.map (fun x : ℝ => h • x) volume :=
        (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.2 hh.ne').unit).toMeasurableEquiv G).symm
      _ = _ := by
        rw [Measure.map_addHaar_smul volume hh.ne', Module.finrank_self, pow_one,
          integral_smul_measure, abs_of_pos (inv_pos.mpr hh),
          ENNReal.toReal_ofReal (inv_nonneg.mpr hh.le)]
  have hd : (∫ r in Ioi (0 : ℝ), g (h * r)) =
      h⁻¹ • ∫ t in Ioi (0 : ℝ), g t := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) hwhole
    change (Ioi (0 : ℝ)).indicator (fun r => g (h * r)) x = G (h * x)
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx]
      exact (indicator_of_mem (show h * x ∈ Ioi (0 : ℝ) from mul_pos hh hx) g).symm
    · have hy : h * x ∉ Ioi (0 : ℝ) :=
        fun hp => hx ((mul_pos_iff_of_pos_left hh).mp hp)
      rw [indicator_of_notMem hx]
      exact (indicator_of_notMem hy g).symm
  simp_rw [heq] at hd
  rw [integral_smul] at hd
  have hp : h^n ≠ 0 := pow_ne_zero _ hh.ne'
  calc
    _ = ((h^n)⁻¹ * h^n) • (∫ r in Ioi (0 : ℝ), r^n • f r) := by
      rw [inv_mul_cancel₀ hp, one_smul]
    _ = (h^n)⁻¹ • (h^n • ∫ r in Ioi (0 : ℝ), r^n • f r) := mul_smul _ _ _
    _ = _ := by
      rw [hd, ← mul_smul, pow_succ, mul_inv]

end TuranConvex
