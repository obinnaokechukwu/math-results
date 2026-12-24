module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Exponential

open MeasureTheory

namespace TuranConvex

public theorem manuscript_directional_projection_real_jacobian
    (P : ℝ → ℂ) (h t : ℝ) (hh : 0 < h) :
    (∫ r : ℝ, P r * Complex.exp ((-(t / h * r) : ℝ) * Complex.I)) =
      ∫ s : ℝ, h • (P (h * s) * Complex.exp ((-(t * s) : ℝ) * Complex.I)) := by
  let G (r : ℝ) : ℂ := P r * Complex.exp ((-(t / h * r) : ℝ) * Complex.I)
  have hG : (∫ s : ℝ, G (h * s)) = h⁻¹ • ∫ r : ℝ, G r := by
    calc
      _ = ∫ x, G x ∂Measure.map (fun x : ℝ => h • x) volume :=
        (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.2 hh.ne').unit).toMeasurableEquiv G).symm
      _ = _ := by
        rw [Measure.map_addHaar_smul volume hh.ne', Module.finrank_self, pow_one,
          integral_smul_measure, abs_of_pos (inv_pos.mpr hh),
          ENNReal.toReal_ofReal (inv_nonneg.mpr hh.le)]
  have harg (s : ℝ) : t / h * (h * s) = t * s := by
    rw [← mul_assoc, div_mul_cancel₀ _ hh.ne']
  have hfun (s : ℝ) :
      P (h * s) * Complex.exp ((-(t * s) : ℝ) * Complex.I) = G (h * s) := by
    unfold G
    rw [harg]
  change (∫ r : ℝ, G r) = _
  simp_rw [hfun]
  rw [integral_smul, hG, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]

end TuranConvex
