module
public import TuranConvex.ManuscriptLpTwoNormSquare
public import TuranConvex.ManuscriptRealQuadraticMinimum
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace TuranConvex

public theorem manuscript_complex_Lp2_norm_sq_sub_real_smul
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r u : Lp ℂ 2 μ) (t : ℝ) :
    ‖r - (t : ℂ) • u‖^2 =
      ‖r‖^2 + t^2 * ‖u‖^2 - (2*t) * (∫ x, r x * conj (u x) ∂μ).re := by
  let f (x : X) := r x * conj (u x)
  have hu : MemLp (fun x => conj (u x)) 2 μ := by
    refine (Lp.memLp u).congr_norm
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ?_
    exact ae_of_all _ fun x => (Complex.norm_conj (u x)).symm
  let _ : ENNReal.HolderTriple 2 2 1 := ENNReal.HolderConjugate.instTwoTwo
  have hf : Integrable f μ := memLp_one_iff_integrable.mp ((Lp.memLp r).fun_mul hu)
  have hi (g : Lp ℂ 2 μ) : Integrable (fun x => ‖g x‖^2) μ :=
    MemLp.integrable_norm_pow (p := (2 : ℕ)) (Lp.memLp g) (by decide)
  have h₁ : Integrable (fun x => ‖r x‖^2 + t^2*‖u x‖^2) μ :=
    (hi r).add ((hi u).const_mul _)
  have h₂ : Integrable (fun x => (2*t)*(f x).re) μ := (Complex.reCLM.integrable_comp hf).const_mul _
  rw [manuscript_Lp2_norm_sq_eq_integral (r - (t : ℂ) • u),
    manuscript_Lp2_norm_sq_eq_integral r, manuscript_Lp2_norm_sq_eq_integral u]
  calc
    _ = ∫ x, ‖r x‖^2 + t^2*‖u x‖^2 - (2*t)*(f x).re ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub r ((t : ℂ) • u), Lp.coeFn_smul (t : ℂ) u] with x hsub hsmul
      change (r - (t : ℂ) • u) x = r x - ((t : ℂ) • u) x at hsub
      change ((t : ℂ) • u) x = (t : ℂ) * u x at hsmul
      change ‖(r - (t : ℂ) • u) x‖^2 = ‖r x‖^2 + t^2*‖u x‖^2 - (2*t)*(f x).re
      rw [hsub, hsmul]
      exact manuscript_complex_scalar_norm_square_sub_real_smul (r x) (u x) t
    _ = _ := by
      have hRe : (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re :=
        Complex.reCLM.integral_comp_comm hf
      rw [integral_sub h₁ h₂, integral_add (hi r) ((hi u).const_mul _),
        integral_const_mul, integral_const_mul, hRe]

end TuranConvex
