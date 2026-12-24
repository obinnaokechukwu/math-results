module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

open MeasureTheory
public section
namespace TuranConvex

/-- The exact Hilbert norm of an affine displacement, without any
Fourier definitions. No integrability premise is necessary for the
Bochner scaling equality; the physical application uses true L². -/
theorem manuscript_affine_profile_norm_upper
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (P Φ R : X → ℂ) (s κ C : ℝ)
    (hAffine : ∀ x, P x=Φ x+(s:ℂ)*R x)
    (hR : Real.sqrt (κ*∫ x, ‖R x‖^2 ∂μ) ≤ C) :
    Real.sqrt (κ*∫ x, ‖P x-Φ x‖^2 ∂μ) ≤ C* |s| := by
  have hEq : (∫ x, ‖P x-Φ x‖^2 ∂μ) =
      |s|^2*(∫ x, ‖R x‖^2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all μ (fun x => by
      change ‖P x-Φ x‖^2 = |s|^2*‖R x‖^2
      rw [hAffine,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow])
  rw [hEq,show κ*(|s|^2*(∫ x, ‖R x‖^2 ∂μ)) =
      |s|^2*(κ*(∫ x, ‖R x‖^2 ∂μ)) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg s)]
  exact (mul_le_mul_of_nonneg_left hR (abs_nonneg s)).trans_eq (mul_comm _ _)

end TuranConvex
