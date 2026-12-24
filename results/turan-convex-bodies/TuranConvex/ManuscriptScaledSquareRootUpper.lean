module
public import Mathlib.Analysis.Real.Sqrt

public section
namespace TuranConvex

/-- Pure cancel-and-square-root step, independent of Fourier or any
physical volume definition. -/
theorem manuscript_scaled_square_root_upper
    (b A E C : ℝ) (hb : 0 < b) (hC : 0 ≤ C)
    (hEq : A=b*E) (hBound : A ≤ b*C^2) :
    Real.sqrt E ≤ C := by
  have h : b*E ≤ b*C^2 := hEq ▸ hBound
  exact (Real.sqrt_le_sqrt (le_of_mul_le_mul_left h hb)).trans_eq (Real.sqrt_sq hC)

end TuranConvex
