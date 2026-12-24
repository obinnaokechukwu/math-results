module
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

namespace TuranConvex

public theorem manuscript_complex_horizontal_real_path_deriv
    (F D : ℂ → ℂ) (hF : ∀ z, HasDerivAt F (D z) z) (x y : ℝ) :
    HasDerivAt (fun x' : ℝ => F ((x' : ℂ) + (y : ℂ) * Complex.I))
      (D ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
  have H : HasDerivAt (fun z : ℂ => F (z + (y : ℂ) * Complex.I))
      (D ((x : ℂ) + (y : ℂ) * Complex.I)) (x : ℂ) := by
    have ha : HasDerivAt (fun z : ℂ => z + (y : ℂ) * Complex.I) 1 (x : ℂ) :=
      (hasDerivAt_add_const_iff ((y : ℂ) * Complex.I)).2 (hasDerivAt_id' (x := (x : ℂ)))
    simpa only [Function.comp_def, one_smul] using
      ((hF ((x : ℂ) + (y : ℂ) * Complex.I)).scomp (x : ℂ) ha)
  exact H.comp_ofReal

public theorem manuscript_complex_vertical_real_path_deriv
    (F D : ℂ → ℂ) (hF : ∀ z, HasDerivAt F (D z) z) (x y : ℝ) :
    HasDerivAt (fun y' : ℝ => F ((x : ℂ) + (y' : ℂ) * Complex.I))
      (D ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I) y := by
  have H : HasDerivAt (fun z : ℂ => F ((x : ℂ) + z * Complex.I))
      (D ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.I) (y : ℂ) := by
    have ha : HasDerivAt (fun z : ℂ => (x : ℂ) + z * Complex.I) Complex.I (y : ℂ) :=
      (hasDerivAt_const_add_iff (x : ℂ)).2 (hasDerivAt_mul_const (x := (y : ℂ)) Complex.I)
    simpa only [Function.comp_def, smul_eq_mul,
      mul_comm Complex.I (D ((x : ℂ) + (y : ℂ) * Complex.I))] using
      ((hF ((x : ℂ) + (y : ℂ) * Complex.I)).scomp (y : ℂ) ha)
  exact H.comp_ofReal

end TuranConvex
