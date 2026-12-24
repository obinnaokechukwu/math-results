module
public import TuranConvex.ManuscriptLpTwoNormSquare
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

open MeasureTheory

namespace TuranConvex

public theorem manuscript_complex_scalar_parallelogram (z w : ℂ) :
    ‖z+w‖^2 + ‖z-w‖^2 = 2*(‖z‖^2+‖w‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

public theorem manuscript_complex_Lp2_parallelogram
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (u v : Lp ℂ 2 μ) :
    ‖u+v‖^2 + ‖u-v‖^2 = 2*(‖u‖^2+‖v‖^2) := by
  have hi (g : Lp ℂ 2 μ) : Integrable (fun x => ‖g x‖^2) μ :=
    MemLp.integrable_norm_pow (p := (2 : ℕ)) (Lp.memLp g) (by decide)
  rw [manuscript_Lp2_norm_sq_eq_integral (u+v),
    manuscript_Lp2_norm_sq_eq_integral (u-v), manuscript_Lp2_norm_sq_eq_integral u,
    manuscript_Lp2_norm_sq_eq_integral v, ← integral_add (hi (u+v)) (hi (u-v)),
    ← integral_add (hi u) (hi v), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u v, Lp.coeFn_sub u v] with x ha hs
  change (u+v) x = u x + v x at ha
  change (u-v) x = u x - v x at hs
  rw [ha, hs]
  exact manuscript_complex_scalar_parallelogram (u x) (v x)

end TuranConvex
