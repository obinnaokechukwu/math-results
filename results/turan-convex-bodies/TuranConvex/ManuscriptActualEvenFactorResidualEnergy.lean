module
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TuranConvex

public theorem manuscript_actual_even_factor_residual_energy_majorizes_discrepancy
    (z w : ℂ) (F ψ : ℝ) (hz : ‖z‖^2 = F) (hw : ‖w‖^2 = F) :
    let a := ((z+w)/2).re
    let u := a-ψ
    let R := F-a^2+u^2
    R-u^2 =
      ((z.im+w.im)^2 + (z.re-w.re)^2 + (z.im-w.im)^2) / 4 ∧ u^2 ≤ R := by
  intro a u R
  have ha : a = (z.re+w.re)/2 := by
    change ((z+w)/2).re = _
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num,
      Complex.div_ofReal_re, Complex.add_re]
  have hF : F = (‖z‖^2+‖w‖^2)/2 := by
    rw [hz,hw]
    ring
  have hR : R-u^2 =
      ((z.im+w.im)^2 + (z.re-w.re)^2 + (z.im-w.im)^2) / 4 := by
    change F-a^2+u^2-u^2 = _
    rw [hF,ha,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    ring
  refine ⟨hR, ?_⟩
  nlinarith [sq_nonneg (z.im+w.im), sq_nonneg (z.re-w.re), sq_nonneg (z.im-w.im)]

end TuranConvex
