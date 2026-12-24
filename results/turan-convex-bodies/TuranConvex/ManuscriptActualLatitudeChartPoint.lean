module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- The literal angle obtained by the genuine planar latitude chart.
The transverse vector is an actual unit vector in the axis orthogonal
kernel, not an arbitrary independent ambient direction. -/
public theorem actualLatitudeChartPoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : E) (hθ : ‖θ‖ = 1) (v : E) (hv : ‖v‖ = 1) (hperp : inner ℝ θ v = 0)
    (r y : ℝ) (hr : 0 < r) (hy : -1 < y) (hy' : y < 1) :
    let u := y • θ + Real.sqrt (1-y^2) • v
    let x := (r*y) • θ + (r*Real.sqrt (1-y^2)) • v
    ‖u‖ = 1 ∧ ‖x‖⁻¹ • x = u := by
  intro u x
  have hu0 : 0 ≤ 1-y^2 := by
    have h : 0 < (1-y)*(1+y) := mul_pos (sub_pos.mpr hy') (by linarith only [hy])
    nlinarith only [h]
  have hperp' : inner ℝ (y • θ) (Real.sqrt (1-y^2) • v) = 0 := by
    rw [real_inner_smul_left,real_inner_smul_right,hperp,mul_zero,mul_zero]
  have hP : ‖u‖^2 = ‖y • θ‖^2+‖Real.sqrt (1-y^2) • v‖^2 := by
    simpa only [u,pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hperp'
  have hU : ‖u‖^2 = 1 := by
    rw [hP,norm_smul,norm_smul,hθ,hv,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,Real.sq_sqrt hu0]
    ring
  have hN : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp (hU.trans (one_pow 2).symm)
  have hx : x = r • u := by
    change (r*y) • θ + (r*Real.sqrt (1-y^2)) • v =
      r • (y • θ + Real.sqrt (1-y^2) • v)
    rw [smul_add,smul_smul,smul_smul]
  have hnx : ‖x‖ = r := by rw [hx,norm_smul,hN,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  refine ⟨hN,?_⟩
  rw [hnx,hx,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

end TuranConvex
