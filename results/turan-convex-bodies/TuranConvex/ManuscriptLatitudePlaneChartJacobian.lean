module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open ContinuousLinearMap

namespace TuranConvex

/-- True determinant of the manuscript latitude chart r,y ↦
(ry,r sqrt(1-y²)). The signed determinant is negative and its absolute
Jacobian is r/sqrt(1-y²), with the degree-independent pole exponent. -/
public theorem manuscript_latitude_plane_chart_jacobian
    (r y : ℝ) (hr : 0 < r) (hy₀ : -1 < y) (hy₁ : y < 1) :
    ∃ D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasFDerivAt (fun z : ℝ × ℝ => (z.1*z.2,z.1*Real.sqrt (1-z.2^2))) D (r,y) ∧
      D.toLinearMap.det = -r / Real.sqrt (1-y^2) ∧
      |D.toLinearMap.det| = r / Real.sqrt (1-y^2) := by
  let z : ℝ × ℝ := (r,y)
  let k := Real.sqrt (1-y^2)
  have hsq : 0 < 1-y^2 := by
    have hprod : 0 < (1-y)*(1+y) := mul_pos (sub_pos.mpr hy₁) (by linarith only [hy₀])
    nlinarith only [hprod]
  have hk : 0 < k := Real.sqrt_pos.2 hsq
  let P : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hP : HasFDerivAt Prod.fst P z := hasFDerivAt_fst
  have hQ : HasFDerivAt Prod.snd Q z := hasFDerivAt_snd
  have hD1 : HasFDerivAt (fun v : ℝ × ℝ => v.1*v.2) (r • Q + y • P) z :=
    hP.fun_mul hQ
  have hRoot : HasFDerivAt (fun v : ℝ × ℝ => Real.sqrt (1-v.2^2)) ((-y/k) • Q) z := by
    have h := ((hQ.pow 2).const_sub 1).sqrt hsq.ne'
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    change (1/(2*k)) * (-(((2:ℕ) • y^(2-1)) * Q v)) = (-y/k) * Q v
    rw [show 2-1=1 from rfl, pow_one,nsmul_eq_mul]
    field_simp [hk.ne']
    ring
  have hD2 : HasFDerivAt (fun v : ℝ × ℝ => v.1*Real.sqrt (1-v.2^2))
      (k • P + (-r*y/k) • Q) z := by
    apply (hP.fun_mul hRoot).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    change r*((-y/k)*Q v)+k*P v = k*P v+(-r*y/k)*Q v
    ring
  let D := (r • Q + y • P).prod (k • P + (-r*y/k) • Q)
  have hD : HasFDerivAt (fun v : ℝ × ℝ => (v.1*v.2,v.1*Real.sqrt (1-v.2^2))) D z :=
    hD1.prodMk hD2
  let B := Module.Basis.finTwoProd ℝ
  have hL : D.toLinearMap = Matrix.toLin B B !![y,r;k,(-r*y/k)] := by
    rw [Matrix.toLin_finTwoProd]
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · change r*v.2+y*v.1 = y*v.1+r*v.2
      exact add_comm _ _
    · rfl
  have hDet : D.toLinearMap.det = -r/k := by
    rw [hL,← LinearMap.det_toMatrix B,LinearMap.toMatrix_toLin,Matrix.det_fin_two_of]
    have hUnit : y^2+k^2=1 := by
      change y^2+(Real.sqrt (1-y^2))^2=1
      rw [Real.sq_sqrt hsq.le]
      ring
    calc
      _ = -r*(y^2+k^2)/k := by field_simp [hk.ne']; ring
      _ = _ := by rw [hUnit,mul_one]
  refine ⟨D,hD,hDet,?_⟩
  rw [hDet,abs_div,abs_neg,abs_of_pos hr,abs_of_pos hk]

end TuranConvex
