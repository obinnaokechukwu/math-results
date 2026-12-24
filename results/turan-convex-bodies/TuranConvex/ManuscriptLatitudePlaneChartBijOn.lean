module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

namespace TuranConvex

/-- Exact latitude chart from (full radius, axial latitude) to (axial
coordinate, positive transverse radius). This is the actual 2-dimensional
map whose Jacobian supplies the sphere's latitude power. -/
public theorem manuscript_latitude_plane_chart_bijOn :
    let U := Ioi (0:ℝ) ×ˢ Ioo (-1:ℝ) 1
    let V := (univ : Set ℝ) ×ˢ Ioi (0:ℝ)
    let F := fun z : ℝ × ℝ => (z.1*z.2, z.1*Real.sqrt (1-z.2^2))
    BijOn F U V := by
  intro U V F
  let G := fun z : ℝ × ℝ =>
    (Real.sqrt (z.1^2+z.2^2), z.1 / Real.sqrt (z.1^2+z.2^2))
  have hInfo (z : ℝ × ℝ) (hz : z ∈ U) : 0 < z.1 ∧ 0 < 1-z.2^2 := by
    rcases hz with ⟨hr,hy₀,hy₁⟩
    have hprod : 0 < (1-z.2)*(1+z.2) := mul_pos (sub_pos.mpr hy₁) (by linarith only [hy₀])
    exact ⟨hr,by nlinarith only [hprod]⟩
  have hF (z : ℝ × ℝ) (hz : z ∈ U) : F z ∈ V :=
    ⟨Set.mem_univ _, mul_pos (hInfo z hz).1 (Real.sqrt_pos.2 (hInfo z hz).2)⟩
  have hLeft (z : ℝ × ℝ) (hz : z ∈ U) : G (F z) = z := by
    obtain ⟨hr,hy⟩ := hInfo z hz
    have hrad : Real.sqrt ((z.1*z.2)^2+(z.1*Real.sqrt (1-z.2^2))^2) = z.1 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hy.le, ← mul_add]
      have he : z.2^2+(1-z.2^2) = 1 := by ring
      rw [he,mul_one,Real.sqrt_sq hr.le]
    apply Prod.ext hrad
    change (z.1*z.2) / Real.sqrt ((z.1*z.2)^2+(z.1*Real.sqrt (1-z.2^2))^2) = z.2
    rw [hrad]
    exact mul_div_cancel_left₀ z.2 hr.ne'
  have hRight (z : ℝ × ℝ) (hz : z ∈ V) : G z ∈ U ∧ F (G z) = z := by
    let r := Real.sqrt (z.1^2+z.2^2)
    have hb : 0 < z.2 := hz.2
    have hs : 0 < z.1^2+z.2^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hb 2)
    have hr : 0 < r := Real.sqrt_pos.2 hs
    have hrr : r^2 = z.1^2+z.2^2 := Real.sq_sqrt hs.le
    have hAbs : |z.1| < r := by
      by_contra! h
      have hb2 : 0 < z.2^2 := pow_pos hb 2
      have hh : r^2 ≤ |z.1|^2 := pow_le_pow_left₀ hr.le h 2
      rw [sq_abs] at hh
      linarith only [hh,hrr,hb2]
    have hy : |z.1/r| < 1 := by
      rw [abs_div, abs_of_pos hr, div_lt_one hr]
      exact hAbs
    have hGmem : G z ∈ U := ⟨hr, abs_lt.mp hy⟩
    have hSquare : 1-(z.1/r)^2 = (z.2/r)^2 := by
      field_simp [hr.ne']
      nlinarith only [hrr]
    have hSqrt : Real.sqrt (1-(z.1/r)^2) = z.2/r := by
      rw [hSquare,Real.sqrt_sq (div_nonneg hb.le hr.le)]
    refine ⟨hGmem, Prod.ext ?_ ?_⟩
    · change r*(z.1/r) = z.1
      rw [mul_comm, div_mul_cancel₀ _ hr.ne']
    · change r*Real.sqrt (1-(z.1/r)^2) = z.2
      rw [hSqrt, mul_comm, div_mul_cancel₀ _ hr.ne']
  refine ⟨hF,?_,?_⟩
  · intro x hx y hy hxy
    exact (hLeft x hx).symm.trans ((congrArg G hxy).trans (hLeft y hy))
  · intro y hy
    exact ⟨G y,(hRight y hy).1,(hRight y hy).2⟩

end TuranConvex
