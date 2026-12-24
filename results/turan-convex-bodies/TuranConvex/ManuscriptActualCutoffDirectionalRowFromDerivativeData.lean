module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open Set Metric Filter
open scoped Topology
namespace TuranConvex

/-- The actual physical directional derivative row from the literal gauge
and scalar cutoff derivative data. The phase and all signs are unchanged. -/
public theorem manuscript_actual_cutoff_directional_row_from_derivative_data
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (T : E → E)
    (hGaugeEq : ∀ x : E, gauge K (T x)=‖x‖)
    (h : E → ℝ)
    (hgd : ∀ x : E, x ≠ 0 →
      let u := ‖x‖⁻¹ • x
      HasFDerivAt (gauge K) ((h u)⁻¹ • innerSL ℝ u) (T x))
    (θ : E) (hθN : ‖θ‖=1) (t ε : ℝ) :
    let ζ := Complex.I * Complex.ofReal (-t/h θ)
    let e := fun y : E => Complex.exp (ζ*Complex.ofReal (inner ℝ θ y))
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    let D := fun r : ℝ => ε⁻¹ * deriv Real.smoothTransition ((1-r)/ε)
    let F := fun y : E => e y * Complex.ofReal (C (gauge K y))
    Differentiable ℝ F →
    (∀ r : ℝ, HasDerivAt C (-D r) r) →
    ∀ x : E, x ≠ 0 →
      let u := ‖x‖⁻¹ • x
      fderiv ℝ F (T x) θ =
        e (T x) * (ζ*Complex.ofReal (C ‖x‖) -
          Complex.ofReal (D ‖x‖ * ((h u)⁻¹ * inner ℝ u θ))) := by
  intro ζ e C D F hFD hCD
  have hLine (y : E) : HasDerivAt (fun r : ℝ => y+r • θ) θ 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const θ).const_add y
  have hSelf : inner ℝ θ θ = 1 := by
    rw [real_inner_self_eq_norm_sq,hθN,one_pow]
  have hELine (y : E) :
      HasDerivAt (fun r : ℝ => e (y+r • θ)) (e y*ζ) 0 := by
    have hEq : (fun r : ℝ => inner ℝ θ (y+r • θ)) = fun r => inner ℝ θ y+r := by
      funext r
      rw [inner_add_right,real_inner_smul_right,hSelf,mul_one]
    have hR : HasDerivAt (fun r : ℝ => inner ℝ θ (y+r • θ)) 1 0 := by
      rw [hEq]
      exact (hasDerivAt_id (0:ℝ)).const_add _
    simpa only [e,zero_smul,add_zero,Complex.ofReal_one,mul_one] using
      (hR.ofReal_comp.const_mul ζ).cexp
  have hRow (x : E) (hx : x ≠ 0) :
      let u := ‖x‖⁻¹ • x
      fderiv ℝ F (T x) θ =
        e (T x) * (ζ*Complex.ofReal (C ‖x‖) -
          Complex.ofReal (D ‖x‖ * ((h u)⁻¹ * inner ℝ u θ))) := by
    intro u
    let y := T x
    let a := (h u)⁻¹ * inner ℝ u θ
    have hY : y+(0:ℝ) • θ = y := by rw [zero_smul,add_zero]
    have hG : HasFDerivAt (gauge K) ((h u)⁻¹ • innerSL ℝ u) (y+(0:ℝ) • θ) := by
      rw [hY]
      exact (hgd x hx)
    have hGComp : HasDerivAt ((gauge K) ∘ (fun r : ℝ => y+r • θ))
        (((h u)⁻¹ • innerSL ℝ u) θ) (0:ℝ) :=
      hG.comp_hasDerivAt (0:ℝ) (hLine y)
    have hGLine : HasDerivAt (fun r : ℝ => gauge K (y+r • θ)) a 0 := by
      change HasDerivAt ((gauge K) ∘ (fun r : ℝ => y+r • θ))
        (((h u)⁻¹ • innerSL ℝ u) θ) (0:ℝ)
      exact hGComp
    have hC' : HasDerivAt C (-D ‖x‖) (gauge K (y+(0:ℝ) • θ)) := by
      rw [hY,hGaugeEq]
      exact hCD _
    have hi := (hC'.comp 0 hGLine).ofReal_comp
    have hProd := (hELine y).mul hi
    have hLim : HasDerivAt (fun r : ℝ => F (y+r • θ))
        (e y * (ζ*Complex.ofReal (C ‖x‖) - Complex.ofReal (D ‖x‖*a))) 0 := by
      have hVal : C (gauge K (y+(0:ℝ) • θ)) = C ‖x‖ := by rw [hY,hGaugeEq]
      change HasDerivAt
        (fun r : ℝ => e (y+r • θ) * Complex.ofReal (C (gauge K (y+r • θ))))
        (e y*ζ*Complex.ofReal (C (gauge K (y+(0:ℝ) • θ))) +
          e (y+(0:ℝ) • θ)*Complex.ofReal ((-D ‖x‖)*a)) (0:ℝ) at hProd
      rw [hVal,hY] at hProd
      convert hProd using 1
      have hCast : Complex.ofReal ((-D ‖x‖)*a) = -Complex.ofReal (D ‖x‖*a) := by
        rw [neg_mul,Complex.ofReal_neg]
      rw [hCast]
      ring
    have hReal : HasDerivAt (fun r : ℝ => F (y+r • θ)) (fderiv ℝ F y θ) 0 := by
      have hd : HasFDerivAt F (fderiv ℝ F y) (y+(0:ℝ) • θ) := by
        rw [hY]
        exact (hFD y).hasFDerivAt
      exact hd.comp_hasDerivAt 0 (hLine y)
    exact hReal.unique hLim
  exact hRow

end TuranConvex
