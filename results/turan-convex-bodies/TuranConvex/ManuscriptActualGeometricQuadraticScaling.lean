module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- Exact homogeneity of the geometric quadratic coefficient on the
literal normalized angular law; only after cancellation can one replace
u_s=sF_s and its tangent gradient=sG_s. -/
public theorem manuscript_actual_geometric_quadratic_scaling
    {d : ℕ}
    (F : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (G : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → EuclideanSpace ℝ (Fin (d+1)))
    (s : ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let D : ℝ := (d+1:ℕ)
    D/2*(∫ θ, ‖s • G θ‖^2 ∂σ)
      -D^2*((∫ θ, (s*F θ)^2 ∂σ)-(∫ θ, s*F θ ∂σ)^2) =
    s^2*(D/2*(∫ θ, ‖G θ‖^2 ∂σ)
      -D^2*((∫ θ, (F θ)^2 ∂σ)-(∫ θ, F θ ∂σ)^2)) := by
  intro E μ σ D
  have hF : (fun θ => (s*F θ)^2) = fun θ => s^2*(F θ)^2 := by
    funext θ
    exact mul_pow _ _ _
  have hG : (fun θ => ‖s • G θ‖^2) = fun θ => s^2*‖G θ‖^2 := by
    funext θ
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hF,hG]
  simp only [integral_const_mul]
  ring

end TuranConvex
