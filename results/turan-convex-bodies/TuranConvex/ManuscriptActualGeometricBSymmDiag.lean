module
public import TuranConvex.ManuscriptActualC1GeometricQDifference
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- Actual geometric bilinear form has the exact symmetry and diagonal
Q identity; both use the same true Haar probability. -/
public theorem manuscript_actual_geometric_B_symm_diag
    (d : ℕ)
    (F H : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→ℝ)
    (G J : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→EuclideanSpace ℝ (Fin (d+1))) :
    manuscript_actual_C1_geometric_B d F H G J=
      manuscript_actual_C1_geometric_B d H F J G ∧
    manuscript_actual_C1_geometric_B d F F G G=
      manuscript_actual_C1_geometric_Q d F G := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let S := sphere (0:E) 1
  let μ : Measure E := volume
  let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
  let D : ℝ := (d+1:ℕ)
  have hG : (∫ θ:S,inner ℝ (G θ) (J θ) ∂σ)=∫ θ:S,inner ℝ (J θ) (G θ) ∂σ :=
    integral_congr_ae (ae_of_all _ (fun θ=>real_inner_comm _ _))
  have hF : (∫ θ:S,F θ*H θ ∂σ)=∫ θ:S,H θ*F θ ∂σ :=
    integral_congr_ae (ae_of_all _ (fun θ=>mul_comm _ _))
  constructor
  · unfold manuscript_actual_C1_geometric_B
    change D/2*(∫ θ:S,inner ℝ (G θ) (J θ) ∂σ)-
      D^2*((∫ θ:S,F θ*H θ ∂σ)-(∫ θ:S,F θ ∂σ)*(∫ θ:S,H θ ∂σ))=
      D/2*(∫ θ:S,inner ℝ (J θ) (G θ) ∂σ)-
      D^2*((∫ θ:S,H θ*F θ ∂σ)-(∫ θ:S,H θ ∂σ)*(∫ θ:S,F θ ∂σ))
    rw [hG,hF]
    ring
  · unfold manuscript_actual_C1_geometric_B manuscript_actual_C1_geometric_Q
    simp_rw [real_inner_self_eq_norm_sq,pow_two]

end TuranConvex
