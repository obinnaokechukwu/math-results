module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptUnitBallLiteralSupportAndRadius
import TuranConvex.ManuscriptActualOriginalSupportPositiveHomogeneous

open Set Metric

namespace TuranConvex

public theorem manuscript_original_euclidean_unit_ball_polar_eq (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let B := closedBall (0 : E) 1
    {y : E | sSup ((fun z : E => inner ℝ z y) '' B) ≤ 1} = B := by
  intro E B
  have hB : IsCompact B := isCompact_closedBall _ _
  have hCv : Convex ℝ B := convex_closedBall _ _
  have hSym : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    change -x ∈ closedBall (0 : E) 1
    rw [mem_closedBall,dist_zero_right,norm_neg]
    exact mem_closedBall_zero_iff.mp hx
  have hInt : (interior B).Nonempty :=
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩
  let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' B)
  have hHH := (manuscript_actual_original_support_positive_homogeneous B hB hCv hSym hInt).2.2
  have hHom (r : ℝ) (y : E) (hr : 0 ≤ r) : H (r • y) = r*H y := hHH r y hr
  have hU (θ : sphere (0 : E) 1) : H θ.val = 1 := by
    have hImage : ((fun z : E => inner ℝ z θ.val) '' B) =
        ((fun z : E => inner ℝ θ.val z) '' B) :=
      congrArg (fun f : E → ℝ => f '' B) (funext (fun z => real_inner_comm θ.val z))
    change sSup ((fun z : E => inner ℝ z θ.val) '' B) = 1
    rw [hImage]
    exact (manuscript_unit_ball_literal_support_and_radius θ).2
  have hNorm (y : E) : H y = ‖y‖ := by
    by_cases hy : y = 0
    · subst y
      simpa only [zero_smul,zero_mul,norm_zero] using hHom (0 : ℝ) (0 : E) le_rfl
    · let θ : sphere (0 : E) 1 :=
        ⟨‖y‖⁻¹ • y, by
          rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
      have hθ : ‖y‖ • θ.val = y := by
        change ‖y‖ • (‖y‖⁻¹ • y) = y
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),one_smul]
      calc
        H y = H (‖y‖ • θ.val) := congrArg H hθ.symm
        _ = ‖y‖*H θ.val := hHom _ _ (norm_nonneg _)
        _ = _ := by rw [hU, mul_one]
  ext y
  change H y ≤ 1 ↔ y ∈ closedBall (0 : E) 1
  rw [hNorm,mem_closedBall_zero_iff]

end TuranConvex
