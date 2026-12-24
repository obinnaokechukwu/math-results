module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Metric Set
open scoped InnerProductSpace

namespace TuranConvex

/-- The support function used verbatim in the quotient-line and Γ modules.
The two manuscript ball inclusions imply literal bounds on the unit sphere;
compactness sharpens the ambient continuity to a 2-Lipschitz statement. -/
public theorem manuscript_actual_comparison_support_bounds {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hBottom : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ K)
    (hTop : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) 2) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    Continuous h ∧ ∀ θ, (1/2 : ℝ) ≤ h θ ∧ h θ ≤ 2 := by
  intro E h
  let H (u : E) := sSup ((fun y => inner ℝ u y) '' K)
  have hK0 : (0 : E) ∈ K := hBottom (mem_closedBall_self (by norm_num))
  have hKne : K.Nonempty := ⟨0,hK0⟩
  have hBd (u : E) : BddAbove ((fun y => inner ℝ u y) '' K) :=
    (hK.image (continuous_const.inner continuous_id)).bddAbove
  have hY (y : E) (hy : y ∈ K) : ‖y‖ ≤ 2 := by
    simpa only [mem_closedBall, dist_zero_right] using hTop hy
  have hLe (u v : E) : H u ≤ H v + 2*‖u-v‖ := by
    apply csSup_le (hKne.image _)
    rintro _ ⟨y,hy,rfl⟩
    have hyV : inner ℝ v y ≤ H v := le_csSup (hBd v) ⟨y,hy,rfl⟩
    have hdiff : inner ℝ (u-v) y ≤ 2*‖u-v‖ := by
      exact (le_abs_self _).trans ((abs_real_inner_le_norm (u-v) y).trans
        ((mul_le_mul_of_nonneg_left (hY y hy) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    have hlin : inner ℝ (u-v) y = inner ℝ u y - inner ℝ v y := inner_sub_left _ _ _
    linarith only [hyV,hdiff,hlin]
  have hLip : LipschitzWith 2 H := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, dist_eq_norm]
    change |H u-H v| ≤ 2*‖u-v‖
    have huv := hLe u v
    have hvu := hLe v u
    rw [norm_sub_rev v u] at hvu
    exact abs_le.mpr ⟨by linarith only [hvu],by linarith only [huv]⟩
  refine ⟨hLip.continuous.comp continuous_subtypeVal, fun θ => ⟨?_,?_⟩⟩
  · have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    have hm : (1/2 : ℝ) • (θ : E) ∈ K := by
      apply hBottom
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num), hθ, mul_one]
    have hi : inner ℝ (θ : E) ((1/2 : ℝ) • (θ : E)) = 1/2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one]
    rw [← hi]
    exact le_csSup (hBd ↑θ) ⟨_,hm,rfl⟩
  · have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    apply csSup_le (hKne.image _)
    rintro _ ⟨y,hy,rfl⟩
    exact (le_abs_self _).trans ((abs_real_inner_le_norm (θ : E) y).trans (by
      rw [hθ, one_mul]
      exact hY y hy))

end TuranConvex
