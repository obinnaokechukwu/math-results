module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_actual_moment_Gram_action
    {d : ℕ} {I : Type*} [Fintype I]
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : Continuous χ) (hχS : HasCompactSupport χ)
    (Φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (hΦ : ∀ i, Continuous (Φ i))
    (c : I → ℝ) :
    let P := fun x => ∑ i, c i * Φ i x
    let V := fun x => χ x * P x
    let M := fun i j => ∫ x, χ x * Φ i x * Φ j x
    (∀ i, (∫ x, V x * Φ i x) = ∑ j, M i j * c j) ∧
      (∫ x, χ x * (P x)^2) = ∑ i, c i * (∑ j, M i j * c j) := by
  intro P V M
  have hP : Continuous P := continuous_finsetSum _ (fun i _ => continuous_const.mul (hΦ i))
  have hVC : Continuous V := hχ.mul hP
  have hVS : HasCompactSupport V := hχS.mul_right
  have hI (i j : I) : Integrable (fun x => χ x * Φ i x * Φ j x) :=
    ((hχ.mul (hΦ i)).mul (hΦ j)).integrable_of_hasCompactSupport
      (hχS.mul_right.mul_right)
  have hV (i : I) : Integrable (fun x => V x * Φ i x) :=
    (hVC.mul (hΦ i)).integrable_of_hasCompactSupport hVS.mul_right
  have hAct (i : I) : (∫ x, V x * Φ i x) = ∑ j, M i j * c j := by
    calc
      _ = ∫ x, ∑ j, (χ x * Φ i x * Φ j x) * c j := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by
          change (χ x * ∑ j, c j * Φ j x) * Φ i x = _
          rw [Finset.mul_sum,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring)
      _ = ∑ j, M i j * c j := by
        rw [integral_finsetSum _ (fun j _ => (hI i j).mul_const (c j))]
        simp only [integral_mul_const,M]
  refine ⟨hAct,?_⟩
  calc
    _ = ∫ x, ∑ i, c i * (V x * Φ i x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        change χ x * (P x)^2 = ∑ i, c i * ((χ x * P x) * Φ i x)
        rw [show (∑ i, c i * ((χ x * P x) * Φ i x)) =
            (χ x * P x) * P x from by
          change _ = (χ x * P x) * ∑ i, c i * Φ i x
          rw [Finset.mul_sum Finset.univ (fun i : I => c i * Φ i x) (χ x * P x)]
          apply Finset.sum_congr rfl
          intro i _
          ring]
        ring)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (hV i).const_mul (c i))]
      simp only [integral_const_mul,hAct]

end TuranConvex
