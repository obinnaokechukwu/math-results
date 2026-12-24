module
public import TuranConvex.ManuscriptEvenWordMonomialAndInnerPower
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_actual_even_word_directional_moment_integral
    {d n N : ℕ} (e : EuclideanSpace ℝ (Fin d))
    (g : (Fin n → Fin d) → ManuscriptEvenMultiIndex d N)
    (hg : ∀ s i, ((g s).val i : ℕ) = ((Finset.univ : Finset (Fin n)).filter
      (fun j => s j = i)).card)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (hV : Continuous V) (hVC : HasCompactSupport V)
    (m : ManuscriptEvenMultiIndex d N → ℝ)
    (hm : ∀ α, (∫ x, V x * manuscript_even_coordinate_monomial α x) = m α) :
    (∫ x, V x * (inner ℝ e x)^n) =
      ∑ s : Fin n → Fin d, m (g s) * (∏ j : Fin n, e.ofLp (s j)) := by
  let X := fun (s : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin d)) =>
    ∏ j : Fin n, x.ofLp (s j)
  let E := fun (s : Fin n → Fin d) => X s e
  have hXC (s : Fin n → Fin d) : Continuous (X s) := by
    dsimp only [X]
    apply continuous_finsetProd
    intro j _
    exact (EuclideanSpace.proj (s j) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
  have hI (s : Fin n → Fin d) : Integrable (fun x => V x * X s x) :=
    (hV.mul (hXC s)).integrable_of_hasCompactSupport
      (hVC.mul_right : HasCompactSupport (V * X s))
  have hM (s : Fin n → Fin d) : (∫ x, V x * X s x) = m (g s) := by
    have hEq : X s = manuscript_even_coordinate_monomial (g s) :=
      funext (manuscript_word_product_eq_even_monomial s (g s) (hg s))
    rw [hEq]
    exact hm (g s)
  calc
    _ = ∫ x, ∑ s : Fin n → Fin d, (V x * X s x) * E s := by
      refine integral_congr_ae (ae_of_all _ (fun x => ?_))
      change V x * (inner ℝ e x)^n = ∑ s : Fin n → Fin d, V x * X s x * E s
      have hExpand : (inner ℝ e x)^n = ∑ s : Fin n → Fin d, E s * X s x :=
        manuscript_real_euclidean_inner_power_eq_word_sum e x n
      rw [hExpand, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by ac_rfl)
    _ = ∑ s : Fin n → Fin d, ∫ x, (V x * X s x) * E s :=
      integral_finsetSum _ (fun s _ => (hI s).mul_const _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [integral_mul_const, hM s]

end TuranConvex
