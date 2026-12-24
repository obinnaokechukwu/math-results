module
public import TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
import all TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open MeasureTheory
open scoped ComplexConjugate BigOperators

namespace TuranConvex

public theorem manuscript_real_autocorrelation_positive_definite
    {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : MemLp g 2 volume) :
    ManuscriptRealPositiveDefinite (fun t =>
      (compareShapeVariation_literalAutocorrelation (fun x => (g x : ℂ)) t).re) := by
  classical
  unfold ManuscriptRealPositiveDefinite
  intro n x c
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let R := compareShapeVariation_literalAutocorrelation (fun x => (g x : ℂ))
  let U := fun (i : Fin n) (y : E) => c i * (g (y+x i) : ℂ)
  have hShift (i : Fin n) : MemLp (fun y : E => g (y+x i)) 2 μ :=
    hg.comp_measurePreserving (measurePreserving_add_right μ (x i))
  have hUC (i : Fin n) : MemLp (U i) 2 μ := (hShift i).ofReal.const_mul (c i)
  have hP (i j : Fin n) : Integrable (fun y => U i y * conj (U j y)) μ :=
    (hUC i).integrable_mul (hUC j).star
  have hRreal (t : E) : ((R t).re : ℂ) = R t := by
    change (((∫ y : E, (g (y+t) : ℂ)*conj (g y : ℂ)).re : ℝ) : ℂ) =
      ∫ y : E, (g (y+t) : ℂ)*conj (g y : ℂ)
    simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]
  have hRPair (i j : Fin n) : (∫ y, U i y*conj (U j y) ∂μ) =
      c i*conj (c j)*R (x i-x j) := by
    let H := fun y : E => (g (y+(x i-x j)) : ℂ)*conj (g y : ℂ)
    let T := MeasurableEquiv.addRight (x j)
    have hT : MeasurePreserving T μ μ := measurePreserving_add_right μ (x j)
    have Hprod : (fun y : E => U i y*conj (U j y)) =
        fun y => (c i*conj (c j)) * H (T y) := by
      funext y
      have hAdd : (y+x j)+(x i-x j) = y+x i := by abel
      change c i*(g (y+x i) : ℂ)*conj (c j*(g (y+x j) : ℂ)) =
        (c i*conj (c j))*((g ((y+x j)+(x i-x j)) : ℂ)*conj (g (y+x j) : ℂ))
      rw [hAdd,map_mul]
      ring
    rw [Hprod,integral_const_mul,hT.integral_comp' H]
    rfl
  change (∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*((R (x i-x j)).re : ℂ)).im = 0 ∧
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*((R (x i-x j)).re : ℂ)).re
  simp only [hRreal,← hRPair]
  have H : (∫ y : E, ∑ i : Fin n, ∑ j : Fin n, U i y*conj (U j y) ∂μ) =
      ∑ i : Fin n, ∑ j : Fin n, ∫ y, U i y*conj (U j y) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hP i j))]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hP i j))
  rw [← H]
  have Hprod (y : E) : (∑ i : Fin n, ∑ j : Fin n, U i y*conj (U j y)) =
      ((‖∑ i : Fin n, U i y‖^2 : ℝ) : ℂ) := by
    calc
      _ = ∑ i : Fin n, U i y * ∑ j : Fin n, conj (U j y) :=
        Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
      _ = (∑ i : Fin n, U i y) * conj (∑ j : Fin n, U j y) := by
        rw [map_sum,Finset.sum_mul]
      _ = _ := (Complex.mul_conj' _).trans (Complex.ofReal_pow _ _).symm
  simp only [Hprod,integral_complex_ofReal,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨True.intro,integral_nonneg (fun _ => sq_nonneg _)⟩

end TuranConvex
