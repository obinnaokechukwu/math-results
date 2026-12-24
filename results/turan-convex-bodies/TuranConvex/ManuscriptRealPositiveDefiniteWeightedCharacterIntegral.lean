module
public import TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
import all TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TuranConvex.ManuscriptFiniteSamplePositiveKernelIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ComplexConjugate BigOperators

namespace TuranConvex

public theorem manuscript_real_positive_definite_weighted_character_integral
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (hf0 : f 0 = 1)
    (hPD : ManuscriptRealPositiveDefinite f)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ∫ p, ((f (p.1-p.2) : ℂ)*
      Complex.exp ((↑(-inner ℝ (p.1-p.2) ξ) : ℂ)*Complex.I)).re ∂(μ.prod μ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let a := fun x : E => Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)
  let K := fun p : E × E => ((f (p.1-p.2) : ℂ)*a (p.1-p.2)).re
  have hA : ∀ x y, a x * conj (a y) = a (x-y) := by
    intro x y
    dsimp [a]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [inner_sub_left,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg,Complex.ofReal_sub,map_neg]
    ring
  have hAm : Continuous a := by dsimp [a]; fun_prop
  have hKm : StronglyMeasurable K := by
    have h := (Complex.continuous_ofReal.comp (hf.comp (continuous_fst.sub continuous_snd))).mul
      (hAm.comp (continuous_fst.sub continuous_snd))
    exact (Complex.continuous_re.comp h).stronglyMeasurable
  have hAbs := (manuscript_real_positive_definite_even_abs_le_one f hPD hf0).2
  have hKbound (p : E × E) : ‖K p‖ ≤ 1 := by
    change ‖((f (p.1-p.2) : ℂ)*a (p.1-p.2)).re‖ ≤ 1
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,
      show ‖a (p.1-p.2)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
    exact hAbs _
  have hKD (x : E) : K (x,x) = 1 := by
    change ((f (x-x) : ℂ) * Complex.exp ((↑(-inner ℝ (x-x) ξ) : ℂ)*Complex.I)).re = _
    simp only [sub_self,hf0,inner_zero_left,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
      Complex.ofReal_one,mul_one,Complex.one_re]
  have hKP (n : ℕ) (pts : Fin n → E) : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, K (pts i,pts j) := by
    unfold ManuscriptRealPositiveDefinite at hPD
    have H := (hPD n pts (fun i => a (pts i))).2
    change 0 ≤ (∑ i : Fin n, ∑ j : Fin n,
      a (pts i)*conj (a (pts j))*(f (pts i-pts j) : ℂ)).re at H
    let G := fun (i j : Fin n) => a (pts i)*conj (a (pts j))*(f (pts i-pts j) : ℂ)
    have hEq : (∑ i : Fin n, ∑ j : Fin n, K (pts i,pts j)) =
        Complex.reCLM (∑ i : Fin n, ∑ j : Fin n, G i j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      change K (pts i,pts j) = (a (pts i)*conj (a (pts j))*(f (pts i-pts j) : ℂ)).re
      rw [hA]
      exact congrArg Complex.re (mul_comm _ _)
    rw [hEq]
    exact H
  exact manuscript_finite_sample_positive_kernel_integral μ K hKm 1 1 hKbound hKD hKP

end TuranConvex
