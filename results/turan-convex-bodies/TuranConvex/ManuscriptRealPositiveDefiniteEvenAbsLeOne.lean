module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped BigOperators ComplexConjugate

namespace TuranConvex

public def ManuscriptRealPositiveDefinite {E : Type*} [AddGroup E] (f : E → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → E) (c : Fin n → ℂ),
    let Q := ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * (f (x i - x j) : ℂ)
    Q.im = 0 ∧ 0 ≤ Q.re

public theorem manuscript_real_positive_definite_even_abs_le_one
    {E : Type*} [AddGroup E] (f : E → ℝ) (hPD : ManuscriptRealPositiveDefinite f)
    (hf0 : f 0 = 1) :
    Function.Even f ∧ ∀ x, |f x| ≤ 1 := by
  have even : Function.Even f := by
    intro x
    have H := (hPD 2 ![x,0] ![Complex.I,1]).1
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,sub_self,sub_zero,zero_sub,
      hf0,Complex.ofReal_one,map_one,Complex.conj_I,Complex.add_im,Complex.mul_im,Complex.mul_re,
      Complex.neg_im,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
      Complex.one_im,Complex.I_re,Complex.I_im] at H
    linarith only [H]
  refine ⟨even,?_⟩
  intro x
  have HU := (hPD 2 ![x,0] ![1,-1]).2
  have HL := (hPD 2 ![x,0] ![1,1]).2
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,sub_self,sub_zero,zero_sub,
    hf0,even x,Complex.ofReal_one,map_one,map_neg,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.neg_im,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
    Complex.one_im] at HU HL
  exact abs_le.mpr ⟨by linarith only [HL],by linarith only [HU]⟩

end TuranConvex
