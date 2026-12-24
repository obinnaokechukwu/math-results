module
public import TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
import all TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators ComplexConjugate

namespace TuranConvex

@[expose] public def ManuscriptComplexPositiveDefinite {E : Type*} [AddGroup E] (f : E → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → E) (c : Fin n → ℂ),
    let Q := ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * f (x i - x j)
    Q.im = 0 ∧ 0 ≤ Q.re

public theorem manuscript_complex_PD_real_part
    {E : Type*} [AddGroup E] (f : E → ℂ) (hPD : ManuscriptComplexPositiveDefinite f) :
    ManuscriptRealPositiveDefinite (fun x => (f x).re) := by
  intro n x c
  let T := fun g : E → ℂ => ∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*g (x i-x j)
  let A := T f
  let B : ℂ := ∑ i : Fin n, ∑ j : Fin n, conj (c i)*conj (conj (c j))* f (x i-x j)
  have hA : A.im = 0 ∧ 0 ≤ A.re := hPD n x c
  have hB : B.im = 0 ∧ 0 ≤ B.re := hPD n x (fun i => conj (c i))
  have hConj : conj B = T (fun t => conj (f t)) := by
    change conj (∑ i : Fin n, ∑ j : Fin n, conj (c i)*conj (conj (c j))*f (x i-x j)) =
      ∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*conj (f (x i-x j))
    simp only [map_sum,map_mul,Complex.conj_conj]
  have hEq : T (fun t => ((f t).re : ℂ)) = (2 : ℂ)⁻¹*(A+conj B) := by
    rw [hConj]
    change (∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*((f (x i-x j)).re : ℂ)) =
      (2 : ℂ)⁻¹*((∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*f (x i-x j)) +
      (∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*conj (f (x i-x j))))
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have H : (((f (x i-x j)).re : ℝ) : ℂ) =
        (2 : ℂ)⁻¹*(f (x i-x j)+conj (f (x i-x j))) := by
      rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
    rw [H]
    ring
  change (T (fun t => ((f t).re : ℂ))).im=0 ∧ 0≤(T (fun t => ((f t).re : ℂ))).re
  rw [hEq]
  have hTwo : (2 : ℂ)⁻¹ = Complex.ofReal ((2 : ℝ)⁻¹) := by
    calc
      _ = (Complex.ofReal (2 : ℝ))⁻¹ := by norm_num
      _ = _ := (Complex.ofReal_inv (2 : ℝ)).symm
  have hIm : (A + conj B).im = 0 := by
    simp only [Complex.add_im,Complex.conj_im,hA.1,hB.1,neg_zero,add_zero]
  have hRe : (A + conj B).re = A.re + B.re := by
    rw [Complex.add_re,Complex.conj_re]
  rw [hTwo]
  refine ⟨?_,?_⟩
  · rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hIm,mul_zero,zero_mul,add_zero]
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hRe]
    exact mul_nonneg (inv_nonneg.mpr zero_le_two) (add_nonneg hA.2 hB.2)

public theorem manuscript_complex_PD_im_odd
    {E : Type*} [AddGroup E] (f : E → ℂ) (hPD : ManuscriptComplexPositiveDefinite f)
    (hf0 : f 0 = 1) : Function.Odd (fun x => (f x).im) := by
  intro x
  have H := (hPD 2 ![x,0] ![1,1]).1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
    sub_zero, zero_sub, hf0, map_one, one_mul, Complex.add_im, Complex.one_im, zero_add,
    add_zero] at H
  change (f (-x)).im = -(f x).im
  linarith only [H]

end TuranConvex
