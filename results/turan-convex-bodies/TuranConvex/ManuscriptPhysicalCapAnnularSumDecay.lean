module

public import TuranConvex.ManuscriptDyadicAnnularMajorantUniformPartialSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace TuranConvex

/-- The exact cap annuli are summable at the physical decay scale.
Here n=D−1, and p is one true term of the parameter-derivative
frequency polynomial. No approximation of the small annuli and no
asymptotic choice of a direction occurs. -/
public theorem manuscript_physical_cap_annular_sum_decay
    (n p : ℕ) (hn : 0<n) (t : ℝ) (ht : t≠0) (C : ℝ) (hC : 0≤C)
    (J : ℕ → ℂ) :
    let R := fun j : ℕ => (2/3:ℝ)*(1/2:ℝ)^j
    let M := p+n+1
    (∀ j : ℕ, ‖J j‖≤C*min 1 ((|t| * (R j)^2)⁻¹)^M) →
    ∀ N : ℕ, (Real.sqrt |t|)^n *
        (∑ j ∈ Finset.range N, (R j)^n*(|t| * (R j)^2)^p*‖J j‖) ≤
      C*(1/(1-(1/2:ℝ)^(n+2*p))+1/(1-(1/2:ℝ)^(n+2))) := by
  intro R M hJ N
  let s := Real.sqrt |t|
  let x := fun j => s*R j
  let a := n+2*p
  let b := n+2
  have hs : 0<s := Real.sqrt_pos.mpr (abs_pos.mpr ht)
  have hs₂ : s^2=|t| := Real.sq_sqrt (abs_nonneg _)
  have hR (j : ℕ) : 0<R j := mul_pos (by norm_num) (pow_pos (by norm_num) _)
  have hx (j : ℕ) : 0<x j := mul_pos hs (hR j)
  have hxa (j : ℕ) : (x j)^2=|t| * (R j)^2 := by
    change (s*R j)^2=_
    rw [mul_pow,hs₂]
  have hAB : 2*M=a+b := by dsimp [M,a,b]; omega
  have hPos (j : ℕ) : s^n*((R j)^n*(|t| * (R j)^2)^p*‖J j‖)=
      (x j)^a*‖J j‖ := by
    rw [← hxa,← pow_mul]
    change s^n*((R j)^n*(x j)^(2*p)*‖J j‖)=(x j)^(n+2*p)*‖J j‖
    rw [pow_add,show (x j)^n=s^n*(R j)^n by exact mul_pow _ _ _]
    ring
  have hMin (j : ℕ) : (x j)^a*min 1 (((x j)^2)⁻¹)^M=
      min ((x j)^a) (((x j)⁻¹)^b) := by
    have hPow : (x j)⁻¹ ^ (a+b) = (x j)⁻¹ ^ a * (x j)⁻¹ ^ b := pow_add _ _ _
    have hCancel : (x j)^a * (x j)⁻¹^a = 1 := by
      rw [← mul_pow,mul_inv_cancel₀ (hx j).ne',one_pow]
    rw [min_pow_of_nonneg (by norm_num : (0:ℝ)≤1) (inv_nonneg.mpr (pow_nonneg (hx j).le 2)) M,
      one_pow,mul_min_of_nonneg _ _ (pow_nonneg (hx j).le _),mul_one,← inv_pow,← pow_mul,hAB,
      hPow,← mul_assoc,hCancel,one_mul]
  have hTerm (j : ℕ) : s^n*((R j)^n*(|t| * (R j)^2)^p*‖J j‖)≤
      C*min ((x j)^a) (((x j)⁻¹)^b) := by
    rw [hPos]
    have hj := mul_le_mul_of_nonneg_left (hJ j) (pow_nonneg (hx j).le a)
    rw [← hxa,mul_left_comm ((x j)^a) C _,hMin] at hj
    exact hj
  have hD (j : ℕ) : x j=(s*(2/3))*(1/2:ℝ)^j := by
    change s*((2/3:ℝ)*(1/2:ℝ)^j)=_
    rw [mul_assoc]
  have hBound := manuscript_dyadic_annular_majorant_uniform_partial_sum
    (s*(2/3)) (mul_pos hs (by norm_num)) a b (by dsimp [a]; omega)
      (by dsimp [b]; omega) N
  change s^n*(∑ j ∈ Finset.range N, (R j)^n*(|t| * (R j)^2)^p*‖J j‖)≤_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range N, C*min ((x j)^a) (((x j)⁻¹)^b) :=
      Finset.sum_le_sum (fun j _ => hTerm j)
    _ = C*(∑ j ∈ Finset.range N, min ((x j)^a) (((x j)⁻¹)^b)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [hD] using hBound) hC

end TuranConvex
