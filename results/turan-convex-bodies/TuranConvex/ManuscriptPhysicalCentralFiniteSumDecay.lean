module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace TuranConvex

/-- Central oscillatory tail after finite frequency reconstruction.
At N=j+d integrations by parts each true coefficient cost |t|^p,
p≤j, is absorbed together with the target (sqrt |t|)^d. -/
public theorem manuscript_physical_central_finite_sum_decay
    (d j : ℕ) (t : ℝ) (ht : 1≤|t|) (B : ℕ → ℝ) (hB : ∀ p, 0≤B p)
    (J : ℕ → ℂ) :
    let z := Complex.I*Complex.ofReal (-t)
    (∀ p : ℕ, ‖J p‖≤B p*min 1 ((|t|⁻¹)^(j+d))) →
    (Real.sqrt |t|)^d * ‖∑ p ∈ Finset.range (j+1),z^p*J p‖ ≤
      ∑ p ∈ Finset.range (j+1), B p := by
  intro z hJ
  let x := |t|
  let s := Real.sqrt x
  have hx : 0<x := zero_lt_one.trans_le ht
  have hs : 0≤s := Real.sqrt_nonneg x
  have hSX : s≤x := by
    apply (sq_le_sq₀ hs hx.le).mp
    rw [show s^2=x from Real.sq_sqrt hx.le,pow_two]
    exact (one_mul x).symm.trans_le (mul_le_mul_of_nonneg_right ht hx.le)
  have hz : ‖z‖=x := by
    simp only [z,x,norm_mul,Complex.norm_I,Complex.norm_real,one_mul,Real.norm_eq_abs,abs_neg]
  have hTerm (p : ℕ) (hp : p∈Finset.range (j+1)) :
      s^d*‖z^p*J p‖≤B p := by
    have hp' : p≤j := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
    have hScale : s^d*x^p≤x^(j+d) := by
      calc
        _ ≤ x^d*x^p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hSX _) (pow_nonneg hx.le _)
        _ = x^(d+p) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ ht (by omega)
    have hMin : ‖J p‖≤B p*(x⁻¹)^(j+d) :=
      (hJ p).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (hB p))
    rw [norm_mul,norm_pow,hz,← mul_assoc]
    calc
      _ ≤ x^(j+d)*(B p*(x⁻¹)^(j+d)) :=
        mul_le_mul hScale hMin (norm_nonneg _) (pow_nonneg hx.le _)
      _ = B p*(x^(j+d)*(x⁻¹)^(j+d)) := by ring
      _ = _ := by rw [← mul_pow,mul_inv_cancel₀ hx.ne',one_pow,mul_one]
  calc
    _ ≤ s^d*(∑ p ∈ Finset.range (j+1), ‖z^p*J p‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hs _)
    _ = ∑ p ∈ Finset.range (j+1), s^d*‖z^p*J p‖ := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum hTerm

end TuranConvex
