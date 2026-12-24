module
public import TuranConvex.ManuscriptEvenMonomialNonzeroOnInnerBall
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Ring.Parity

open scoped BigOperators ContDiff

namespace TuranConvex

public theorem manuscript_even_coordinate_monomial_smooth_even
    {d N : ℕ} (α : ManuscriptEvenMultiIndex d N) :
    ContDiff ℝ ∞ (manuscript_even_coordinate_monomial α) ∧
      Function.Even (manuscript_even_coordinate_monomial α) := by
  constructor
  · unfold manuscript_even_coordinate_monomial
    apply contDiff_prod
    intro i _
    have hC : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => x.ofLp i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff
    exact hC.pow _
  · intro x
    change (∏ i : Fin d, (-(x.ofLp i))^(α.val i : ℕ)) =
      ∏ i : Fin d, (x.ofLp i)^(α.val i : ℕ)
    have he : Even (∑ i : Fin d, (α.val i : ℕ)) :=
      even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero α.property.2)
    calc
      _ = ∏ i : Fin d, ((-1 : ℝ) * (x.ofLp i))^(α.val i : ℕ) := by simp only [neg_one_mul]
      _ = (-1 : ℝ)^(∑ i : Fin d, (α.val i : ℕ)) *
          ∏ i : Fin d, (x.ofLp i)^(α.val i : ℕ) := by
        simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      _ = _ := by rw [he.neg_one_pow,one_mul]

end TuranConvex
