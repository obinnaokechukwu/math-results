module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators ComplexConjugate

namespace TuranConvex

public theorem manuscript_boaskac_hermitian_laurent_real_on_unit_circle
    (n : ℕ) (a : ℤ → ℂ) (hSym : ∀ k, a (-k) = conj (a k))
    (z : ℂ) (hU : ‖z‖ = 1) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), a k * z^k).im = 0 := by
  have hz : z ≠ 0 := fun h => by rw [h,norm_zero] at hU; exact zero_ne_one hU
  have hConj : conj z = z⁻¹ := by
    apply mul_left_cancel₀ hz
    rw [Complex.mul_conj, ← Complex.sq_norm, hU, one_pow, Complex.ofReal_one,
      mul_inv_cancel₀ hz]
  let S := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hNeg (k : ℤ) (hk : k ∈ S) : -k ∈ S := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  apply Complex.conj_eq_iff_im.mp
  change conj (∑ k ∈ S, a k * z^k) = ∑ k ∈ S, a k * z^k
  rw [map_sum]
  refine Finset.sum_bij (fun k _ => -k) hNeg ?_ ?_ ?_
  · intro i _ j _ h
    exact neg_injective h
  · intro j hj
    exact ⟨-j,hNeg j hj,neg_neg j⟩
  · intro k _
    rw [map_mul, ← hSym k, map_zpow₀, hConj, inv_zpow, zpow_neg]

end TuranConvex
