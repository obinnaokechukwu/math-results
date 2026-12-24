module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import TuranConvex.ManuscriptBoasKacFTAActualComplexRootProduct
import TuranConvex.ManuscriptBoasKacFejerHalfReciprocalMultiset
import TuranConvex.ManuscriptBoasKacFejerCentralCoefficient
import TuranConvex.ManuscriptBoasKacFejerActualReciprocalMultiplicity
import TuranConvex.ManuscriptBoasKacFejerPairedActualRootProduct
import TuranConvex.ManuscriptBoasKacFejerReciprocalProductSymbolicNormalization

open Polynomial
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_fejer_positive_hermitian_polynomial_factor
    (n : ℕ) (Q : ℂ[X]) (hQ₀ : Q ≠ 0) (hConst : Q.coeff 0 ≠ 0)
    (hdeg : Q.natDegree = 2*n)
    (hSelf : (Q.reflect (2*n)).map (starRingEnd ℂ) = Q)
    (hReal : ∀ z : ℂ, ‖z‖ = 1 → (Q.eval z * (z⁻¹)^n).im = 0)
    (hPos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (Q.eval z * (z⁻¹)^n).re) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ Q = p * (p.reflect n).map (starRingEnd ℂ) ∧
      (∑ j ∈ Finset.range (n+1), ‖p.coeff j‖ ^ 2) = (Q.coeff n).re ∧
      ∀ z : ℂ, ‖z‖ = 1 → Q.eval z * (z⁻¹)^n = (Complex.normSq (p.eval z) : ℂ) := by
  have hRootProduct := manuscript_actual_elementary_complex_polynomial_root_product Q hQ₀
  let _ : LinearOrder ℂ := LinearOrder.lift' (fun z : ℂ => toLex (z.re,z.im))
    (fun a b hab => Complex.ext
      (congrArg (fun q : Lex (ℝ × ℝ) => (ofLex q).1) hab)
      (congrArg (fun q : Lex (ℝ × ℝ) => (ofLex q).2) hab))
  let _ : DecidableEq ℂ := fun a b => LinearOrder.toDecidableEq a b
  let σ : ℂ ≃+* ℂ := starRingAut
  let τ (a : ℂ) := (σ a)⁻¹
  have hσ (a : ℂ) : σ (σ a) = a := star_star a
  have hτ : Function.Involutive τ := by
    intro a
    change (σ ((σ a)⁻¹))⁻¹ = a
    rw [map_inv₀,hσ,inv_inv]
  have hCount (a : ℂ) : Q.roots.count (τ a) = Q.roots.count a := by
    by_cases ha : a = 0
    · subst a
      simp only [τ,map_zero,inv_zero]
    · simp only [count_roots]
      exact (manuscript_fejer_reciprocal_root_multiplicity_eq σ (2*n) Q hσ hQ₀
        hdeg.le hSelf a ha).symm
  have hFixed (a : ℂ) (haFix : τ a = a) : Even (Q.roots.count a) := by
    rw [count_roots]
    by_cases ha : a = 0
    · subst a
      have hz : ¬ IsRoot Q 0 := fun h => hConst ((coeff_zero_eq_eval_zero Q).trans h)
      rw [rootMultiplicity_eq_zero hz]
      exact ⟨0,rfl⟩
    · have hConj : conj a ≠ 0 :=
        fun h => ha (σ.injective (h.trans (map_zero σ).symm))
      have hOne : a * conj a = 1 := by
        change (conj a)⁻¹ = a at haFix
        calc
          _ = (conj a)⁻¹ * conj a := congrArg (fun z : ℂ => z * conj a) haFix.symm
          _ = _ := inv_mul_cancel₀ hConj
      have hN : ‖a‖^2 = 1 := by
        have hre := congrArg Complex.re hOne
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.one_re, ← Complex.sq_norm] at hre
        exact hre
      have haU : ‖a‖ = 1 := by nlinarith only [hN,norm_nonneg a]
      have hNR : ¬ IsRoot Q a := by
        intro hR
        have hP := hPos a haU
        change Q.eval a = 0 at hR
        rw [hR,zero_mul,Complex.zero_re] at hP
        exact (lt_irrefl 0) hP
      rw [rootMultiplicity_eq_zero hNR]
      exact ⟨0,rfl⟩
  obtain ⟨S,hS⟩ := manuscript_fejer_choose_half_reciprocal_multiset τ hτ Q.roots hCount hFixed
  obtain ⟨q,lam,hq,hProd⟩ := manuscript_fejer_paired_actual_roots_give_reciprocal_product
    σ n Q hRootProduct hdeg hConst S hS
  obtain ⟨p,hp,hSymbolic,hCircle⟩ :=
    manuscript_fejer_normalize_actual_reciprocal_polynomial_product_symbolically
      n Q q lam hQ₀ hq.le hProd hReal (fun z hz => (hPos z hz).le)
  exact ⟨p,hp,hSymbolic,Turan.boas_fejer_central_coefficient p Q n hSymbolic,hCircle⟩

end TuranConvex
