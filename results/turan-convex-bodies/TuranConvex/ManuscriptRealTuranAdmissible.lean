module
public import TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
import all TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
open scoped BigOperators ComplexConjugate

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace TuranConvex

@[expose] public def ManuscriptRealTuranAdmissible {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous f ∧ ManuscriptRealPositiveDefinite f ∧ f 0 = 1 ∧
    Function.support f ⊆ (2 : ℝ) • K

@[expose] public noncomputable def manuscriptRealTuranMasses {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {I | ∃ f, ManuscriptRealTuranAdmissible K f ∧ (∫ x, f x) = I}

@[expose] public noncomputable def manuscriptRealTuranValue {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (manuscriptRealTuranMasses K)

public theorem manuscript_turan_admissible_has_compact_support {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ManuscriptRealTuranAdmissible K f) :
    HasCompactSupport f :=
  (hK.image (continuous_const_smul (2 : ℝ))).of_isClosed_subset isClosed_closure
    (closure_minimal hf.2.2.2 (hK.image (continuous_const_smul (2 : ℝ))).isClosed)

public theorem manuscript_real_positive_definite_const_mul
    {E : Type*} [AddGroup E] {f : E → ℝ} (hf : ManuscriptRealPositiveDefinite f)
    (a : ℝ) (ha : 0 ≤ a) :
    ManuscriptRealPositiveDefinite (fun x => a*f x) := by
  intro n x c
  let Q := ∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*(f (x i-x j) : ℂ)
  unfold ManuscriptRealPositiveDefinite at hf
  have hQ := hf n x c
  have hScale :
      (∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*((a*f (x i-x j) : ℝ) : ℂ)) =
        (a : ℂ)*Q := by
    change _ = (a : ℂ)*(∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*(f (x i-x j) : ℂ))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_mul]
    ring
  change Q.im = 0 ∧ 0 ≤ Q.re at hQ
  change (∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*((a*f (x i-x j) : ℝ) : ℂ)).im = 0 ∧
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, c i*conj (c j)*((a*f (x i-x j) : ℝ) : ℂ)).re
  rw [hScale]
  refine ⟨?_,?_⟩
  · rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hQ.1,mul_zero,zero_mul,add_zero]
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg ha hQ.2

end TuranConvex
