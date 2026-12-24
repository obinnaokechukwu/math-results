module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped BigOperators

namespace TuranConvex

/-- A finite even coordinate word, averaged under an actual antipodal
measure, gives a polynomial in the squared latitude, with the correct
half-degree. Every coefficient is a genuine finite transverse moment. -/
public theorem manuscript_even_transverse_word_latitude_polynomial
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (N : Ω → Ω) (hN : MeasurePreserving N μ μ)
    (m : ℕ) (U : Fin (2*m) → ℝ) (V : Fin (2*m) → Ω → ℝ)
    (hV : ∀ i, Continuous (V i)) (hOdd : ∀ i ω, V i (N ω) = -V i ω) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ m ∧ ∀ y : ℝ, 0 ≤ 1-y^2 →
      Q.eval (y^2) = ∫ ω, ∏ i : Fin (2*m), (y*U i+Real.sqrt (1-y^2)*V i ω) ∂μ := by
  classical
  let J := Finset (Fin (2*m))
  let W := fun j : J => fun ω : Ω => ∏ i ∈ jᶜ, V i ω
  let A := fun j : J => (∏ i ∈ j, U i) * (∫ ω, W j ω ∂μ)
  let Z := fun j : J =>
    if jᶜ.card % 2 = 0 then
      Polynomial.C (A j) * (Polynomial.X : Polynomial ℝ)^(j.card/2) *
        (1-Polynomial.X)^(jᶜ.card/2) else 0
  let Q := ∑ j : J, Z j
  have hSize (j : J) : j.card + jᶜ.card = 2*m := by
    simpa only [Fintype.card_fin] using Finset.card_add_card_compl j
  have hPar (j : J) (hj : jᶜ.card % 2 = 0) :
      2*(j.card/2) = j.card ∧ 2*(jᶜ.card/2) = jᶜ.card ∧
        j.card/2+jᶜ.card/2 = m := by
    have hh := hSize j
    omega
  have hW (j : J) : Continuous (W j) :=
    continuous_finsetProd _ (fun i _ => hV i)
  have hInt (j : J) : Integrable (W j) μ :=
    (hW j).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hZero (j : J) (hj : jᶜ.card % 2 ≠ 0) : ∫ ω, W j ω ∂μ = 0 := by
    have hI : Odd jᶜ.card := Nat.odd_iff.mpr (by omega)
    have hFlip (ω : Ω) : W j (N ω) = -W j ω := by
      change (∏ i ∈ jᶜ, V i (N ω)) = -(∏ i ∈ jᶜ, V i ω)
      calc
        _ = ∏ i ∈ jᶜ, (-1:ℝ) * V i ω := by
          apply Finset.prod_congr rfl
          intro i _
          exact (hOdd i ω).trans (neg_one_mul _).symm
        _ = (-1:ℝ)^jᶜ.card * ∏ i ∈ jᶜ, V i ω := by rw [Finset.prod_mul_distrib,Finset.prod_const]
        _ = _ := by rw [hI.neg_one_pow,neg_one_mul]
    have hg : AEStronglyMeasurable (W j) (Measure.map N μ) := by
      rw [hN.map_eq]
      exact (hW j).measurable.aestronglyMeasurable
    have hEq : (∫ ω, W j (N ω) ∂μ) = ∫ ω, W j ω ∂μ := by
      rw [← integral_map hN.measurable.aemeasurable hg, hN.map_eq]
    have hNeg : (∫ ω, W j (N ω) ∂μ) = -(∫ ω, W j ω ∂μ) := by
      simp only [hFlip,integral_neg]
    linarith only [hEq,hNeg]
  have hXdeg : (1-(Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le_of_le (show (1:Polynomial ℝ).natDegree ≤ 1 by rw [Polynomial.natDegree_one]; exact Nat.zero_le _)
      Polynomial.natDegree_X.le).trans_eq (max_self _)
  refine ⟨Q,?_ ,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    by_cases h : jᶜ.card % 2 = 0
    · simp only [Z,ite_eq_left h]
      have hD₁ : (Polynomial.C (A j) * (Polynomial.X : Polynomial ℝ)^(j.card/2)).natDegree ≤ j.card/2 := by
        exact (Polynomial.natDegree_mul_le_of_le (show (Polynomial.C (A j)).natDegree ≤ 0 by rw [Polynomial.natDegree_C])
          (Polynomial.natDegree_X_pow_le (j.card/2))).trans_eq (zero_add _)
      have hD₂ : ((1-Polynomial.X : Polynomial ℝ)^(jᶜ.card/2)).natDegree ≤ jᶜ.card/2 :=
        (Polynomial.natDegree_pow_le_of_le _ hXdeg).trans_eq (Nat.mul_one _)
      exact (Polynomial.natDegree_mul_le_of_le hD₁ hD₂).trans_eq (hPar j h).2.2
    · simp only [Z,ite_eq_right h,Polynomial.natDegree_zero,Nat.zero_le]
  · intro y hy
    let k := Real.sqrt (1-y^2)
    let B := fun j : J => y^j.card * k^jᶜ.card * (∏ i ∈ j, U i)
    have hPoint (ω : Ω) : (∏ i : Fin (2*m), (y*U i+k*V i ω)) = ∑ j : J, B j * W j ω := by
      rw [Fintype.prod_add]
      apply Finset.sum_congr rfl
      intro j _
      simp only [B,W,Finset.prod_mul_distrib,Finset.prod_const]
      ring
    have hRow (j : J) : (Z j).eval (y^2) = B j * (∫ ω, W j ω ∂μ) := by
      by_cases h : jᶜ.card % 2 = 0
      · obtain ⟨h₁,h₂,_⟩ := hPar j h
        have hy' : y^j.card = (y^2)^(j.card/2) := by rw [← pow_mul,h₁]
        have hk : k^jᶜ.card = (1-y^2)^(jᶜ.card/2) := by
          rw [← Real.sq_sqrt hy,← pow_mul,h₂]
        simp only [Z,ite_eq_left h,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
          Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_one,B,A,hy',hk]
        ring
      · simp only [Z,ite_eq_right h,Polynomial.eval_zero,hZero j h,mul_zero]
    change Q.eval (y^2) = ∫ ω, ∏ i : Fin (2*m), (y*U i+k*V i ω) ∂μ
    calc
      _ = ∑ j : J, (Z j).eval (y^2) := Polynomial.eval_finsetSum _ _ _
      _ = ∑ j : J, B j * (∫ ω, W j ω ∂μ) :=
        Finset.sum_congr rfl (fun j _ => hRow j)
      _ = ∫ ω, ∑ j : J, B j * W j ω ∂μ := by
        rw [integral_finsetSum _ (fun j _ => (hInt j).const_mul (B j))]
        apply Finset.sum_congr rfl
        intro j _
        exact (integral_const_mul _ _).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun ω => (hPoint ω).symm)

end TuranConvex
