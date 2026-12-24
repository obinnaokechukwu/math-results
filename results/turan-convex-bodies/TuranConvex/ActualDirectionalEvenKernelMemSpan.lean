module
public import TuranConvex.ActualEvenPolynomialBoundedSpan

open Set Metric
open scoped BigOperators
namespace TuranConvex

/-- Each true directional kernel section (θ·ω)^(2k) lies in the exact
even monomial restriction span V_k. The bound is literal polynomial
total degree, rather than a supplied angular orthogonality assumption. -/
public theorem actual_directional_even_kernel_mem_span
    (d k : ℕ) (ω : sphere (0:EuclideanSpace ℝ (Fin d)) 1)
    (s : ℕ → Finset C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ))
    (hs : ∀ m, ∀ a : Fin d → ℕ, (∑ i,a i)≤2*m →
      Even (∑ i,a i) → actual_sphere_monomial_map d a ∈ s m) :
    ∃ f ∈ Submodule.span ℝ (↑(s k) : Set C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ)),
      ∀ θ : sphere (0:EuclideanSpace ℝ (Fin d)) 1,
        f θ=(inner ℝ θ.val ω.val)^(2*k) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  let L : MvPolynomial (Fin d) ℝ := ∑ i:Fin d, MvPolynomial.C (ω.val i)*MvPolynomial.X i
  let P := L^(2*k)
  have hL : L.totalDegree≤1 := by
    dsimp only [L]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    calc
      _ ≤ (MvPolynomial.C (ω.val i) : MvPolynomial (Fin d) ℝ).totalDegree+
          (MvPolynomial.X i : MvPolynomial (Fin d) ℝ).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = 1 := by rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X,zero_add]
  have hP : P.totalDegree≤2*k :=
    (MvPolynomial.totalDegree_pow L (2*k)).trans (by simpa only [mul_one] using Nat.mul_le_mul_left (2*k) hL)
  have hEval (z : Fin d→ℝ) : MvPolynomial.eval z L=∑ i:Fin d,ω.val i*z i := by
    dsimp only [L]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  have he (z : Fin d→ℝ) : MvPolynomial.eval (fun i=>-z i) P=MvPolynomial.eval z P := by
    dsimp only [P]
    rw [map_pow,map_pow,hEval,hEval]
    have hNeg : (∑ i:Fin d,ω.val i*(-z i))=-(∑ i:Fin d,ω.val i*z i) := by
      simp_rw [mul_neg,Finset.sum_neg_distrib]
    rw [hNeg]
    exact ((even_two.mul_right k)).neg_pow _
  obtain ⟨f,hf,hEq⟩ := actual_even_polynomial_bounded_span d k P hP he s hs
  refine ⟨f,hf,?_⟩
  intro θ
  rw [hEq θ,show P=L^(2*k) from rfl,map_pow,hEval]
  congr 1

end TuranConvex
