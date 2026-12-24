module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import TuranConvex.ManuscriptLatitudePoleControlToBallSlice
import TuranConvex.ManuscriptActualOddLatitudeTransferInversePhase
import TuranConvex.ManuscriptBallSliceFourierFinsetSum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option

open Set MeasureTheory Polynomial
open scoped BigOperators
namespace TuranConvex

/-- Combine the genuine odd p=0 primitive and all genuine p≥1
transferred terms into a single real polynomial in the original
boundary formula z⁻¹ Σ z^p I_p. No separate frequency-dependent
polynomial or division at zero is introduced. -/
public theorem manuscript_actual_finite_latitude_frequency_polynomial_to_ball_slice
    (m j D : ℕ)
    (Q₀ : Polynomial ℝ) (hQ₀ : 2*Q₀.natDegree≤D)
    (A : Fin j → Polynomial ℝ) (hD : ∀ p, (A p).natDegree≤D)
    (C : Fin j → ℝ)
    (hPole : ∀ p (y : ℝ), y∈Ioo (-1:ℝ) 1 → |(A p).eval y|≤C p*(1-y^2)^(p.val+1)) :
    let β : ℝ := ((m:ℝ)-1)/2
    ∃ R : Polynomial ℝ, R.natDegree≤D+2*j ∧ ∀ z : ℂ, z≠0 →
      z⁻¹*((∫ y in (-1:ℝ)..1, Complex.exp (z*(y:ℂ))*
        Complex.ofReal (y*(1-y^2)^β*Q₀.eval (y^2)))+
      ∑ p:Fin j, z^(p.val+1)*(∫ y in (-1:ℝ)..1, Complex.exp (z*(y:ℂ))*
        Complex.ofReal ((1-y^2)^β*(A p).eval y))) =
      ∫ y in (-1:ℝ)..1, Complex.exp (z*(y:ℂ))*Complex.ofReal ((1-y^2)^(β+1)*R.eval y) := by
  intro β
  classical
  have hβ : -1<β := by
    have hm : 0≤(m:ℝ) := Nat.cast_nonneg m
    dsimp only [β]
    linarith
  obtain ⟨R₀,hR₀,h0⟩ := manuscript_actual_odd_latitude_transfer_inverse_phase m Q₀
  choose R₁ hR₁ h1 using (fun p : Fin j =>
    manuscript_latitude_pole_control_to_ball_slice β hβ p.val (A p) (C p) (hPole p))
  let U : Option (Fin j) → Polynomial ℝ := fun i => match i with
    | none => R₀
    | some p => R₁ p
  have hb : 0≤β+1 := by linarith
  have hU (i : Option (Fin j)) (_hi : i∈Finset.univ) : (U i).natDegree≤D+2*j := by
    cases i with
    | none => exact hR₀.trans (hQ₀.trans (Nat.le_add_right _ _))
    | some p =>
      have hp : p.val<j := p.isLt
      have hdp := hD p
      have hdR := hR₁ p
      change (R₁ p).natDegree≤D+2*j
      omega
  obtain ⟨R,hR,hSumSlice⟩ := manuscript_ball_slice_fourier_finset_sum Finset.univ U (D+2*j) hU (β+1) hb
  refine ⟨R,hR,fun z hz => ?_⟩
  rw [← hSumSlice z,univ_option (Fin j),Finset.sum_insertNone]
  simp only [U]
  rw [h0 z,mul_add,Finset.mul_sum,←mul_assoc,inv_mul_cancel₀ hz,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [pow_succ',←mul_assoc,←mul_assoc,inv_mul_cancel₀ hz,one_mul,h1 p z]

end TuranConvex
