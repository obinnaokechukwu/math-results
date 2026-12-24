module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

open Filter
open scoped Topology BigOperators

namespace TuranConvex

public theorem manuscript_scalar_reciprocal_jet_recurrence
    (ψ : ℝ → ℂ) (hψ : AnalyticAt ℝ ψ 0) (h0 : ψ 0 = 1) :
    let q := fun t : ℝ => (ψ t)⁻¹
    AnalyticAt ℝ q 0 ∧ q 0 = 1 ∧
      ∀ n : ℕ, iteratedDeriv (n+1) q 0 =
        -(∑ i ∈ Finset.range (n+1),
          ((n+1).choose i : ℂ) * iteratedDeriv i q 0 * iteratedDeriv (n+1-i) ψ 0) := by
  intro q
  have hne : ψ 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  have hq : AnalyticAt ℝ q 0 := hψ.inv hne
  have hq0 : q 0 = 1 := by
    change (ψ 0)⁻¹ = 1
    rw [h0,inv_one]
  have hProd : (fun t : ℝ => q t * ψ t) =ᶠ[𝓝 0] (fun _ => (1 : ℂ)) := by
    filter_upwards [hψ.continuousAt.eventually_ne hne] with t ht
    exact inv_mul_cancel₀ ht
  refine ⟨hq,hq0,?_⟩
  intro n
  have hz := hProd.iteratedDeriv_eq (n+1)
  rw [iteratedDeriv_const,ite_eq_right (Nat.succ_ne_zero n)] at hz
  have hqD : ContDiffAt ℝ (n+1 : ℕ) q 0 := hq.contDiffAt
  have hψD : ContDiffAt ℝ (n+1 : ℕ) ψ 0 := hψ.contDiffAt
  have hs := (iteratedDeriv_fun_mul hqD hψD).symm.trans hz
  rw [Finset.sum_range_succ] at hs
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero,h0,mul_one] at hs
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hs)

end TuranConvex
