module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter
open scoped Topology BigOperators

namespace TuranConvex

public theorem manuscript_literal_line_Z_jet_formula
    (F a ψ : ℝ → ℂ) (hψ : AnalyticAt ℝ ψ 0) (h0 : ψ 0 = 1)
    (hu : AnalyticAt ℝ (fun t => a t - ψ t) 0)
    (hR : AnalyticAt ℝ (fun t => F t - (a t)^2 + (a t - ψ t)^2) 0)
    (n : ℕ) :
    let u := fun t => a t - ψ t
    let R := fun t => F t - (a t)^2 + (a t - ψ t)^2
    let v := fun t : ℝ => (ψ t)⁻¹
    let Z := fun t => (F t - (ψ t)^2) / (2 * ψ t)
    iteratedDeriv n Z 0 =
      iteratedDeriv n u 0 + (2 : ℂ)⁻¹ *
        ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) *
          iteratedDeriv i R 0 * iteratedDeriv (n-i) v 0 := by
  intro u R v Z
  have hne : ψ 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  have hv : AnalyticAt ℝ v 0 := hψ.inv hne
  have hEq : Z =ᶠ[𝓝 0] (fun t => u t + (2 : ℂ)⁻¹ * (R t * v t)) := by
    filter_upwards [hψ.continuousAt.eventually_ne hne] with t ht
    change (F t - (ψ t)^2) / (2 * ψ t) =
      (a t - ψ t) + (2 : ℂ)⁻¹ * ((F t - (a t)^2 + (a t - ψ t)^2) * (ψ t)⁻¹)
    field_simp [ht]
    ring
  have huD : ContDiffAt ℝ (n : ℕ) u 0 := hu.contDiffAt
  have hRD : ContDiffAt ℝ (n : ℕ) R 0 := hR.contDiffAt
  have hvD : ContDiffAt ℝ (n : ℕ) v 0 := hv.contDiffAt
  have hM : ContDiffAt ℝ (n : ℕ) (fun t => (2 : ℂ)⁻¹ * (R t * v t)) 0 :=
    contDiffAt_const.mul (hRD.mul hvD)
  rw [hEq.iteratedDeriv_eq n,iteratedDeriv_fun_add huD hM,
    iteratedDeriv_const_mul_field,iteratedDeriv_fun_mul hRD hvD]

end TuranConvex
