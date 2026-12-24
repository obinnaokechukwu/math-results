module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptLiteralLineZJetFormula
import TuranConvex.ManuscriptLiteralLineZJetMajorantFromFormula

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_literal_line_matched_Taylor_error_bound
    (F a ψ v : ℝ → ℂ) (hψ : AnalyticAt ℝ ψ 0) (h0 : ψ 0 = 1)
    (hu : AnalyticAt ℝ (fun t => a t - ψ t) 0)
    (hR : AnalyticAt ℝ (fun t => F t - (a t)^2 + (a t - ψ t)^2) 0)
    (B C : ℝ) (hC : 0 ≤ C) (n : ℕ)
    (hRJ : ∀ i ≤ n, ‖iteratedDeriv i (fun t => F t - (a t)^2 + (a t - ψ t)^2) 0‖ ≤ 4^i * B)
    (hψJ : ∀ i ≤ n, ‖iteratedDeriv i (fun t : ℝ => (ψ t)⁻¹) 0‖ ≤ C^i)
    (hv : iteratedDeriv n v 0 = iteratedDeriv n (fun t => (F t-(ψ t)^2)/(2*ψ t)) 0) :
    ‖iteratedDeriv n (fun t => a t - ψ t) 0 - iteratedDeriv n v 0‖ ≤
       ‖(2 : ℂ)⁻¹‖ * ((4+C)^n * B) := by
  let U := iteratedDeriv n (fun t => a t - ψ t) 0
  let R := fun i => iteratedDeriv i (fun t => F t - (a t)^2 + (a t - ψ t)^2) 0
  let Q := fun i => iteratedDeriv i (fun t : ℝ => (ψ t)⁻¹) 0
  let S := (2 : ℂ)⁻¹ * ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) * R i * Q (n-i)
  have hZ : iteratedDeriv n (fun t => (F t-(ψ t)^2)/(2*ψ t)) 0 = U + S :=
    manuscript_literal_line_Z_jet_formula F a ψ hψ h0 hu hR n
  have hV : iteratedDeriv n v 0 = U + S := hv.trans hZ
  have hDiff : U - iteratedDeriv n v 0 = -S := by
    rw [hV,sub_add_eq_sub_sub,sub_self,zero_sub]
  change ‖U - iteratedDeriv n v 0‖ ≤ _
  rw [hDiff,norm_neg]
  have H := manuscript_literal_line_Z_jet_majorant_from_formula
    (0 : ℂ) R Q 0 B C hC n (le_of_eq (norm_zero : ‖(0 : ℂ)‖ = 0)) hRJ hψJ
  simpa only [S,zero_add] using H

end TuranConvex
