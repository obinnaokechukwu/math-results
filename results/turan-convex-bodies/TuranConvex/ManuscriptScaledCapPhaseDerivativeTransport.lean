module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology
namespace TuranConvex

/-- Exact lower derivative bound under the physical annulus rescaling
q(Rw)=ε+R² Φ(w). It is a local identity so the globally smooth
extension away from the true support has no effect on this bound. -/
public theorem manuscript_scaled_cap_phase_derivative_transport
    (q Φ : ℝ → ℝ) (R w ε d : ℝ) (hR : 0<R)
    (hQ : HasDerivAt q d (R*w)) (hD : (R*w)/4≤|d|)
    (hLocal : (fun x : ℝ => q (R*x)) =ᶠ[𝓝 w] fun x => ε+R^2*Φ x) :
    HasDerivAt Φ (d/R) w ∧ w/4≤|d/R| := by
  have hRlin : HasDerivAt (fun x : ℝ => R*x) R w :=
    hasDerivAt_const_mul (x := w) R
  have hComp : HasDerivAt (fun x : ℝ => q (R*x)) (d*R) w := hQ.comp w hRlin
  have hSub : HasDerivAt (fun x : ℝ => q (R*x)-ε) (d*R) w := hComp.sub_const ε
  have hAff : HasDerivAt (fun x : ℝ => (q (R*x)-ε)/(R^2)) ((d*R)/(R^2)) w := by
    simpa only [div_eq_mul_inv] using (HasDerivAt.mul_const hSub ((R^2)⁻¹))
  have hEq : (d*R)/(R^2)=d/R := by field_simp [hR.ne']
  rw [hEq] at hAff
  have hF : Φ=ᶠ[𝓝 w] (fun x : ℝ => (q (R*x)-ε)/(R^2)) := by
    filter_upwards [hLocal] with x hx
    change q (R*x)=ε+R^2*Φ x at hx
    rw [hx]
    field_simp [hR.ne']
    ring
  refine ⟨hAff.congr_of_eventuallyEq hF,?_⟩
  rw [abs_div,abs_of_pos hR]
  apply (le_div_iff₀ hR).mpr
  calc
    _ = (R*w)/4 := by ring
    _ ≤ _ := hD

end TuranConvex
