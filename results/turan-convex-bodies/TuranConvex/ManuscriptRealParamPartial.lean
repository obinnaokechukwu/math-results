module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

open scoped ContDiff
namespace TuranConvex

/-- The actual derivative with respect to the first real parameter of
a jointly smooth family. This fixed operator keeps the angular and
cap-scale variables instead of choosing one-dimensional coefficients
independently for each direction. -/
@[expose] public noncomputable def manuscriptRealParamPartial
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × E → F) (p : ℝ × E) : F :=
  fderiv ℝ f p (1,0)

public theorem manuscript_real_param_partial_contDiff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ∞ω)
    (f : ℝ × E → F) (hf : ContDiff ℝ (n+1) f) :
    ContDiff ℝ n (manuscriptRealParamPartial f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

public theorem manuscript_real_param_partial_eq_deriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × E → F) (s : ℝ) (p : E)
    (hf : DifferentiableAt ℝ f (s,p)) :
    manuscriptRealParamPartial f (s,p)=deriv (fun x : ℝ => f (x,p)) s := by
  let L : ℝ →L[ℝ] ℝ × E := (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)
  let A := fun x : ℝ => L x+((0:ℝ),p)
  have hA : A = (fun x : ℝ => (x,p)) := by
    funext x
    change (x+0,(0:E)+p)=(x,p)
    rw [add_zero,zero_add]
  have hD : HasFDerivAt A L s := L.hasFDerivAt.add_const _
  rw [hA] at hD
  have hD' : HasDerivAt (fun x : ℝ => (x,p)) (1,0) s := hD.hasDerivAt
  have hF : HasFDerivAt f (fderiv ℝ f (s,p)) ((fun x : ℝ => (x,p)) s) := hf.hasFDerivAt
  exact (hF.comp_hasDerivAt s hD').deriv.symm

end TuranConvex
