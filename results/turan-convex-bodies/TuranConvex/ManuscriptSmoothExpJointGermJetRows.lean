module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import TuranConvex.ManuscriptExpJointCoeffSmoothFibres
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter
open scoped BigOperators ContDiff Topology
namespace TuranConvex

/-- The actual smooth exponential-frequency polynomial rows, with an
explicit germ transfer on each real parameter fibre. The witness comes
from the original checked joint recurrence, not an assumed jet identity. -/
public theorem manuscript_smooth_exp_joint_germ_jet_rows
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (b : ℝ × U → ℝ) (a : ℝ × U → ℂ)
    (hb : ∀ n : ℕ, ContDiff ℝ n b) (ha : ∀ n : ℕ, ContDiff ℝ n a) :
    ∃ C : ℕ → ℕ → ℝ × U → ℂ,
      (∀ j p n : ℕ, ContDiff ℝ n (C j p)) ∧
      ∀ (s : ℝ) (u : U) (z : ℂ) (j : ℕ) (F : ℝ → ℂ),
        (F =ᶠ[𝓝 s] fun v : ℝ => Complex.exp (z*Complex.ofReal (b (v,u)))*a (v,u)) →
        iteratedDeriv j F s =
          Complex.exp (z*Complex.ofReal (b (s,u)))*
            (∑ p ∈ Finset.range (j+1), z^p*C j p (s,u)) := by
  let C := manuscriptExpJointCoeff b a
  have hCoeff (j : ℕ) := manuscript_exp_joint_coeff_smooth_fibres b a hb ha j
  refine ⟨C,fun j p => (hCoeff j).1 p,?_⟩
  intro s u z j F hLocal
  let b₀ := fun v : ℝ => b (v,u)
  let A₀ := fun v : ℝ => a (v,u)
  have hLocal₀ : F =ᶠ[𝓝 s] (fun v : ℝ => Complex.exp (z*Complex.ofReal (b₀ v))*A₀ v) :=
    hLocal
  have hBs (n : ℕ) : ContDiff ℝ n b₀ := (hb n).comp (contDiff_id.prodMk contDiff_const)
  have hAs (n : ℕ) : ContDiff ℝ n A₀ := (ha n).comp (contDiff_id.prodMk contDiff_const)
  rw [(hLocal₀.iteratedDeriv j).eq_of_nhds,
    (manuscript_exponential_parameter_derivative_frequency_polynomial b₀ A₀ hBs hAs j).2.2 z s]
  apply congrArg (fun c : ℂ => Complex.exp (z*Complex.ofReal (b₀ s))*c)
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun r : ℂ => z^p*r) ((hCoeff j).2 p s u).symm

end TuranConvex
