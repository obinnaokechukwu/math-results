module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import TuranConvex.ManuscriptExpJointCoeffSmoothFibres
import TuranConvex.ManuscriptLocalAffinePhaseParameterDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter
open scoped BigOperators ContDiff Topology
namespace TuranConvex

/-- Smooth joint frequency coefficients transferred to a fixed real-parameter
fibre with a locally affine phase. Neither the geometry nor estimates on the
frequency are assumptions of this scalar identity. -/
public theorem manuscript_smooth_exp_joint_affine_germ_jet_rows
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (b : ℝ × U → ℝ) (a : ℝ × U → ℂ)
    (hb : ∀ n : ℕ, ContDiff ℝ n b) (ha : ∀ n : ℕ, ContDiff ℝ n a) :
    ∃ C : ℕ → ℕ → ℝ × U → ℂ,
      (∀ j p n : ℕ, ContDiff ℝ n (C j p)) ∧
      ∀ (s : ℝ) (u : U) (ε scale : ℝ) (z : ℂ) (j : ℕ)
        (q : ℝ → ℝ) (A : ℝ → ℂ),
        (q =ᶠ[𝓝 s] fun v : ℝ => ε + scale * b (v,u)) →
        (A =ᶠ[𝓝 s] fun v : ℝ => a (v,u)) →
        iteratedDeriv j (fun v : ℝ => Complex.exp (z * Complex.ofReal (q v)) * A v) s =
          Complex.exp (z * Complex.ofReal ε) *
            (Complex.exp ((z * Complex.ofReal scale) * Complex.ofReal (b (s,u))) *
              (∑ p ∈ Finset.range (j+1), (z * Complex.ofReal scale)^p * C j p (s,u))) := by
  let C := manuscriptExpJointCoeff b a
  have hCoeff (j : ℕ) := manuscript_exp_joint_coeff_smooth_fibres b a hb ha j
  refine ⟨C, fun j p => (hCoeff j).1 p, ?_⟩
  intro s u ε scale z j q A hq hA
  let b₀ := fun v : ℝ => b (v,u)
  let a₀ := fun v : ℝ => a (v,u)
  have hBs (n : ℕ) : ContDiff ℝ n b₀ := (hb n).comp (contDiff_id.prodMk contDiff_const)
  have hAs (n : ℕ) : ContDiff ℝ n a₀ := (ha n).comp (contDiff_id.prodMk contDiff_const)
  have hq₀ : q =ᶠ[𝓝 s] (fun v : ℝ => ε + scale * b₀ v) := hq
  have hA₀ : A =ᶠ[𝓝 s] a₀ := hA
  rw [manuscript_local_affine_phase_parameter_derivative q b₀ A a₀
    s ε scale z hBs hAs hq₀ hA₀ j]
  apply congrArg (fun c : ℂ => Complex.exp (z * Complex.ofReal ε) *
    (Complex.exp ((z * Complex.ofReal scale) * Complex.ofReal (b₀ s)) * c))
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun r : ℂ => (z * Complex.ofReal scale)^p * r)
    ((hCoeff j).2 p s u).symm

end TuranConvex
