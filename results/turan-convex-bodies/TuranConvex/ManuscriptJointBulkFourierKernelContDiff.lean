module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped ContDiff
namespace TuranConvex

/-- Exact smooth bulk Fourier kernel expression, separated from the
actual-body measure and polynomial geometry. No Fourier bound is used. -/
public theorem manuscript_joint_bulk_fourier_kernel_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (q : ℝ × E × E → ℝ) (A : ℝ × E → ℝ)
    (hq : ∀ n : ℕ, ContDiff ℝ n q) (hA : ∀ n : ℕ, ContDiff ℝ n A) :
    let U := ℝ × ℝ × E × E × ℝ
    let F := fun u : U =>
      Complex.ofReal (u.2.2.2.2^d*A (u.1,u.2.2.2.1)) *
        Complex.exp (Complex.I*Complex.ofReal (-(u.2.1*u.2.2.2.2*q (u.1,u.2.2.1,u.2.2.2.1))))
    ∀ n : ℕ, ContDiff ℝ n F := by
  intro U F n
  let t := fun u : U => u.2.1
  let θ := fun u : U => u.2.2.1
  let w := fun u : U => u.2.2.2.1
  let r := fun u : U => u.2.2.2.2
  have hs : ContDiff ℝ n (fun u : U => u.1) := contDiff_fst
  have ht : ContDiff ℝ n t := contDiff_fst.comp contDiff_snd
  have hθ : ContDiff ℝ n θ := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hw : ContDiff ℝ n w := contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hr : ContDiff ℝ n r := contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hf : ContDiff ℝ n (fun u : U => r u^d*A (u.1,w u)) :=
    (hr.pow d).mul ((hA n).comp (hs.prodMk hw))
  have hPhase : ContDiff ℝ n (fun u : U => -(t u*r u*q (u.1,θ u,w u))) :=
    ((ht.mul hr).mul ((hq n).comp (hs.prodMk (hθ.prodMk hw)))).neg
  exact (Complex.ofRealCLM.contDiff.comp hf).mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hPhase)).cexp)

end TuranConvex
