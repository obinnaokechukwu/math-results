module

public import TuranConvex.ManuscriptRealParamPartial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open scoped ContDiff
namespace TuranConvex

/-- Iterated scalar parameter derivatives have actual jointly smooth
representatives when the original fixed coordinate function is jointly
smooth. This common representative pays compact uniform bounds for
all actual directions at a single derivative order. -/
public theorem manuscript_iterated_real_param_partial_joint
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × E → F) (hf : ∀ n : ℕ, ContDiff ℝ n f) (j : ℕ) :
    ∃ J : ℝ × E → F, (∀ n : ℕ, ContDiff ℝ n J) ∧
      ∀ (s : ℝ) (p : E), iteratedDeriv j (fun u : ℝ => f (u,p)) s=J (s,p) := by
  induction j with
  | zero => exact ⟨f,hf,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨J,hJ,hEq⟩ := ih
    refine ⟨manuscriptRealParamPartial J,?_,?_⟩
    · intro n
      apply manuscript_real_param_partial_contDiff
      rw [show (n:ℕ∞ω)+1=((n+1:ℕ):ℕ∞ω) by rw [Nat.cast_add,Nat.cast_one]]
      exact hJ (n+1)
    · intro s p
      rw [iteratedDeriv_succ,show iteratedDeriv j (fun u : ℝ => f (u,p))=
        (fun u => J (u,p)) from funext (fun u => hEq u p)]
      exact (manuscript_real_param_partial_eq_deriv _ _ _
        ((hJ 1).differentiable one_ne_zero _)).symm

end TuranConvex
