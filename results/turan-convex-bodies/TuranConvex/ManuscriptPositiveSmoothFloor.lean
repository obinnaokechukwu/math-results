module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

namespace TuranConvex

/-- A smooth positive truncation which pays actual joint extensions
for the cap square root and phase inverse. It agrees with the literal
positive argument throughout the validated support. -/
@[expose] public noncomputable def manuscriptPositiveSmoothFloor (δ : ℝ) (x : ℝ) : ℝ :=
  δ+Real.smoothTransition ((x-δ)/δ)*(x-δ)

public theorem manuscript_positive_smooth_floor_data (δ : ℝ) (hδ : 0<δ) :
    (∀ x, 0<manuscriptPositiveSmoothFloor δ x) ∧
    (∀ x, 2*δ≤x → manuscriptPositiveSmoothFloor δ x=x) ∧
    ∀ n : ℕ, ContDiff ℝ n (manuscriptPositiveSmoothFloor δ) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    by_cases hx : x-δ≤0
    · unfold manuscriptPositiveSmoothFloor
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hδ.le),zero_mul,add_zero]
      exact hδ
    · exact add_pos_of_pos_of_nonneg hδ
        (mul_nonneg (Real.smoothTransition.nonneg _) (le_of_not_ge hx))
  · intro x hx
    have h : 1≤(x-δ)/δ := (le_div_iff₀ hδ).mpr (by linarith only [hx])
    unfold manuscriptPositiveSmoothFloor
    rw [Real.smoothTransition.one_of_one_le h,one_mul]
    linarith
  · intro n
    let g := fun x : ℝ => x-δ
    have hg : ContDiff ℝ n g := contDiff_id.sub contDiff_const
    have hgδ : ContDiff ℝ n (fun x => g x/δ) :=
      hg.div contDiff_const (fun _ => hδ.ne')
    exact contDiff_const.add (((Real.smoothTransition.contDiff (n := (n:ℕ∞))).comp hgδ).mul hg)

end TuranConvex
