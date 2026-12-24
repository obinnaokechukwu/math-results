module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TuranConvex.ManuscriptCompactLatitudeIBPStep
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped ContDiff

namespace TuranConvex

/-- One-dimensional nonstationary phase on the actual latitude
coordinate. There is no claim about the size of the iterated amplitude:
the equality computes it by the genuine differentiation operator.
Compact support is preserved at every iteration, so the original
reciprocal-derivative identity never has to hold outside the cutoff. -/
public theorem manuscript_compact_latitude_oscillation_ibp_iterate
    (φ γ : ℝ → ℝ) (a : ℝ → ℂ) (ν : ℝ)
    (hφ : ContDiff ℝ 1 φ)
    (hγ : ∀ n : ℕ, ContDiff ℝ n γ)
    (ha : ∀ n : ℕ, ContDiff ℝ n a) (haC : HasCompactSupport a)
    (hG : ∀ x ∈ tsupport a, deriv φ x * γ x = 1) :
    let z := Complex.I*(ν:ℂ)
    let F : ℕ → ℝ → ℂ := Nat.rec a
      (fun _ f => deriv (fun x : ℝ => (γ x : ℂ)*f x))
    ∀ j : ℕ,
      tsupport (F j) ⊆ tsupport a ∧
      z^j*(∫ x : ℝ, Complex.exp (z*(φ x:ℂ))*a x) =
        (-1:ℂ)^j*(∫ x : ℝ, Complex.exp (z*(φ x:ℂ))*F j x) := by
  intro z F j
  let I := fun j : ℕ => ∫ x : ℝ, Complex.exp (z*(φ x:ℂ))*F j x
  have hS (j : ℕ) : tsupport (F j) ⊆ tsupport a ∧ ∀ n : ℕ, ContDiff ℝ n (F j) := by
    induction j with
    | zero => exact ⟨Subset.rfl,ha⟩
    | succ j ih =>
      let b := fun x : ℝ => (γ x:ℂ)*F j x
      have hB (n : ℕ) : ContDiff ℝ n b :=
        (Complex.ofRealCLM.contDiff.comp (hγ n)).mul (ih.2 n)
      have hSub : tsupport b ⊆ tsupport (F j) := tsupport_mul_subset_right
      refine ⟨(tsupport_deriv_subset (f := b)).trans (hSub.trans ih.1),?_⟩
      intro n
      have hCast : (n : ℕ∞ω)+1 = ((n+1:ℕ):ℕ∞ω) := by rw [Nat.cast_add,Nat.cast_one]
      have hBC : ContDiff ℝ ((n : ℕ∞ω)+1) b := by
        rw [hCast]
        exact hB (n+1)
      exact hBC.deriv'
  have hStep (j : ℕ) : z*I j = -I (j+1) := by
    have hSc : HasCompactSupport (F j) :=
      haC.of_isClosed_subset (isClosed_tsupport _) (hS j).1
    exact manuscript_compact_latitude_ibp_step φ γ (F j) z hφ (hγ 1) ((hS j).2 1) hSc
      (fun x hx => hG x ((hS j).1 hx))
  refine ⟨(hS j).1,?_⟩
  change z^j*I 0 = (-1:ℂ)^j*I j
  induction j with
  | zero => simp only [pow_zero,one_mul]
  | succ j ih =>
    calc
      _ = z*(z^j*I 0) := by rw [pow_succ',mul_assoc]
      _ = z*((-1:ℂ)^j*I j) := congrArg (fun w : ℂ => z*w) ih
      _ = (-1:ℂ)^j*(z*I j) := by ring
      _ = _ := by rw [hStep j,pow_succ]; ring

end TuranConvex
