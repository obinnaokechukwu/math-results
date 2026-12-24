module

import TuranConvex.CreasedTipCutoffs
public import TuranConvex.CreasedGlobalOffTip
public import TuranConvex.CreasedTipGraphs
public import TuranConvex.ActualLocalAsymptoticCriterion
import TuranConvex.RealCorrection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all TuranConvex.CreasedSections
import all TuranConvex.Interface

/-! # Reflection and angular cosine pairing of the physical tip terms -/

public section
open Filter MeasureTheory
open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- The literal Haar transform of the reflected real cutoff contribution is
the complex conjugate, at the same angular frequency. -/
theorem reflected_body_cutoff_angularFourier {d : ℕ} (K : SymmetricBody d)
    (χ : Ambient d → ℝ) (ξ : Ambient d) :
    angularFourier (fun x ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ (-x) : ℂ)) ξ =
      star (angularFourier (fun x ↦ bodyIndicator (K.1 : Set (Ambient d)) x * (χ x : ℂ)) ξ) := by
  let S := (K.1 : Set (Ambient d))
  let F : Ambient d → ℂ := fun x ↦ bodyIndicator S x * (χ x : ℂ)
  have hBEven (x : Ambient d) : bodyIndicator S (-x) = bodyIndicator S x := by
    have hneg : -x ∈ S ↔ x ∈ S := by
      change -x ∈ K.1 ↔ x ∈ K.1
      exact ⟨fun h ↦ by simpa using K.2.1 (-x) h, K.2.1 x⟩
    by_cases hx : x ∈ S
    · simp [bodyIndicator,hx,hneg.mpr hx]
    · simp [bodyIndicator,hx,mt hneg.mp hx]
  have hFReal : (fun x ↦ star (F x)) = F := by
    funext x
    by_cases hx : x ∈ S <;> simp [F,bodyIndicator,hx]
  have hNeg :
      angularFourier (fun x ↦ bodyIndicator S x * (χ (-x) : ℂ)) ξ =
        angularFourier F (-ξ) := by
    unfold angularFourier
    rw [← integral_neg_eq_self
      (fun x : Ambient d ↦ Complex.exp (-Complex.I * (inner ℝ x (-ξ) : ℂ)) * F x) volume]
    simp only [F,inner_neg_left,inner_neg_right,neg_neg,hBEven]
  have hStar := angularFourier_star F (-ξ)
  rw [hFReal,neg_neg] at hStar
  exact hNeg.trans hStar

/-- The signed phase is fixed by the negative angular exponential; the
coefficient argument is subtracted from the manuscript cosine offset. -/
theorem paired_tip_fourier_model {d m : ℕ} (p : Fin m → Ambient d)
    (c : Fin m → ℂ) (ξ : Ambient d) :
    (∑ i, (c i * Complex.exp (-Complex.I * (inner ℝ (p i) ξ : ℂ)) +
      star (c i * Complex.exp (-Complex.I * (inner ℝ (p i) ξ : ℂ))))) =
      (determinantModel p (fun i ↦ 2 * ‖c i‖) (fun i ↦ -(c i).arg) ξ : ℂ) := by
  unfold determinantModel determinantPhase
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  let θ : ℝ := inner ℝ (p i) ξ
  let z := c i * Complex.exp (-Complex.I * (θ : ℂ))
  have hz : z = (‖c i‖ : ℂ) * Complex.exp (((c i).arg - θ : ℝ) * Complex.I) := by
    calc
      z = ((‖c i‖ : ℂ) * Complex.exp ((c i).arg * Complex.I)) *
          Complex.exp (-Complex.I * (θ : ℂ)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_assoc,← Complex.exp_add]
        congr 2
        push_cast
        ring
  have hc : Real.cos ((c i).arg - θ) = Real.cos (θ + -(c i).arg) := by
    rw [← Real.cos_neg ((c i).arg - θ)]
    congr 1
    ring
  have hAngle (r : ℝ) : (Complex.exp ((r : ℂ) * Complex.I)).re = Real.cos r := by
    rw [Complex.exp_re,Complex.mul_re,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
      sub_self,Real.exp_zero,mul_one,add_zero,one_mul]
  have hre : z.re = ‖c i‖ * Real.cos (θ + -(c i).arg) := by
    rw [hz,Complex.mul_re,hAngle,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hc]
  change z + star z = ((2 * ‖c i‖ * Real.cos (θ + -(c i).arg) : ℝ) : ℂ)
  apply Complex.ext
  · simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.ofReal_re,hre]
    ring
  · simp only [Complex.add_im,Complex.star_def,Complex.conj_im,Complex.ofReal_im,add_neg_cancel]

end TuranConvex
