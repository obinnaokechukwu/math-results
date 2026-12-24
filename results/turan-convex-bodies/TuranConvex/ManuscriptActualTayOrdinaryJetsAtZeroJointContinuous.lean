module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TuranConvex.ManuscriptActualTayLocalJetsJointContinuous

open MeasureTheory Set Metric
open scoped BigOperators Nat

namespace TuranConvex

public theorem manuscript_actual_tay_ordinary_jets_at_zero_joint_continuous
    (d m : ℕ)
    (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ),
      MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let S := sphere (0:E) 1
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ : E => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∀ j : ℕ, Continuous (fun u : ℝ×S => iteratedDeriv j (fun s : ℝ => ψ s u.1 u.2) 0) := by
  intro E μ S h K ψ
  obtain ⟨δ,hδ,hJoint⟩ := manuscript_actual_tay_local_jets_joint_continuous d m P he
  intro j
  exact hJoint j 0 (by simpa only [abs_zero] using hδ)

end TuranConvex
