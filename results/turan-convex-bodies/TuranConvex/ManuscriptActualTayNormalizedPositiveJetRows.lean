module

public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TuranConvex.ManuscriptActualTayOrdinaryJetsEven
import TuranConvex.ManuscriptActualTayOrdinaryJetsAtZeroJointContinuous
import TuranConvex.ManuscriptOrdinaryJointJetContinuousRows
import TuranConvex.ManuscriptActualTayOrdinaryJetDecay
import TuranConvex.ManuscriptActualTayMeasuredJetRadialCoefficient
import TuranConvex.ManuscriptTayActualAllRowsCommonDegreeContinuousCoefficients

open MeasureTheory Set Metric
open scoped BigOperators Nat

namespace TuranConvex

public theorem manuscript_actual_tay_normalized_positive_jet_rows
    (d m k : ℕ) (hd : 0<d)
    (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ),
      MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let S := sphere (0:E) 1
    let B := closedBall (0:E) 1
    let b := μ.real B
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ : E => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∃ r : ℕ, ∃ q : Fin k → S → Fin (r+1) → ℝ,
      (∀ j l, UniformContinuous (fun θ => q j θ l)) ∧
      (∀ (j : Fin k) (θ : S) (t : ℝ),
        (((j.val+1)! : ℝ)⁻¹) • iteratedDeriv (j.val+1) (fun u : ℝ => ψ u t θ) 0 =
          Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier
            (manuscriptBallPolynomialDensity (d+1) r (q j θ)) (t • e.val)) := by
  classical
  intro E μ S B b e h K ψ
  let F := fun (j : Fin k) (θ : S) (t : ℝ) =>
    (((j.val+1)! : ℝ)⁻¹) • iteratedDeriv (j.val+1) (fun u : ℝ => ψ u t θ) 0
  have hJE (j : ℕ) (θ : S) :
      Function.Even (fun t : ℝ => iteratedDeriv j (fun u : ℝ => ψ u t θ) 0) :=
    manuscript_actual_tay_ordinary_jets_even d m P he j θ
  let J := fun (j : ℕ) (u : ℝ×S) =>
    iteratedDeriv j (fun s : ℝ => ψ s u.1 u.2) 0
  have hJ (j : ℕ) : Continuous (J j) :=
    manuscript_actual_tay_ordinary_jets_at_zero_joint_continuous d m P he j
  obtain ⟨hJT,hM,hA⟩ := manuscript_ordinary_joint_jet_continuous_rows k J hJ
  obtain ⟨C,hDecay⟩ := manuscript_actual_tay_ordinary_jet_decay d m k hd P he
  have hRep (j : Fin k) : ∃ n : ℕ, ∀ θ : S, ∃ a : Fin (n+1) → ℝ, ∀ t : ℝ,
      F j θ t=compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) n a) (t • θ.val) :=
    manuscript_actual_tay_measured_jet_radial_coefficient d m hd P he (j.val+1)
      (hJT (j.val+1)) (hJE (j.val+1))
  obtain ⟨r,q,hUC,hq⟩ :=
    manuscript_tay_actual_all_rows_common_degree_continuous_coefficients
      d k e F C hM hA hDecay hRep
  have hJet (j : Fin k) (θ : S) (t : ℝ) :
      (((j.val+1)! : ℝ)⁻¹) • iteratedDeriv (j.val+1) (fun u : ℝ => ψ u t θ) 0 =
        Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r (q j θ)) (t • e.val) := hq j θ t
  exact ⟨r,q,hUC,hJet⟩

end TuranConvex
