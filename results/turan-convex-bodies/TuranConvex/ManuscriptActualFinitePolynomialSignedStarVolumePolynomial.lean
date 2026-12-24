module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TuranConvex.ManuscriptIntegralJointPolynomial
import TuranConvex.ManuscriptActualFinitePolynomialSignedStarVolume
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryTangentDeterminant
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryDeterminantJointPolynomial

open Metric Set MeasureTheory
open scoped BigOperators
namespace TuranConvex

private theorem continuous_eval_on_volume_sphere (d : ℕ)
    (P : MvPolynomial (Fin (d+1)) ℝ) :
    Continuous (fun w : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 =>
      MvPolynomial.eval w.val.ofLp P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (continuous_const : Continuous (fun _ : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 => a))
  | add P Q hP hQ =>
    have hEval :
        (fun w : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 =>
          MvPolynomial.eval w.val.ofLp (P+Q)) =
        (fun w : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 =>
          MvPolynomial.eval w.val.ofLp P) +
        (fun w : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 =>
          MvPolynomial.eval w.val.ofLp Q) := by
      funext w
      exact (MvPolynomial.eval w.val.ofLp).map_add P Q
    rw [hEval]
    exact hP.add hQ
  | mul_X P j hP =>
    have hc : Continuous (fun w : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 =>
        w.val.ofLp j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ) j).comp continuous_subtypeVal
    have hEval :
        (fun w : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 =>
          MvPolynomial.eval w.val.ofLp (P*MvPolynomial.X j)) =
        (fun w : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 =>
          MvPolynomial.eval w.val.ofLp P) *
        (fun w : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 =>
          w.val.ofLp j) := by
      funext w
      change MvPolynomial.eval w.val.ofLp (P*MvPolynomial.X j) =
        MvPolynomial.eval w.val.ofLp P * w.val.ofLp j
      rw [map_mul,MvPolynomial.eval_X]
    rw [hEval]
    exact hP.mul hc

/-- The actual volume of the finite polynomial support path equals
one real polynomial locally, by integrating the genuine polynomial
h_s det(M_s) of the same signed star change of variables. -/
public theorem manuscript_actual_finite_polynomial_signed_star_volume_polynomial
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    ∃ V : Polynomial ℝ, ∃ δ>0, ∀ s : ℝ, |s|<δ → V.eval s=μ.real (K s) := by
  intro E S μ h K
  obtain ⟨D,b,hb,hD⟩ := manuscript_actual_finite_polynomial_boundary_determinant_joint_polynomial d m P
  obtain ⟨c,hc,hT⟩ := manuscript_actual_finite_polynomial_boundary_tangent_determinant d m P he
  obtain ⟨a,ha,hV⟩ := manuscript_actual_finite_polynomial_signed_star_volume d m P he
  let R := MvPolynomial (Fin (d+1)) ℝ
  let H : Polynomial R := 1+∑ j : Fin m, Polynomial.X^(j.val+1)*Polynomial.C (P j)
  let J : Polynomial R := H*D
  let ρ := fun w : S => MvPolynomial.eval w.val.ofLp
  have hI (k : ℕ) : Integrable (fun w : S => ρ w (J.coeff k)) μ.toSphere := by
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
    have hOn : IntegrableOn (fun w : S => ρ w (J.coeff k)) univ μ.toSphere :=
      (continuous_eval_on_volume_sphere d (J.coeff k)).continuousOn.integrableOn_compact isCompact_univ
    exact (integrableOn_univ.mp hOn)
  obtain ⟨W,hW⟩ := manuscript_integral_joint_polynomial μ.toSphere J ρ hI
  let e := ((d:ℝ)+1)⁻¹
  refine ⟨Polynomial.C e*W,min a (min b c),lt_min ha (lt_min hb hc),?_⟩
  intro s hs
  have hsA : |s|<a := hs.trans_le (min_le_left _ _)
  have hsBC : |s|<min b c := hs.trans_le (min_le_right _ _)
  have hsB : |s|<b := hsBC.trans_le (min_le_left _ _)
  have hsC : |s|<c := hsBC.trans_le (min_le_right _ _)
  have hH (w : S) : H.eval₂ (ρ w) s=h s w.val := by
    change (Polynomial.eval₂RingHom (ρ w) s) H=_
    simp only [H,h,ρ,map_add,map_one,map_sum,map_mul,map_pow,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,Polynomial.eval₂_C]
  rw [Polynomial.eval_mul,Polynomial.eval_C,hW s]
  refine (congrArg (fun r : ℝ => e*r) ?_).trans (hV s hsA).symm
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  change (H*D).eval₂ (ρ w) s=_
  rw [Polynomial.eval₂_mul,hH w,hD s hsB w]
  exact (hT s hsC w).2.1.symm

end TuranConvex
