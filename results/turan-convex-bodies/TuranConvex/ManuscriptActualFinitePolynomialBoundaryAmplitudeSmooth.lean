module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryDeterminantJointPolynomial
import TuranConvex.ManuscriptActualFinitePolynomialVolumeInverseSmooth
import TuranConvex.ManuscriptActualJointLatitudePolynomialEvalContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Metric MeasureTheory
open scoped BigOperators ContDiff
namespace TuranConvex

/-- Globally smooth extension of the actual real boundary amplitude
after removing only i/t from the original complex Fourier formula.
It is exactly h_s(θ) det(M_s(w))⟨θ,w⟩/|K_s| on the actual sphere
for every small positive or negative s. -/
public theorem manuscript_actual_finite_polynomial_boundary_amplitude_smooth
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let U := ℝ × E × E
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    ∃ a : U → ℝ, (∀ n : ℕ, ContDiff ℝ n a) ∧ ∃ δ>0, ∀ s : ℝ, |s|<δ →
      ∀ θ w : S,
      let n := (innerSL ℝ w.val).toLinearMap
      let tangentProj := (LinearMap.id : E →ₗ[ℝ] E)-n.smulRight w.val
      let M := ((fderiv ℝ (X s) w.val).toLinearMap.comp tangentProj)+n.smulRight w.val
      a (s,θ.val,w.val)=h s θ.val*(μ.real (K s))⁻¹*inner ℝ θ.val w.val*M.det := by
  intro E S μ U p G h X K
  obtain ⟨B,c,hc,hB⟩ := manuscript_actual_finite_polynomial_boundary_determinant_joint_polynomial d m P
  obtain ⟨v,hv,b,hb,hvEq⟩ := manuscript_actual_finite_polynomial_volume_inverse_smooth d m P he
  let F := fun u : U => B.eval₂ (MvPolynomial.eval u.2.2.ofLp) u.1
  let a := fun u : U => h u.1 u.2.1*v u.1*inner ℝ u.2.1 u.2.2*F u
  have hVar (n : ℕ) (j : Fin (d+1)) : ContDiff ℝ n (fun u : U => u.2.2.ofLp j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hF (n : ℕ) : ContDiff ℝ n F := by
    have hZ := manuscript_actual_joint_latitude_polynomial_eval_contDiff (n:ℕ∞ω)
      (fun (u : U) => u.2.2.ofLp) (fun u => u.1) (fun _ => (0:ℝ))
      (hVar n) contDiff_fst contDiff_const (Polynomial.C B)
    simpa only [F,Polynomial.map_C,Polynomial.eval_C,RingHom.comp_apply,
      Polynomial.coe_evalRingHom,Polynomial.coe_mapRingHom,Polynomial.eval_map] using hZ
  refine ⟨a,?_,min b c,lt_min hb hc,?_⟩
  · intro n
    have hs : ContDiff ℝ n (fun u : U => u.1) := contDiff_fst
    have hθ : ContDiff ℝ n (fun u : U => u.2.1) := contDiff_fst.comp contDiff_snd
    have hw : ContDiff ℝ n (fun u : U => u.2.2) := contDiff_snd.comp contDiff_snd
    have hCoord (j : Fin (d+1)) : ContDiff ℝ n (fun u : U => u.2.1.ofLp j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hθ
    have hPoly (Q : MvPolynomial (Fin (d+1)) ℝ) :
        ContDiff ℝ n (fun u : U => MvPolynomial.eval u.2.1.ofLp Q) := by
      induction Q using MvPolynomial.induction_on with
      | C r => simpa only [MvPolynomial.eval_C] using
          (contDiff_const : ContDiff ℝ n (fun _ : U => r))
      | add A B hA hB =>
        have hEq : (fun u : U => MvPolynomial.eval u.2.1.ofLp (A+B)) =
            (fun u : U => MvPolynomial.eval u.2.1.ofLp A) +
            (fun u : U => MvPolynomial.eval u.2.1.ofLp B) := by
          funext u
          change MvPolynomial.eval u.2.1.ofLp (A+B) =
            MvPolynomial.eval u.2.1.ofLp A + MvPolynomial.eval u.2.1.ofLp B
          exact map_add _ _ _
        rw [hEq]
        exact hA.add hB
      | mul_X A i hA =>
        have hEq : (fun u : U => MvPolynomial.eval u.2.1.ofLp (A*MvPolynomial.X i)) =
            (fun u : U => MvPolynomial.eval u.2.1.ofLp A) *
            (fun u : U => u.2.1.ofLp i) := by
          funext u
          change MvPolynomial.eval u.2.1.ofLp (A*MvPolynomial.X i) =
            MvPolynomial.eval u.2.1.ofLp A * u.2.1.ofLp i
          rw [map_mul,MvPolynomial.eval_X]
        rw [hEq]
        exact hA.mul (hCoord i)
    have hSum : ContDiff ℝ n (fun u : U => ∑ j : Fin m, u.1^(j.val+1)*p j u.2.1) :=
      ContDiff.sum (fun j _ => (hs.pow (j.val+1)).mul (hPoly (P j)))
    have hHeight : ContDiff ℝ n (fun u : U => h u.1 u.2.1) := by
      have hEq : (fun u : U => h u.1 u.2.1) = (fun _ : U => (1:ℝ)) +
          (fun u : U => ∑ j : Fin m, u.1^(j.val+1)*p j u.2.1) := by
        funext u
        rfl
      rw [hEq]
      exact (contDiff_const : ContDiff ℝ n (fun _ : U => (1:ℝ))).add hSum
    exact ((hHeight.mul ((hv n).comp hs)).mul (hθ.inner ℝ hw)).mul (hF n)
  · intro s hs θ w n tangentProj M
    change h s θ.val*v s*inner ℝ θ.val w.val*F (s,θ.val,w.val)=_
    rw [hvEq s (hs.trans_le (min_le_left _ _))]
    exact congrArg (fun t : ℝ => h s θ.val*(μ.real (K s))⁻¹*inner ℝ θ.val w.val*t)
      (hB s (hs.trans_le (min_le_right _ _)) w)

end TuranConvex
