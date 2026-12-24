module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.Determinant
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryDeterminantJointPolynomial
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryTangentDeterminant
import TuranConvex.ManuscriptActualFinitePolynomialVolumeInverseSmooth
import TuranConvex.ManuscriptActualJointLatitudePolynomialEvalContDiff

open Set Metric MeasureTheory
open scoped BigOperators ContDiff
namespace TuranConvex

/-- The original normalized bulk signed Jacobian has one globally
smooth ambient-coordinate extension. It equals the determinant of the
same star chart divided by the actual body's volume. This is the
non-oscillatory amplitude used at all low frequencies, including zero. -/
public theorem manuscript_actual_finite_polynomial_bulk_amplitude_smooth
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let A := fun (s : ℝ) (x : E) =>
      manuscriptStarHomogeneousDifferential (X s) x (fderiv ℝ (X s) (‖x‖⁻¹ • x))
    ∃ a : ℝ × E → ℝ, (∀ n : ℕ, ContDiff ℝ n a) ∧ ∃ δ>0, ∀ s : ℝ, |s|<δ →
      ∀ w : S, a (s,w.val)=(μ.real (K s))⁻¹*(A s w.val).det := by
  intro E S μ p G h X K A
  obtain ⟨B,b,hb,hB⟩ := manuscript_actual_finite_polynomial_boundary_determinant_joint_polynomial d m P
  obtain ⟨c,hc,hT⟩ := manuscript_actual_finite_polynomial_boundary_tangent_determinant d m P he
  obtain ⟨V,hV,e,heP,hvEq⟩ := manuscript_actual_finite_polynomial_volume_inverse_smooth d m P he
  let J := fun u : ℝ × E => B.eval₂ (MvPolynomial.eval u.2.ofLp) u.1
  let a := fun u : ℝ × E => V u.1*(h u.1 u.2*J u)
  refine ⟨a,?_,min e (min b c),lt_min heP (lt_min hb hc),?_⟩
  · intro n
    have hs : ContDiff ℝ n (fun u : ℝ × E => u.1) := contDiff_fst
    have hCoord (i : Fin (d+1)) : ContDiff ℝ n (fun u : ℝ × E => u.2.ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    have hP (Q : MvPolynomial (Fin (d+1)) ℝ) :
        ContDiff ℝ n (fun u : ℝ × E => MvPolynomial.eval u.2.ofLp Q) := by
      induction Q using MvPolynomial.induction_on with
      | C r => simpa only [MvPolynomial.eval_C] using
          (contDiff_const : ContDiff ℝ n (fun _ : ℝ × E => r))
      | add Q T hQ hT =>
          have hEq :
              (fun u : ℝ × E => MvPolynomial.eval u.2.ofLp (Q+T)) =
                (fun u : ℝ × E => MvPolynomial.eval u.2.ofLp Q) +
                (fun u : ℝ × E => MvPolynomial.eval u.2.ofLp T) := by
            funext u
            change MvPolynomial.eval u.2.ofLp (Q+T) =
              MvPolynomial.eval u.2.ofLp Q + MvPolynomial.eval u.2.ofLp T
            exact (MvPolynomial.eval u.2.ofLp).map_add Q T
          rw [hEq]
          exact hQ.add hT
      | mul_X Q i hQ =>
          have hEq :
              (fun u : ℝ × E => MvPolynomial.eval u.2.ofLp (Q*MvPolynomial.X i)) =
                (fun u : ℝ × E => MvPolynomial.eval u.2.ofLp Q) *
                (fun u : ℝ × E => u.2.ofLp i) := by
            funext u
            change MvPolynomial.eval u.2.ofLp (Q*MvPolynomial.X i) =
              MvPolynomial.eval u.2.ofLp Q * u.2.ofLp i
            rw [map_mul,MvPolynomial.eval_X]
          rw [hEq]
          exact hQ.mul (hCoord i)
    have hSum : ContDiff ℝ n (fun u : ℝ × E =>
        ∑ j : Fin m, u.1^(j.val+1) * p j u.2) :=
      ContDiff.sum (fun j _ => (hs.pow (j.val+1)).mul (hP (P j)))
    have hh : ContDiff ℝ n (fun u : ℝ × E => h u.1 u.2) := by
      have hEq : (fun u : ℝ × E => h u.1 u.2) = (fun _ : ℝ × E => (1:ℝ)) +
          (fun u : ℝ × E => ∑ j : Fin m, u.1^(j.val+1)*p j u.2) := by
        funext u
        rfl
      rw [hEq]
      exact (contDiff_const : ContDiff ℝ n (fun _ : ℝ × E => (1:ℝ))).add hSum
    have hJ : ContDiff ℝ n J := by
      have hEval := manuscript_actual_joint_latitude_polynomial_eval_contDiff (n:ℕ∞ω)
        (fun (u : ℝ × E) => u.2.ofLp) (fun u => u.1) (fun _ => (0:ℝ))
        hCoord hs contDiff_const (Polynomial.C B)
      simpa only [J,Polynomial.map_C,Polynomial.eval_C,RingHom.comp_apply,
        Polynomial.coe_evalRingHom,Polynomial.coe_mapRingHom,Polynomial.eval_map] using hEval
    exact ((hV n).comp hs).mul (hh.mul hJ)
  · intro s hs w
    have he₀ : |s|<e := hs.trans_le (min_le_left _ _)
    have hbc : |s|<min b c := hs.trans_le (min_le_right _ _)
    have hb₀ := hbc.trans_le (min_le_left b c)
    have hc₀ := hbc.trans_le (min_le_right b c)
    change V s*(h s w.val*B.eval₂ (MvPolynomial.eval w.val.ofLp) s)=_
    rw [hvEq s he₀,hB s hb₀ w]
    exact congrArg (fun v => (μ.real (K s))⁻¹*v) (hT s hc₀ w).2.1.symm

end TuranConvex
