module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TuranConvex.ManuscriptActualFinitePolynomialNormalJointSmooth
import TuranConvex.ManuscriptActualFinitePolynomialSupportHeightBounds
import TuranConvex.ManuscriptPositiveSmoothFloor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators ContDiff
namespace TuranConvex

/-- Joint globally smooth extension of the exact normalized physical
Fourier phase of the original finite support path. It is defined for
all θ,w in ambient coordinates, and exact for every actual unit
observation direction on the same common local parameter interval. -/
public theorem manuscript_actual_finite_polynomial_normalized_phase_smooth
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let U := ℝ × E × E
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    ∃ q : U → ℝ, (∀ n : ℕ, ContDiff ℝ n q) ∧ ∃ δ>0, ∀ s : ℝ, |s|<δ →
      ∀ θ w : E, ‖θ‖=1 → q (s,θ,w)=inner ℝ θ (X s w)/h s θ := by
  intro E U p G h X
  let H := fun u : U => manuscriptPositiveSmoothFloor (1/4) (h u.1 u.2.1)
  let q := fun u : U => inner ℝ u.2.1 (X u.1 u.2.2)/H u
  obtain ⟨hPos,hExact,hS⟩ := manuscript_positive_smooth_floor_data (1/4)
    (by norm_num : (0:ℝ)<1/4)
  obtain ⟨δ,hδ,hHeight⟩ := manuscript_actual_finite_polynomial_support_height_bounds (d+1) m P he
  refine ⟨q,?_,δ,hδ,?_⟩
  · intro n
    have hs : ContDiff ℝ n (fun u : U => u.1) := contDiff_fst
    have hθ : ContDiff ℝ n (fun u : U => u.2.1) := contDiff_fst.comp contDiff_snd
    have hw : ContDiff ℝ n (fun u : U => u.2.2) := contDiff_snd.comp contDiff_snd
    have hCoord (i : Fin (d+1)) : ContDiff ℝ n (fun u : U => u.2.1.ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hθ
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
    have hBase : ContDiff ℝ n (fun u : U => h u.1 u.2.1) :=
      contDiff_const.add (ContDiff.sum (fun j _ => (hs.pow (j.val+1)).mul (hPoly (P j))))
    have hX : ContDiff ℝ n (fun u : ℝ × E => X u.1 u.2) :=
      manuscript_actual_finite_polynomial_normal_joint_smooth (d+1) m P n
    exact (hθ.inner ℝ (hX.comp (hs.prodMk hw))).div ((hS n).comp hBase)
      (fun _ => (hPos _).ne')
  · intro s hs θ w hθ
    have hLo := (hHeight s hs θ hθ).1
    change inner ℝ θ (X s w)/manuscriptPositiveSmoothFloor (1/4) (h s θ)=_
    rw [hExact _ (by linarith only [hLo])]

end TuranConvex
