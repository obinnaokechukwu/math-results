module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TuranConvex.ManuscriptActualGaussPhaseJointParameterLatitudeFactor
import TuranConvex.ManuscriptActualJointLatitudePolynomialEvalContDiff
import TuranConvex.ManuscriptPositiveSmoothFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators ContDiff
namespace TuranConvex

/-- One honest jointly smooth quotient for the two-pole factor in
the actual normalized latitude phase. The extension is in the two
Cartesian variables y,z, so it is smooth on compact pole charts
without claiming that sqrt(1-y²) is differentiable at the poles. -/
public theorem manuscript_actual_finite_latitude_phase_defect_joint_smooth
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ)
    (he : ∀ j (z : Fin d → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin d)
    let V := ℝ × E × E × ℝ × ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient d (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    ∃ Q : V → ℝ, (∀ n : ℕ, ContDiff ℝ n Q) ∧
      ∀ (s : ℝ) (θ η : E) (y z : ℝ), ‖θ‖=1 → inner ℝ θ η=0 →
        z^2=1-y^2 → (1/2:ℝ)≤h s θ →
        inner ℝ θ (X s (y • θ+z • η))/h s θ=y+(1-y^2)*Q (s,θ,η,y,z) := by
  classical
  intro E V p G Y h X
  let F := fun (θ η : E) (i : Bool × Fin d) => if i.1 then η.ofLp i.2 else θ.ofLp i.2
  let e := fun (θ η : E) (y z : ℝ) => (Polynomial.evalRingHom z).comp
    (Polynomial.mapRingHom ((Polynomial.evalRingHom y).comp
      (Polynomial.mapRingHom (MvPolynomial.eval (F θ η)))))
  have hB (j : Fin m) := manuscript_actual_gauss_phase_joint_parameter_latitude_factor d (P j) (he j)
  choose B hB using hB
  let θ := fun w : V => w.2.1
  let η := fun w : V => w.2.2.1
  let y := fun w : V => w.2.2.2.1
  let z := fun w : V => w.2.2.2.2
  let S := fun w : V => ∑ j : Fin m, w.1^(j.val+1)*e (θ w) (η w) (y w) (z w) (B j)
  let H := fun w : V => manuscriptPositiveSmoothFloor (1/4) (h w.1 (θ w))
  let Q := fun w : V => S w/H w
  obtain ⟨hPos,hEqual,hSmooth⟩ := manuscript_positive_smooth_floor_data (1/4)
    (div_pos zero_lt_one (by norm_num))
  refine ⟨Q,?_,?_⟩
  · intro n
    have hθ : ContDiff ℝ n θ := contDiff_fst.comp contDiff_snd
    have hη : ContDiff ℝ n η := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hy : ContDiff ℝ n y := contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hz : ContDiff ℝ n z := contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hs : ContDiff ℝ n (fun w : V => w.1) := contDiff_fst
    have hCoord (j : Fin d) : ContDiff ℝ n (fun x : E => x.ofLp j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    have hVals (i : Bool × Fin d) : ContDiff ℝ n (fun w : V => F (θ w) (η w) i) := by
      obtain ⟨i,j⟩ := i
      cases i
      · exact (hCoord j).comp hθ
      · exact (hCoord j).comp hη
    have hPoly (P₀ : MvPolynomial (Fin d) ℝ) :
        ContDiff ℝ n (fun x : E => MvPolynomial.eval x.ofLp P₀) := by
      induction P₀ using MvPolynomial.induction_on with
      | C k => simpa only [MvPolynomial.eval_C] using
          (contDiff_const : ContDiff ℝ n (fun _ : E => k))
      | add a b ha hb => simpa only [map_add] using ha.add hb
      | mul_X a j ha => simpa only [map_mul,MvPolynomial.eval_X] using ha.mul (hCoord j)
    have hSB (j : Fin m) : ContDiff ℝ n (fun w : V => e (θ w) (η w) (y w) (z w) (B j)) :=
      manuscript_actual_joint_latitude_polynomial_eval_contDiff (n:ℕ∞ω)
        (fun w => F (θ w) (η w)) y z hVals hy hz (B j)
    have hS : ContDiff ℝ n S := ContDiff.sum (fun j _ => (hs.pow (j.val+1)).mul (hSB j))
    have hh : ContDiff ℝ n (fun w : V => h w.1 (θ w)) :=
      contDiff_const.add (ContDiff.sum (fun j _ => (hs.pow (j.val+1)).mul ((hPoly (P j)).comp hθ)))
    exact hS.div ((hSmooth n).comp hh) (fun _ => (hPos _).ne')
  · intro s u v a b hu huv hab hh
    let w := a • u+b • v
    have hInner : inner ℝ u w=a := by
      rw [show w=a • u+b • v from rfl,inner_add_right,real_inner_smul_right,
        real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,huv,mul_one,mul_zero,add_zero]
    have hJ (j : Fin m) : inner ℝ u (Y j w) =
        p j u*a+(1-a^2)*e u v a b (B j) := by
      have hc : inner ℝ u (Y j w)-p j u*a=(1-a^2)*e u v a b (B j) :=
        hB j u v hu huv a b hab
      linarith only [hc]
    have hX : inner ℝ u (X s w)=a*h s u+(1-a^2)*S (s,u,v,a,b) := by
      have hSum : (∑ j : Fin m, s^(j.val+1)*inner ℝ u (Y j w)) =
          a*(∑ j : Fin m, s^(j.val+1)*p j u)+(1-a^2)*S (s,u,v,a,b) := by
        change _=a*(∑ j : Fin m, s^(j.val+1)*p j u)+(1-a^2)*
          (∑ j : Fin m, s^(j.val+1)*e u v a b (B j))
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hJ]
        ring
      simp only [X,inner_add_right,inner_sum,real_inner_smul_right,hInner,hSum,h]
      ring
    change inner ℝ u (X s w)/h s u=a+(1-a^2)*(S (s,u,v,a,b)/H (s,u,v,a,b))
    have hDz : 0<h s u := (div_pos zero_lt_one zero_lt_two : (0:ℝ)<1/2).trans_le hh
    have hE : H (s,u,v,a,b)=h s u := hEqual _ (by linarith only [hh])
    rw [hX,hE]
    apply (div_eq_iff hDz.ne').2
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hDz.ne']

end TuranConvex
