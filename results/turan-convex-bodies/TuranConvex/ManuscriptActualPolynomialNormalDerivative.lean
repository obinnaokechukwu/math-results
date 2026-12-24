module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.InnerProductSpace.Calculus
import ManuscriptActualPolynomialAmbientQuadraticRemainder
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open scoped ContDiff

namespace TuranConvex

/-- The actual derivative of the manuscript's polynomial Gauss normal map.
The ambient coordinate gradient is smooth, and its derivative appears
only in its tangent projection, with exact normal terms cancelled. -/
public theorem manuscript_actual_polynomial_normal_derivative
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (n : ℕ∞ω) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let D := fderiv ℝ p
    let g := fun x : E => WithLp.toLp 2 (fun i => D x (EuclideanSpace.single i 1))
    let G := compareShapeVariation_polynomialTangentGradient d P
    let X := fun (s : ℝ) (x : E) => (1+s*p x) • x+s • G x
    ContDiff ℝ n g ∧
      ∀ (s : ℝ) (x v : E),
        let w := fderiv ℝ g x v
        fderiv ℝ (X s) x v =
          (1+s*(p x-inner ℝ (g x) x)) • v+s • (w-(inner ℝ w x) • x) := by
  intro E p D g G X
  have hSmooth (m : ℕ∞ω) : ContDiff ℝ m g := by
    have hD : ContDiff ℝ m D :=
      (manuscript_actual_polynomial_ambient_smooth d P (m+1)).fderiv_right le_rfl
    have hPi : ContDiff ℝ m (fun (x : E) (i : Fin d) => D x (EuclideanSpace.single i 1)) :=
      contDiff_pi.mpr fun i => hD.clm_apply contDiff_const
    let L : (Fin d → ℝ) →L[ℝ] E :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
    exact L.contDiff.comp hPi
  refine ⟨hSmooth n,?_⟩
  intro s x v w
  have hPd : DifferentiableAt ℝ p x :=
    (manuscript_actual_polynomial_ambient_smooth d P 1).differentiable (by decide) x
  have hGd : DifferentiableAt ℝ g x := (hSmooth 1).differentiable (by decide) x
  have hPair : inner ℝ (g x) v = D x v := by
    calc
      inner ℝ (g x) v = ∑ i : Fin d, D x (EuclideanSpace.single i 1)*v i := by
        rw [PiLp.inner_apply]
        simp only [Real.inner_apply,g]
      _ = D x (∑ i : Fin d, v i • EuclideanSpace.single i 1) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = D x v := by
        have hb : (∑ i : Fin d, v i • EuclideanSpace.single i 1) = v := by
          simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
            (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
        rw [hb]
  let U := fun y : E => 1+s*(p y-inner ℝ (g y) y)
  have hId : DifferentiableAt ℝ (id : E → E) x := differentiableAt_id
  have hIn : DifferentiableAt ℝ (fun y : E => inner ℝ (g y) y) x := hGd.inner ℝ hId
  have hUd : DifferentiableAt ℝ U x := ((hPd.sub hIn).const_mul s).const_add 1
  have hInV : fderiv ℝ (fun y : E => inner ℝ (g y) y) x v =
      inner ℝ (g x) v+inner ℝ w x := by
    have hv := fderiv_inner_apply ℝ hGd hId v
    rwa [fderiv_id,ContinuousLinearMap.id_apply] at hv
  have hUV : fderiv ℝ U x v = -s*(inner ℝ w x) := by
    change fderiv ℝ (fun y : E => 1+s*(p y-inner ℝ (g y) y)) x v = _
    have hMul : fderiv ℝ (fun y : E => s*(p y-inner ℝ (g y) y)) x =
        s • fderiv ℝ (fun y : E => p y-inner ℝ (g y) y) x :=
      fderiv_const_mul (hPd.sub hIn) s
    have hSub : fderiv ℝ (fun y : E => p y-inner ℝ (g y) y) x =
        fderiv ℝ p x-fderiv ℝ (fun y : E => inner ℝ (g y) y) x :=
      fderiv_fun_sub hPd hIn
    rw [fderiv_const_add,hMul,hSub]
    change s*(D x v-(fderiv ℝ (fun y : E => inner ℝ (g y) y) x) v) = _
    rw [hInV,hPair]
    ring
  have hX : X s = (fun y : E => U y • id y+s • g y) := by
    funext y
    change (1+s*p y) • y+s • (g y-(inner ℝ (g y) y) • y) =
      (1+s*(p y-inner ℝ (g y) y)) • y+s • g y
    have hC : 1+s*(p y-inner ℝ (g y) y) = (1+s*p y)-s*inner ℝ (g y) y := by ring
    rw [hC,sub_smul,smul_sub,smul_smul]
    abel
  have hAdd : fderiv ℝ (fun y : E => U y • id y+s • g y) x =
      fderiv ℝ (fun y : E => U y • id y) x + fderiv ℝ (fun y : E => s • g y) x :=
    fderiv_fun_add (hUd.smul hId) (hGd.const_smul s)
  have hS : fderiv ℝ (fun y : E => U y • id y) x =
      U x • fderiv ℝ (id : E → E) x + (fderiv ℝ U x).smulRight (id x) :=
    fderiv_fun_smul hUd hId
  have hCs : fderiv ℝ (fun y : E => s • g y) x = s • fderiv ℝ g x :=
    fderiv_fun_const_smul hGd s
  rw [hX,hAdd,hS,hCs]
  change U x • (fderiv ℝ (id : E → E) x) v + (fderiv ℝ U x) v • id x + s • w =
    U x • v+s • (w-(inner ℝ w x) • x)
  rw [fderiv_id,ContinuousLinearMap.id_apply,hUV]
  rw [smul_sub,smul_smul,neg_mul,neg_smul]
  simp only [id_eq]
  abel

end TuranConvex
