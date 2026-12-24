module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import TuranConvex.ManuscriptActualPolynomialGaussNumeratorMonomials
import TuranConvex.ManuscriptPolynomialCoordinateDerivativeRealization
import TuranConvex.ManuscriptActualPolynomialNormalSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace TuranConvex

/-- Polynomial entries for the true derivative of the support Gauss
increment x ↦ p(x)x+∇_S p(x). The entries on the genuine Euclidean
coordinate basis are fixed beforehand, independently of the normal. -/
public theorem manuscript_actual_gauss_increment_derivative_polynomial_entries
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let G := compareShapeVariation_polynomialTangentGradient d P
    let L := fun x : E => p x • x+G x
    ∃ C : Fin d → Fin d → MvPolynomial (Fin d) ℝ, ∀ x : E, ∀ i j : Fin d,
      MvPolynomial.eval x.ofLp (C i j) =
        (fderiv ℝ L x (EuclideanSpace.single j 1)).ofLp i := by
  intro E p G L
  let I := Unit ⊕ (Bool × Fin d)
  let e := fun i : Fin d => EuclideanSpace.single i (1:ℝ)
  obtain ⟨N,hN⟩ := manuscript_actual_polynomial_gauss_numerator_monomials d P
  let z (i : Fin d) (v : I) : MvPolynomial (Fin d) ℝ := match v with
    | .inl _ => 1
    | .inr (false,j) => MvPolynomial.C ((e i).ofLp j)
    | .inr (true,j) => MvPolynomial.X j
  let U := fun i => MvPolynomial.eval₂Hom MvPolynomial.C (z i) N - MvPolynomial.X i
  have hU (i : Fin d) (x : E) : MvPolynomial.eval x.ofLp (U i) = (L x).ofLp i := by
    let w (v : I) : ℝ := match v with
      | .inl _ => 1
      | .inr (false,j) => (e i).ofLp j
      | .inr (true,j) => x.ofLp j
    have hz : (fun v => MvPolynomial.eval x.ofLp (z i v))=w := by
      funext v
      rcases v with _ | ⟨b,j⟩
      · exact (MvPolynomial.eval x.ofLp).map_one
      · cases b
        · exact MvPolynomial.eval_C ((e i).ofLp j)
        · exact MvPolynomial.eval_X j
    have hR : (MvPolynomial.eval x.ofLp).comp MvPolynomial.C = RingHom.id ℝ :=
      RingHom.ext (fun c => MvPolynomial.eval_C c)
    change MvPolynomial.eval x.ofLp (MvPolynomial.eval₂Hom MvPolynomial.C (z i) N -
      MvPolynomial.X i) = _
    rw [map_sub,MvPolynomial.eval_X,MvPolynomial.map_eval₂Hom,hz,hR]
    change MvPolynomial.eval w N-x.ofLp i = _
    have hc := hN 1 (e i) x
    change MvPolynomial.eval w N =
      inner ℝ ((1+(1:ℝ)*p x) • x+(1:ℝ) • G x) (e i) at hc
    rw [one_mul,one_smul] at hc
    rw [hc,show (1+p x) • x+G x=x+L x by simp only [L,add_smul,one_smul,add_assoc]]
    have hInner : inner ℝ (x+L x) (e i) = (x+L x).ofLp i := calc
      inner ℝ (x+L x) (e i) =
          inner ℝ (x+L x) (EuclideanSpace.basisFun (Fin d) ℝ i) :=
        congrArg (fun y : E => inner ℝ (x+L x) y)
          (EuclideanSpace.basisFun_apply (Fin d) ℝ i).symm
      _ = (x+L x).ofLp i := EuclideanSpace.inner_basisFun_real (Fin d) (x+L x) i
    calc
      inner ℝ (x+L x) (e i) - x.ofLp i = (x+L x).ofLp i - x.ofLp i :=
        congrArg (fun z : ℝ => z - x.ofLp i) hInner
      _ = (x.ofLp i + (L x).ofLp i) - x.ofLp i :=
        congrArg (fun v : Fin d → ℝ => v i - x.ofLp i) (WithLp.ofLp_add 2 x (L x))
      _ = (L x).ofLp i := add_sub_cancel_left (x.ofLp i) ((L x).ofLp i)
  have hX : ContDiff ℝ 1 (fun x : E => x+L x) := by
    simpa only [L,one_mul,one_smul,add_smul,add_assoc] using
      manuscript_actual_polynomial_normal_smooth d P 1 1
  have hDiff : Differentiable ℝ L := by
    have he : (fun x : E => x+L x-x)=L := funext (fun x => add_sub_cancel_left x (L x))
    rw [← he]
    exact (hX.differentiable one_ne_zero).sub differentiable_id
  have hDer (i j : Fin d) : ∃ D : MvPolynomial (Fin d) ℝ, ∀ x : E,
      MvPolynomial.eval x.ofLp D=(fderiv ℝ L x (e j)).ofLp i := by
    obtain ⟨D,hD⟩ := manuscript_polynomial_coordinate_derivative_realization d (U i) (e j).ofLp
    refine ⟨D,fun x => ?_⟩
    have hLine : HasDerivAt (fun t : ℝ => x+t • e j) (e j) 0 := by
      have hRay : HasDerivAt (fun t : ℝ => t • e j) (e j) 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (e j)
      rw [hasDerivAt_iff_hasFDerivAt]
      exact (hasFDerivAt_const_add_iff x).2 (HasDerivAt.hasFDerivAt hRay)
    have hL : HasFDerivAt L (fderiv ℝ L x) ((fun t : ℝ => x+t • e j) 0) := by
      simpa only [zero_smul,add_zero] using (hDiff x).hasFDerivAt
    have hLLine : HasDerivAt (fun t : ℝ => L (x+t • e j))
        (fderiv ℝ L x (e j)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (f := fun t : ℝ => x + t • e j) (l := L) hL hLine
    let pr : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hPr : HasFDerivAt (fun y : E => pr y) pr (L (x+(0:ℝ) • e j)) :=
      pr.hasFDerivAt
    have hLp : HasDerivAt (fun t : ℝ => EuclideanSpace.proj (𝕜 := ℝ) i (L (x+t • e j)))
        ((fderiv ℝ L x (e j)).ofLp i) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (f := fun t : ℝ => L (x+t • e j)) (l := fun y : E => pr y) hPr hLLine
    have hEq : (fun t : ℝ => MvPolynomial.eval
      (fun l => x.ofLp l+t*(e j).ofLp l) (U i)) =
      fun t => EuclideanSpace.proj (𝕜 := ℝ) i (L (x+t • e j)) := by
      funext t
      have hCoords : (x+t • e j).ofLp =
          (fun l : Fin d => x.ofLp l+t*(e j).ofLp l) := calc
        (x+t • e j).ofLp = x.ofLp + (t • e j).ofLp :=
          WithLp.ofLp_add 2 x (t • e j)
        _ = x.ofLp + t • (e j).ofLp :=
          congrArg (fun v : Fin d → ℝ => x.ofLp + v) (WithLp.ofLp_smul 2 t (e j))
        _ = _ := rfl
      calc
        _ = MvPolynomial.eval (x+t • e j).ofLp (U i) :=
          congrArg (fun v : Fin d → ℝ => MvPolynomial.eval v (U i)) hCoords.symm
        _ = (L (x+t • e j)).ofLp i := hU i (x+t • e j)
        _ = _ := rfl
    have hd := hD x.ofLp
    rw [hEq] at hd
    exact hd.unique hLp
  choose D hD using hDer
  exact ⟨D,fun x i j => hD i j x⟩

end TuranConvex
