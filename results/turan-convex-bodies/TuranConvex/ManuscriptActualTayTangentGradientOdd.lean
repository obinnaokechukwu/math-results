module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

open scoped BigOperators ContDiff

namespace TuranConvex

/-- Differentiate an actual even ambient function under negation. -/
public theorem manuscript_tay_even_fderiv_odd
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : Differentiable ℝ f)
    (he : ∀ x, f (-x)=f x) (x : E) :
    fderiv ℝ f (-x)= -fderiv ℝ f x := by
  have hNeg : HasFDerivAt (fun y : E => -y) (-ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).neg
  have hComp := (hf (-x)).hasFDerivAt.comp x hNeg
  have hEq : (f ∘ fun y : E => -y)=f := funext he
  rw [hEq] at hComp
  have hDer := hComp.fderiv
  ext v
  have hV := DFunLike.congr_fun hDer v
  have hNegApp : (-ContinuousLinearMap.id ℝ E) v = -v := by simp
  rw [ContinuousLinearMap.comp_apply,hNegApp,map_neg] at hV
  change fderiv ℝ f (-x) v= -(fderiv ℝ f x v)
  simpa only [neg_neg] using (congrArg Neg.neg hV).symm

/-- Differentiation of an actual odd ambient function gives
the same derivative at antipodes. -/
public theorem manuscript_tay_odd_fderiv_even
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : Differentiable ℝ f)
    (ho : ∀ x, f (-x)= -f x) (x : E) :
    fderiv ℝ f (-x)=fderiv ℝ f x := by
  have hNeg : HasFDerivAt (fun y : E => -y) (-ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).neg
  have hComp := (hf (-x)).hasFDerivAt.comp x hNeg
  have hEq : (f ∘ fun y : E => -y)= -f := funext ho
  rw [hEq] at hComp
  have hDer := hComp.fderiv
  rw [fderiv_neg] at hDer
  ext v
  have hV := DFunLike.congr_fun hDer v
  simpa [ContinuousLinearMap.comp_apply] using hV.symm

/-- The literal ambient gradient projection used by the
manuscript is odd for an actual even polynomial. -/
public theorem manuscript_actual_tay_tangent_gradient_odd
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ z : Fin d → ℝ,
      MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P)
    (x : EuclideanSpace ℝ (Fin d)) :
    compareShapeVariation_polynomialTangentGradient d P (-x)=
      -compareShapeVariation_polynomialTangentGradient d P x := by
  let E := EuclideanSpace ℝ (Fin d)
  let p : E → ℝ := fun y => MvPolynomial.eval y.ofLp P
  have hp : Differentiable ℝ p :=
    (compareShapeVariation_euclideanPolynomial_contDiff d P
      : ContDiff ℝ 1 p).differentiable one_ne_zero
  have he' (y : E) : p (-y)=p y := by
    have hZ : (-y).ofLp=(fun i => -y.ofLp i) :=
      (WithLp.ofLp_neg 2 y).trans (by rfl)
    change MvPolynomial.eval (-y).ofLp P=MvPolynomial.eval y.ofLp P
    rw [hZ]
    exact he y.ofLp
  have hD := manuscript_tay_even_fderiv_odd p hp he' x
  let g : E → E := fun y => WithLp.toLp 2
    (fun i => fderiv ℝ p y (EuclideanSpace.single i 1))
  have hg : g (-x)= -g x := by
    change WithLp.toLp 2 (fun i => fderiv ℝ p (-x) (EuclideanSpace.single i 1))=_
    rw [hD]
    have hV : (fun i : Fin d => (-fderiv ℝ p x) (EuclideanSpace.single i 1)) =
        -(fun i : Fin d => fderiv ℝ p x (EuclideanSpace.single i 1)) := by
      funext i
      simp
    calc
      _ = WithLp.toLp 2 (-(fun i : Fin d => fderiv ℝ p x (EuclideanSpace.single i 1))) :=
        congrArg (WithLp.toLp 2) hV
      _ = -g x := WithLp.toLp_neg 2 (fun i : Fin d => fderiv ℝ p x (EuclideanSpace.single i 1))
  change g (-x)-inner ℝ (g (-x)) (-x) • (-x)=
    -(g x-inner ℝ (g x) x • x)
  rw [hg]
  simp [sub_eq_add_neg,add_comm]

end TuranConvex
