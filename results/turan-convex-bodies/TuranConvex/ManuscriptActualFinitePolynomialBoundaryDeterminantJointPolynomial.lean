module
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Determinant
import TuranConvex.ManuscriptActualGaussIncrementDerivativePolynomialEntries
import TuranConvex.ManuscriptActualFinitePolynomialNormalCoercivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open Set Metric
open scoped BigOperators
namespace TuranConvex

/-- The actual augmented tangent determinant of the whole fixed
finite family is jointly polynomial in the signed parameter and in
the normal. Its real ambient polynomial coefficients are independent
of the observation direction. It is the same M used by the physical
boundary Fourier formula. -/
public theorem manuscript_actual_finite_polynomial_boundary_determinant_joint_polynomial
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    ∃ A : Polynomial (MvPolynomial (Fin (d+1)) ℝ), ∃ δ>0,
      ∀ s : ℝ, |s|<δ → ∀ w : S,
        let n := (innerSL ℝ w.val).toLinearMap
        let tangentProj := (LinearMap.id : E →ₗ[ℝ] E)-n.smulRight w.val
        let M := ((fderiv ℝ (X s) w.val).toLinearMap.comp tangentProj)+n.smulRight w.val
        Polynomial.eval₂ (MvPolynomial.eval w.val.ofLp) s A = M.det := by
  classical
  intro E S p G X
  let Y := fun j (x : E) => p j x • x+G j x
  let b : OrthonormalBasis (Fin (d+1)) ℝ E := EuclideanSpace.basisFun _ _
  have hEntries (j : Fin m) := manuscript_actual_gauss_increment_derivative_polynomial_entries
    (d+1) (P j)
  choose C hC using hEntries
  let A := MvPolynomial (Fin (d+1)) ℝ
  let z := fun i : Fin (d+1) => MvPolynomial.X i (R := ℝ)
  let D := fun j i l => C j i l-z l*(∑ k : Fin (d+1), C j i k*z k)
  let H : Matrix (Fin (d+1)) (Fin (d+1)) (Polynomial A) := fun i l =>
    Polynomial.C (if i=l then 1 else 0)+
      ∑ j : Fin m, Polynomial.X^(j.val+1)*Polynomial.C (D j i l)
  obtain ⟨δ,hδ,hDer⟩ := manuscript_actual_finite_polynomial_normal_coercivity d m P
  refine ⟨H.det,δ,hδ,?_⟩
  intro s hs w n tangentProj M
  let ρ : Polynomial A →+* ℝ := Polynomial.eval₂RingHom (MvPolynomial.eval w.val.ofLp) s
  let L := fun j => fderiv ℝ (Y j) w.val
  have hθ : ‖w.val‖=1 := mem_sphere_zero_iff_norm.mp w.property
  have hF := (hDer s hs w.val hθ).1.fderiv
  have hBasis (k : Fin (d+1)) : b k = EuclideanSpace.single k (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (ι := Fin (d+1)) (𝕜 := ℝ) k
  have hLn (j : Fin m) (i k : Fin (d+1)) :
      (L j (b k)).ofLp i = MvPolynomial.eval w.val.ofLp (C j i k) := by
    rw [hBasis k]
    exact (hC j w.val i k).symm
  have hW : (∑ k : Fin (d+1), w.val.ofLp k • b k)=w.val := by
    exact b.toBasis.sum_repr w.val
  have hLW (j : Fin m) (i : Fin (d+1)) :
      (L j w.val).ofLp i = ∑ k : Fin (d+1), w.val.ofLp k*
        MvPolynomial.eval w.val.ofLp (C j i k) := by
    calc
      _ = (L j (∑ k : Fin (d+1), w.val.ofLp k • b k)).ofLp i :=
        congrArg (fun u : E => (L j u).ofLp i) hW.symm
      _ = _ := by
        rw [map_sum]
        change (EuclideanSpace.proj (𝕜 := ℝ) i)
          (∑ k : Fin (d+1), L j (w.val.ofLp k • b k)) = _
        simp only [map_sum,map_smul,smul_eq_mul]
        refine Finset.sum_congr rfl ?_
        intro k _
        calc
          w.val.ofLp k * (EuclideanSpace.proj (𝕜 := ℝ) i) (L j (b k)) =
              w.val.ofLp k * (L j (b k)).ofLp i := rfl
          _ = _ := congrArg (fun q : ℝ => w.val.ofLp k * q) (hLn j i k)
  have hM (u : E) :
      M u=u+∑ j : Fin m, s^(j.val+1) • (L j (u-n u • w.val)) := by
    have hSu : (∑ j : Fin m, s^(j.val+1) • L j) (u-n u • w.val) =
        ∑ j : Fin m, s^(j.val+1) • (L j (u-n u • w.val)) :=
      map_sum (ContinuousLinearMap.apply ℝ E (u-n u • w.val))
        (fun j : Fin m => s^(j.val+1) • L j) Finset.univ
    change (fderiv ℝ (X s) w.val) (u-n u • w.val)+n u • w.val = _
    rw [hF]
    change ((u-n u • w.val)+(∑ j : Fin m, s^(j.val+1) • L j) (u-n u • w.val))+
      n u • w.val = _
    rw [hSu]
    abel
  have hMat : ρ.mapMatrix H = LinearMap.toMatrix b.toBasis b.toBasis M := by
    ext i l
    rw [LinearMap.toMatrix_apply]
    change ρ (H i l) = (M (b l)).ofLp i
    have hn : n (b l) = w.val.ofLp l :=
      EuclideanSpace.inner_basisFun_real (Fin (d+1)) w.val l
    have he : (b l).ofLp i = (if i=l then 1 else 0) := calc
      (b l).ofLp i = (EuclideanSpace.single l (1 : ℝ)).ofLp i :=
        congrArg (fun x : E => x.ofLp i) (hBasis l)
      _ = _ := PiLp.single_apply 2 ℝ l (1 : ℝ) i
    have hEvalC (q : A) : ρ (Polynomial.C q) = MvPolynomial.eval w.val.ofLp q :=
      Polynomial.eval₂_C (MvPolynomial.eval w.val.ofLp) s
    have hEvalX : ρ Polynomial.X = s :=
      Polynomial.eval₂_X (MvPolynomial.eval w.val.ofLp) s
    have hDelta : MvPolynomial.eval w.val.ofLp (if i=l then (1 : A) else 0) =
        (if i=l then (1 : ℝ) else 0) := by
      by_cases h : i=l <;> simp [h]
    let coord : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hRow (j : Fin m) : coord (L j (b l-w.val.ofLp l • w.val)) =
        MvPolynomial.eval w.val.ofLp (C j i l) -
          w.val.ofLp l * (∑ k : Fin (d+1), MvPolynomial.eval w.val.ofLp (C j i k) * w.val.ofLp k) := by
      change (coord.comp (L j)) (b l-w.val.ofLp l • w.val) = _
      rw [map_sub,map_smul]
      change (L j (b l)).ofLp i - w.val.ofLp l * (L j w.val).ofLp i = _
      rw [hLn j i l,hLW j i]
      have hOrder : (∑ k : Fin (d+1), w.val.ofLp k * MvPolynomial.eval w.val.ofLp (C j i k)) =
          ∑ k : Fin (d+1), MvPolynomial.eval w.val.ofLp (C j i k) * w.val.ofLp k :=
        Finset.sum_congr rfl (fun k _ => mul_comm _ _)
      rw [hOrder]
    have hRight :
        (b l + ∑ j : Fin m, s^(j.val+1) • (L j (b l-w.val.ofLp l • w.val))).ofLp i =
        (if i=l then 1 else 0) +
          ∑ j : Fin m, s^(j.val+1) *
            (MvPolynomial.eval w.val.ofLp (C j i l) -
              w.val.ofLp l * ∑ k : Fin (d+1), MvPolynomial.eval w.val.ofLp (C j i k) * w.val.ofLp k) := by
      change coord (b l + ∑ j : Fin m, s^(j.val+1) • (L j (b l-w.val.ofLp l • w.val))) = _
      have hc : coord (b l) = (if i=l then 1 else 0) := he
      rw [map_add,map_sum,hc]
      apply congrArg (fun r : ℝ => (if i=l then 1 else 0)+r)
      refine Finset.sum_congr rfl ?_
      intro j _
      calc
        _ = s^(j.val+1) • coord (L j (b l-w.val.ofLp l • w.val)) := coord.map_smul _ _
        _ = s^(j.val+1) * coord (L j (b l-w.val.ofLp l • w.val)) := smul_eq_mul _ _
        _ = _ := congrArg (fun r : ℝ => s^(j.val+1)*r) (hRow j)
    rw [hM,hn,hRight]
    simp only [H,map_add,map_sum,map_mul,map_pow,hEvalC,hEvalX,D,z,map_sub,
      MvPolynomial.eval_X,hDelta]
  change ρ H.det=M.det
  rw [ρ.map_det,hMat,LinearMap.det_toMatrix]

end TuranConvex
