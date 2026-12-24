module
public import TuranConvex.ManuscriptActualEvenZonalPolynomial
public import TuranConvex.ManuscriptActualZonalIntrinsicWedge

public section
open MeasureTheory Metric Set
open scoped ENNReal
namespace TuranConvex

/-- Manuscript line 1018: literal even ambient polynomials are dense in
the intrinsic C¹ norm of the physical unit sphere. The proof uses
rotation-commuting normalized positive zonal polynomial kernels instead
of the equivalent Gaussian regularization argument in the TeX. -/
theorem compareShapeVariation_actualEvenC1PolynomialDensity
    (d : ℕ) (hd : 0 < d)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin d)))
    (hFc : Continuous (fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => F (y : EuclideanSpace ℝ (Fin d))))
    (hEven : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → F (-x) = F x)
    (hG : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, inner ℝ (G x) x.val = 0)
    (hF : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ y.val).toLinearMap) =>
        F ((z : EuclideanSpace ℝ (Fin d)) + Real.sqrt (1-‖(z : EuclideanSpace ℝ (Fin d))‖^2) • y.val))
      ((innerSL ℝ (G y)).comp (LinearMap.ker ((innerSL ℝ y.val).toLinearMap)).subtypeL) 0) :
    ∀ ε > 0, ∃ P : MvPolynomial (Fin d) ℝ,
      (∀ z : Fin d → ℝ, MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P) ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |MvPolynomial.eval x.val.ofLp P - F x.val| < ε ∧
        ‖compareShapeVariation_polynomialTangentGradient d P x.val - G x‖ < ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  let μ : Measure E := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let f : C(S,ℝ) := ⟨fun y => F (y:E), hFc⟩
  let K (n : ℕ) (x y : S) := ((1+inner ℝ (x:E) (y:E))/2)^n
  let A (n : ℕ) (v : C(S,ℝ)) (z : S) := (∫ y, K n z y*v y ∂σ)/(∫ y, K n z y ∂σ)
  have hf (y : S) : f (compareShapeVariation_sphereIsometry (LinearIsometryEquiv.neg ℝ) y) = f y :=
    hEven (y:E) (mem_sphere_zero_iff_norm.mp y.property)
  choose P hPe hPa using (fun n : ℕ => compareShapeVariation_actualEvenZonalPolynomial d hd n x₀ f hf)
  have hW (n : ℕ) (i j : Fin d) (hij : i ≠ j) (x : S) :
      (x:E) j*compareShapeVariation_polynomialTangentGradient d (P n) (x:E) i -
      (x:E) i*compareShapeVariation_polynomialTangentGradient d (P n) (x:E) j =
      A n (compareShapeVariation_sphereWedgeObservable d i j G) x :=
    compareShapeVariation_actualZonalPolynomial_intrinsicWedge d hd F G hFc hG hF n (P n)
      (hPa n) i j hij x
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := (compareShapeVariation_manuscriptEuclideanZonalKernelUniformC0 d hd x₀ f).2 ε hε
  obtain ⟨N₁,hN₁⟩ := compareShapeVariation_manuscriptZonalPolynomial_gradientUniform d hd x₀ G hG P hW ε hε
  let N := max N₀ N₁
  refine ⟨P N,hPe N,fun x => ⟨?_,hN₁ N (le_max_right _ _) x⟩⟩
  change |MvPolynomial.eval (x:E).ofLp (P N) - f x| < ε
  have heq : MvPolynomial.eval (x:E).ofLp (P N) = A N f x := hPa N x
  rw [heq]
  exact hN₀ N (le_max_left _ _) x

end TuranConvex
