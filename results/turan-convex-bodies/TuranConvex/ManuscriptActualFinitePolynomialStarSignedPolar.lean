module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.Determinant
import TuranConvex.ManuscriptActualFinitePolynomialStarMap
import TuranConvex.ManuscriptActualFinitePolynomialStarDeterminantPositive
import TuranConvex.ManuscriptActualSignedStarPolarIntegral

open Set Metric MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- The original full finite polynomial body on one signed activation
interval, with its actual oriented star determinant and the true
measured positive radial chart. Applies to literal Fourier and
cutoff directional-derivative tests on this same body. -/
public theorem manuscript_actual_finite_polynomial_star_signed_polar
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let A := fun (s : ℝ) (x : E) =>
      manuscriptStarHomogeneousDifferential (X s) x (fderiv ℝ (X s) (‖x‖⁻¹ • x))
    ∃ δ>0, ∀ s : ℝ, |s|<δ →
      ∀ (f : E → ℂ) (g : S × ℝ → ℂ), Continuous g →
        (∀ w : S, ∀ r : ℝ, 0<r → f (r • X s w.val)=g (w,r)) →
        (∫ x in K s, f x ∂μ) =
          ∫ w : S, (∫ r in Ioc (0:ℝ) 1, (r^d*(A s w.val).det) • g (w,r)) ∂μ.toSphere := by
  intro E S μ p G Y h X K A
  obtain ⟨δT,hδT,hStar⟩ := manuscript_actual_finite_polynomial_star_map d m P he
  obtain ⟨δA,hδA,hDet⟩ := manuscript_actual_finite_polynomial_star_determinant_positive d m P he
  refine ⟨min δT δA,lt_min hδT hδA,?_⟩
  intro s hs f g hg hPull
  obtain ⟨_,hBij,_,_,hImage⟩ := hStar s (hs.trans_le (min_le_left _ _))
  obtain ⟨hC,hDA⟩ := hDet s (hs.trans_le (min_le_right _ _))
  have hP : ∀ w : S, 0≤(A s w.val).det := fun w =>
    (hDA w.val (ne_of_mem_sphere w.property one_ne_zero)).2.2.le
  have hEq := manuscript_actual_signed_star_polar_integral μ (K s) (X s) (fderiv ℝ (X s))
    hBij.1 hImage (fun x hx => (hDA x hx).1) hC hP f g hg hPull
  have hDim : Module.finrank ℝ E-1=d :=
    (congrArg (fun n : ℕ => n-1) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1))).trans
      (Nat.add_sub_cancel d 1)
  rw [hDim] at hEq
  exact hEq

end TuranConvex
