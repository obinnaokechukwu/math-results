module
public import TuranConvex.CompareShapeVariationPolynomialTangentGradientProperties
public import TuranConvex.ManuscriptActualGeometricQuadraticUniformContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open MeasureTheory Metric Set
open scoped ENNReal
namespace TuranConvex

/-- The manuscript's C¹ approximation actually makes the geometric
quadratic residual arbitrarily small, with its true Haar law. The
absolute estimate does not need a separate spectral gap theorem. -/
theorem manuscript_actual_geometric_residual_small
    {d : ℕ}
    (F : C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,ℝ))
    (G : C(sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,EuclideanSpace ℝ (Fin (d+1))))
    (P : MvPolynomial (Fin (d+1)) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hF : ∀ x : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,
      |F x-MvPolynomial.eval x.val.ofLp P| ≤ ε)
    (hG : ∀ x : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1,
      ‖G x-compareShapeVariation_polynomialTangentGradient (d+1) P x.val‖ ≤ ε) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let D : ℝ := (d+1:ℕ)
    let f (x : sphere (0:E) 1) := F x-MvPolynomial.eval x.val.ofLp P
    let g (x : sphere (0:E) 1) := G x-compareShapeVariation_polynomialTangentGradient (d+1) P x.val
    |D/2*(∫ θ, ‖g θ‖^2 ∂σ)-D^2*((∫ θ,(f θ)^2 ∂σ)-(∫ θ,f θ ∂σ)^2)| ≤
      (D+4*D^2)*ε^2 := by
  intro E μ σ D f g
  have hpc : Continuous (fun x : E => MvPolynomial.eval x.ofLp P) :=
    (compareShapeVariation_euclideanPolynomial_contDiff (d+1) P).continuous
  have hgc : Continuous (compareShapeVariation_polynomialTangentGradient (d+1) P) :=
    (compareShapeVariation_polynomialTangentGradient_properties (d+1) P).1
  have hfm : Measurable f := F.continuous.measurable.sub (hpc.comp continuous_subtypeVal).measurable
  have hgm : Measurable g := G.continuous.measurable.sub (hgc.comp continuous_subtypeVal).measurable
  have hzF (_x : sphere (0:E) 1) : |(0:ℝ)| ≤ ε := by simpa only [abs_zero] using hε
  have hzG (_x : sphere (0:E) 1) : ‖(0:E)‖ ≤ ε := by simpa only [norm_zero] using hε
  have hh := manuscript_actual_geometric_quadratic_uniform_continuity
    f (fun _ => (0:ℝ)) g (fun _ => (0:E)) ε ε ε ε
    hfm measurable_const hgm measurable_const hF hzF hG hzG
    (fun x => by simpa only [sub_zero] using hF x)
    (fun x => by simpa only [sub_zero] using hG x)
  simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero,sub_zero,mul_zero] at hh
  calc
    _ ≤ D*ε*ε+4*D^2*ε*ε := hh
    _ = _ := by ring

end TuranConvex
