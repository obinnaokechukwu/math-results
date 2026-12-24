module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanZonalKernelUniformC0
public import TuranConvex.CompareShapeVariationPolynomialTangentGradientProperties
import TuranConvex.CompareShapeVariationTangentWedgeUniformNorm
import Mathlib.Tactic.Ring

public section
open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- The actual input wedge observable on the literal unit sphere. -/
@[expose] noncomputable def compareShapeVariation_sphereWedgeObservable
    (d : ℕ) (i j : Fin d)
    (G : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin d))) :
    C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1,ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  have hx (k : Fin d) : Continuous (fun x : S => (x:E) k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).comp continuous_subtypeVal
  have hg (k : Fin d) : Continuous (fun x : S => G x k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).comp G.continuous
  exact ⟨fun x => (x:E) j*G x i-(x:E) i*G x j, (hx j).mul (hg i) |>.sub ((hx i).mul (hg j))⟩

/-- The actual finite plane identities and literal normalized zone
convergence imply uniform convergence of the projected polynomial gradient. -/
theorem compareShapeVariation_manuscriptZonalPolynomial_gradientUniform
    (d : ℕ) (hd : 0 < d)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (G : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, EuclideanSpace ℝ (Fin d)))
    (hG : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, inner ℝ (G x) x.val = 0)
    (P : ℕ → MvPolynomial (Fin d) ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let K (n : ℕ) (x y : S) := ((1+inner ℝ (x:E) (y:E))/2)^n
    let A (n : ℕ) (v : C(S,ℝ)) (z : S) := (∫ y, K n z y*v y ∂σ)/(∫ y, K n z y ∂σ)
    let g (n : ℕ) (x : S) := compareShapeVariation_polynomialTangentGradient d (P n) (x:E)
    (∀ (n : ℕ) (i j : Fin d), i ≠ j → ∀ x : S,
      (x:E) j*g n x i - (x:E) i*g n x j =
        A n (compareShapeVariation_sphereWedgeObservable d i j G) x) →
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : S, ‖g n x - G x‖ < ε := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  let μ : Measure E := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let K (n : ℕ) (x y : S) := ((1+inner ℝ (x:E) (y:E))/2)^n
  let A (n : ℕ) (v : C(S,ℝ)) (z : S) := (∫ y, K n z y*v y ∂σ)/(∫ y, K n z y ∂σ)
  let g (n : ℕ) (x : S) := compareShapeVariation_polynomialTangentGradient d (P n) (x:E)
  dsimp only
  intro hW
  have hn (x : S) : ‖(x:E)‖ = 1 := by
    exact mem_sphere_zero_iff_norm.mp x.property
  have hg (n : ℕ) (x : S) : inner ℝ (x:E) (g n x - G x) = 0 := by
    have hp : inner ℝ (g n x) (x:E) = 0 :=
      (compareShapeVariation_polynomialTangentGradient_properties d (P n)).2 (x:E) (hn x)
    rw [real_inner_comm, inner_sub_left, hp, hG x, sub_zero]
  apply compareShapeVariation_tangentWedge_uniformNorm d S (fun x => (x:E))
    (fun n x => g n x - G x) hn hg
  intro i j ε hε
  by_cases hij : i = j
  · subst j
    exact ⟨0, fun n _ x => by simp only [sub_self,abs_zero]; exact hε.le⟩
  · let W := compareShapeVariation_sphereWedgeObservable d i j G
    obtain ⟨N,hN⟩ :=
      (compareShapeVariation_manuscriptEuclideanZonalKernelUniformC0 d hd x₀ W).2 ε hε
    refine ⟨N, fun n hnN x => ?_⟩
    have hErr : |A n W x-W x| < ε := hN n hnN x
    have heq : (x:E) j*(g n x-G x) i-(x:E) i*(g n x-G x) j =
        ((x:E) j*g n x i-(x:E) i*g n x j) - W x := by
      change (x:E) j*(g n x-G x) i-(x:E) i*(g n x-G x) j =
        ((x:E) j*g n x i-(x:E) i*g n x j) - ((x:E) j*G x i-(x:E) i*G x j)
      simp only [PiLp.sub_apply]
      ring
    rw [heq, hW n i j hij x]
    exact hErr.le

end TuranConvex
