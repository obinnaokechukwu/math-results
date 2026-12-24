module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanCapAndKernelCenterIndependent
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset

public section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace TuranConvex

theorem compareShapeVariation_manuscriptEuclideanZonalKernel_isPolynomial
    (d : ℕ) (hd : 0 < d) (n : ℕ)
    (x₀ : sphere (0:EuclideanSpace ℝ (Fin d)) 1)
    (f : C(sphere (0:EuclideanSpace ℝ (Fin d)) 1,ℝ)) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
    let K (x y : sphere (0:E) 1) := ((1+inner ℝ (x:E) (y:E))/2)^n
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ x : sphere (0:E) 1,
      MvPolynomial.eval (fun i => (x:E) i) P =
        (∫ y, K x y*f y ∂σ)/(∫ y, K x y ∂σ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S := sphere (0:E) 1
  let μ : Measure E := volume
  let σ := ((μ.toSphere univ)⁻¹ • μ.toSphere)
  let K (x y : S) := ((1+inner ℝ (x:E) (y:E))/2)^n
  let Z (x : S) := ∫ y, K x y ∂σ
  let J := Fin n → Option (Fin d)
  let L : Option (Fin d) → MvPolynomial (Fin d) ℝ := fun i =>
    i.elim 1 MvPolynomial.X
  let A (x : E) (i : Option (Fin d)) : ℝ := i.elim 1 (fun k => x k)
  let W (i : J) (x : E) : ℝ := ∏ k, A x (i k)
  let D (i : J) : ℝ := ∫ y : S, W i (y:E)*f y ∂σ
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ i : J, MvPolynomial.C (D i / ((2:ℝ)^n*Z x₀)) * ∏ k, L (i k)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hWc (i : J) : Continuous (W i) := by
    dsimp only [W]
    apply continuous_finsetProd
    intro k _
    change Continuous (fun x : E => A x (i k))
    generalize i k = o
    cases o with
    | none => simpa only [A,Option.elim_none] using (continuous_const : Continuous (fun _ : E => (1:ℝ)))
    | some l =>
      exact PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) l
  have hInt (i : J) : Integrable (fun y : S => W i (y:E)*f y) σ := by
    have hC := ((hWc i).comp continuous_subtypeVal).mul f.continuous
    exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEval (x : E) (i : Option (Fin d)) :
      MvPolynomial.eval (fun k => x k) (L i) = A x i := by
    cases i <;> simp [L,A]
  have hExp (x y : E) :
      (1+inner ℝ x y)^n = ∑ i : J, W i x * W i y := by
    have hh : 1+inner ℝ x y = ∑ i : Option (Fin d), A x i*A y i := by
      rw [PiLp.inner_apply,Fintype.sum_option]
      simp only [A,Option.elim_none,Option.elim_some,one_mul,Real.inner_apply]
    rw [hh,Fintype.sum_pow]
    exact Finset.sum_congr rfl (fun i _ => Finset.prod_mul_distrib)
  have hNumer (x : S) :
      (∫ y : S, (1+inner ℝ (x:E) (y:E))^n*f y ∂σ) = ∑ i : J, D i * W i (x:E) := by
    calc
      _ = ∫ y : S, ∑ i : J, W i (x:E)*(W i (y:E)*f y) ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change (1+inner ℝ (x:E) (y:E))^n*f y =
          ∑ i : J, W i (x:E)*(W i (y:E)*f y)
        rw [hExp,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
      _ = ∑ i : J, ∫ y : S, W i (x:E)*(W i (y:E)*f y) ∂σ :=
        integral_finsetSum _ (fun i _ => (hInt i).const_mul _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_const_mul]
        exact mul_comm _ _
  have hPoly (x : E) : MvPolynomial.eval (fun i => x i) P =
      (∑ i : J, D i*W i x)/((2:ℝ)^n*Z x₀) := by
    simp only [P,map_sum,map_mul,MvPolynomial.eval_C,map_prod,hEval,W]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => (mul_div_right_comm _ _ _).symm)
  refine ⟨P,?_⟩
  intro x
  change MvPolynomial.eval (fun i => (x:E) i) P =
    (∫ y, K x y*f y ∂σ)/Z x
  have hZ : Z x = Z x₀ :=
    (compareShapeVariation_manuscriptEuclideanCapAndKernelCenterIndependent d hd 0 n x x₀).2
  have hScale : (∫ y, K x y*f y ∂σ) =
      (∫ y : S, (1+inner ℝ (x:E) (y:E))^n*f y ∂σ)/(2:ℝ)^n := by
    simp only [K,div_pow,div_mul_eq_mul_div,integral_div]
    rfl
  rw [hPoly,hZ,hScale,hNumer,div_div]

end TuranConvex
