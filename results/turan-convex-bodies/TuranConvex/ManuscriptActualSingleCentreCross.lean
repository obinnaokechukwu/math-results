module
public import TuranConvex.ManuscriptActualOrthogonalCentreRowFormula
public import TuranConvex.ManuscriptActualMixedMomentFunctionalUniformLipschitz
import TuranConvex.CompactKernelOrthogonalIntegralZero
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace TuranConvex

/-- Actual mixed moment functional for a single true radial orthogonal
component and an angular field orthogonal to its directional kernel.
The cross term reduces exactly to minus D times the angular pairing. -/
public theorem manuscript_actual_single_centre_cross
    (d r : ℕ) (c : Fin (r+1)→ℝ)
    (a g : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→ℝ)
    (ha : Continuous a) (hg : Continuous g)
    (hSum : (∑ k,c k)=1)
    (hOrth : (∑ k,c k*(((d+1:ℝ)/2)/((d+1:ℝ)/2+(k.val:ℝ))))=0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let W := fun (k:Fin (r+1)) (θ ω:S) => (inner ℝ (θ:E) (ω:E))^(2*k.val)
    (∀ k:Fin (r+1), c k≠0 → ∀ ω:S, (∫ θ:S,a θ*W k θ ω ∂σ)=0) →
    manuscript_actual_mixed_moment_functional d r (fun θ k=>a θ*c k) g =
      -(d+1:ℝ)*(∫ θ:S,a θ*g θ ∂σ) := by
  intro E S μ ν σ W hWOrth
  let D : ℝ := d+1
  let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0,by
    rw [mem_sphere,dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
  let z := fun j:ℕ => ∫ θ:S,(inner ℝ (e:E) (θ:E))^(2*j) ∂σ
  let I := fun (k:Fin (r+1)) (θ:S) => ∫ ω:S,W k θ ω*g ω ∂σ
  let M₀ := fun (θ:S) (j:ℕ) => (D/(d+1+(2*j:ℕ):ℝ))*
    ∫ ω:S,(inner ℝ (θ:E) (ω:E))^(2*j) ∂σ
  let M₁ := fun (θ:S) (j:ℕ) => D*(∫ ω:S,(inner ℝ (θ:E) (ω:E))^(2*j)*g ω ∂σ)-
    M₀ θ j*(D*(∫ ω:S,g ω ∂σ)+((2*j:ℕ):ℝ)*g θ)
  have hν0 : ν univ≠0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ=1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hRow (θ:S) :
      (∑ k:Fin (r+1),(c k/z k.val)*M₁ θ k.val) =
        D*((∑ k:Fin (r+1),(c k/z k.val)*I k θ)-g θ) :=
    manuscript_actual_orthogonal_centre_row_formula d r c g hSum hOrth θ
  have hWc (k:Fin (r+1)) : Continuous (Function.uncurry (W k)) :=
    (((continuous_subtypeVal : Continuous (fun θ:S=>(θ:E))).comp continuous_fst).inner
      ((continuous_subtypeVal : Continuous (fun θ:S=>(θ:E))).comp continuous_snd)).pow _
  have hInt (k:Fin (r+1)) : Integrable (fun θ:S=>a θ*I k θ) σ := by
    let f := fun p:S×S=>a p.1*W k p.1 p.2*g p.2
    have hf : Continuous f := ((ha.comp continuous_fst).mul (hWc k)).mul (hg.comp continuous_snd)
    have hfi : Integrable f (σ.prod σ) :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine hfi.integral_prod_left.congr (Filter.Eventually.of_forall (fun θ=>?_))
    change (∫ ω:S,a θ*W k θ ω*g ω ∂σ)=a θ*(∫ ω:S,W k θ ω*g ω ∂σ)
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  have hCancel (k:Fin (r+1)) (hk:c k≠0) : (∫ θ:S,a θ*I k θ ∂σ)=0 :=
    compact_kernel_orthogonal_integral_zero σ a g (W k) ha hg (hWc k) (hWOrth k hk)
  have hAG : Integrable (fun θ:S=>a θ*g θ) σ :=
    (ha.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let f (k:Fin (r+1)) (θ:S) := (c k/z k.val)*(a θ*I k θ)
  have hf (k:Fin (r+1)) : Integrable (f k) σ := (hInt k).const_mul _
  have hFS : Integrable (fun θ:S=>∑ k:Fin (r+1),f k θ) σ :=
    integrable_finsetSum _ (fun k _=>hf k)
  have hEq (θ:S) : (∑ k:Fin (r+1),((a θ*c k)/z k.val)*M₁ θ k.val) =
      D*((∑ k:Fin (r+1),f k θ)-a θ*g θ) := by
    calc
      _ = a θ*(∑ k:Fin (r+1),(c k/z k.val)*M₁ θ k.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = D*(a θ*((∑ k:Fin (r+1),(c k/z k.val)*I k θ)-g θ)) := by
        rw [hRow θ]
        ring
      _ = _ := by
        have hsum : a θ*(∑ k:Fin (r+1),(c k/z k.val)*I k θ)=∑ k:Fin (r+1),f k θ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          dsimp only [f]
          ring
        rw [mul_sub,hsum]
  change (∫ θ:S,∑ k:Fin (r+1),((a θ*c k)/z k.val)*M₁ θ k.val ∂σ)=_
  calc
    _ = ∫ θ:S,D*((∑ k:Fin (r+1),f k θ)-a θ*g θ) ∂σ :=
      integral_congr_ae (Filter.Eventually.of_forall hEq)
    _ = D*((∑ k:Fin (r+1), ∫ θ:S,f k θ ∂σ)-(∫ θ:S,a θ*g θ ∂σ)) := by
      rw [integral_const_mul,integral_sub hFS hAG,integral_finsetSum _ (fun k _=>hf k)]
    _ = _ := by
      have hh : (∑ k:Fin (r+1),∫ θ:S,f k θ ∂σ)=0 := by
        apply Finset.sum_eq_zero
        intro k _
        change (∫ θ:S,(c k/z k.val)*(a θ*I k θ) ∂σ)=0
        rw [integral_const_mul]
        by_cases hk:c k=0
        · rw [hk,zero_div,zero_mul]
        · rw [hCancel k hk,mul_zero]
      rw [hh]
      change D*(0-(∫ θ:S,a θ*g θ ∂σ)) = -D*(∫ θ:S,a θ*g θ ∂σ)
      ring

end TuranConvex
