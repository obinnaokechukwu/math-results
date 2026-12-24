module
public import TuranConvex.ManuscriptActualMixedMomentFunctionalUniformLipschitz
public import TuranConvex.ManuscriptActualCentreSphericalMomentRatio
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace TuranConvex

/-- The literal actual mixed moment functional is additive across a
finite angular/radial coefficient mixture. All angular row
integrability follows from compact continuity and true normalized
Haar moments, not a supplied scalar functional. -/
public theorem manuscript_actual_mixed_moment_finite_mixture
    (d r : ℕ) (C : Fin (r+1)→Fin (r+1)→ℝ)
    (a : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→Fin (r+1)→ℝ)
    (g : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→ℝ)
    (ha : ∀ j,Continuous (fun θ=>a θ j)) (hg : Continuous g) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let q := fun (θ:S) (k:Fin (r+1))=>∑ j:Fin (r+1),a θ j*C j k
    manuscript_actual_mixed_moment_functional d r q g =
      ∑ j:Fin (r+1), manuscript_actual_mixed_moment_functional d r
        (fun θ k=>a θ j*C j k) g := by
  intro E S q
  let μ : Measure E := volume
  let ν := μ.toSphere
  let σ := (ν univ)⁻¹ • ν
  let D : ℝ := d+1
  let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0,by
    rw [mem_sphere,dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
  let z := fun k:ℕ=>∫ θ:S,(inner ℝ (e:E) (θ:E))^(2*k) ∂σ
  let W := fun (k:Fin (r+1)) (θ ω:S)=>(inner ℝ (θ:E) (ω:E))^(2*k.val)
  let I := fun (k:Fin (r+1)) (θ:S)=>∫ ω:S,W k θ ω*g ω ∂σ
  let M₀ := fun (θ:S) (k:Fin (r+1))=>(D/(d+1+(2*k.val:ℕ):ℝ))*∫ ω:S,W k θ ω ∂σ
  let M₁ := fun (θ:S) (k:Fin (r+1))=>D*I k θ-
    M₀ θ k*(D*(∫ ω:S,g ω ∂σ)+((2*k.val:ℕ):ℝ)*g θ)
  let f := fun (j k:Fin (r+1)) (θ:S)=>(a θ j*C j k/z k.val)*M₁ θ k
  have hν0 : ν univ≠0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  let _ : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ=1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hWc (k:Fin (r+1)) : Continuous (Function.uncurry (W k)) :=
    (((continuous_subtypeVal : Continuous (fun θ:S=>(θ:E))).comp continuous_fst).inner
      ((continuous_subtypeVal : Continuous (fun θ:S=>(θ:E))).comp continuous_snd)).pow _
  have hI (j k:Fin (r+1)) : Integrable (fun θ:S=>a θ j*I k θ) σ := by
    let F := fun p:S×S=>a p.1 j*W k p.1 p.2*g p.2
    have hF : Continuous F := (((ha j).comp continuous_fst).mul (hWc k)).mul (hg.comp continuous_snd)
    have hFi : Integrable F (σ.prod σ) :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine hFi.integral_prod_left.congr (Filter.Eventually.of_forall (fun θ=>?_))
    change (∫ ω:S,a θ j*W k θ ω*g ω ∂σ)=a θ j*(∫ ω:S,W k θ ω*g ω ∂σ)
    simp_rw [mul_assoc]
    exact integral_const_mul _ _
  have hM₀ (θ:S) (k:Fin (r+1)) : M₀ θ k=(D/(d+1+(2*k.val:ℕ):ℝ))*z k.val := by
    have hh := ((manuscript_actual_centre_spherical_moment_ratio d k.val e).2 θ).1
    change (∫ ω:S,W k θ ω ∂σ)=z k.val at hh
    dsimp only [M₀]
    rw [hh]
  have hFInt (j k:Fin (r+1)) : Integrable (f j k) σ := by
    let m := (D/(d+1+(2*k.val:ℕ):ℝ))*z k.val
    have hContinuous : Continuous (fun θ:S=>a θ j*m*(D*(∫ ω:S,g ω ∂σ)+((2*k.val:ℕ):ℝ)*g θ)) :=
      ((ha j).mul continuous_const).mul (continuous_const.add (continuous_const.mul hg))
    have hContInt : Integrable (fun θ:S=>a θ j*m*(D*(∫ ω:S,g ω ∂σ)+((2*k.val:ℕ):ℝ)*g θ)) σ :=
      hContinuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hInt := ((hI j k).const_mul D).sub hContInt
    refine (hInt.const_mul (C j k/z k.val)).congr (Filter.Eventually.of_forall (fun θ=>?_))
    change (C j k/z k.val)*(D*(a θ j*I k θ)-a θ j*m*(D*(∫ ω:S,g ω ∂σ)+((2*k.val:ℕ):ℝ)*g θ))=
      (a θ j*C j k/z k.val)*M₁ θ k
    dsimp only [M₁]
    rw [hM₀]
    dsimp only [m]
    ring
  have hRow (j:Fin (r+1)) : Integrable (fun θ:S=>∑ k:Fin (r+1),f j k θ) σ :=
    integrable_finsetSum _ (fun k _=>hFInt j k)
  have hMix (θ:S) : (∑ k:Fin (r+1),(q θ k/z k.val)*M₁ θ k)=
      ∑ j:Fin (r+1),∑ k:Fin (r+1),f j k θ := by
    dsimp only [q]
    simp_rw [Finset.sum_div,Finset.sum_mul]
    rw [Finset.sum_comm]
  change (∫ θ:S,∑ k:Fin (r+1),(q θ k/z k.val)*M₁ θ k ∂σ)=
    ∑ j:Fin (r+1),(∫ θ:S,∑ k:Fin (r+1),f j k θ ∂σ)
  rw [show (fun θ:S=>∑ k:Fin (r+1),(q θ k/z k.val)*M₁ θ k)=
    (fun θ:S=>∑ j:Fin (r+1),∑ k:Fin (r+1),f j k θ) from funext hMix]
  exact integral_finsetSum _ (fun j _=>hRow j)

end TuranConvex
