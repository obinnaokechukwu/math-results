module
public import TuranConvex.ManuscriptActualCentreAngularMixtureNorm
public import TuranConvex.ManuscriptActualSingleCentreCross
public import TuranConvex.ManuscriptActualMixedMomentFiniteMixture
import TuranConvex.ManuscriptActualRadialJacobiBallFamily
import TuranConvex.ManuscriptActualRadialFiniteCoeffMoment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace TuranConvex

/-- Construct one literal finite continuous radial coefficient family
from actual angular projection tails. Its true Fourier squared norm
and actual mixed moment functional have the same inverse-Gram
coefficients. The angular orthogonality premise is exactly the output of
the true sphere projection filtration. -/
public theorem manuscript_actual_centre_from_orthogonal_angular_tails
    (d r : ℕ)
    (α : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→Fin (r+1)→ℝ)
    (hα : ∀ j,Continuous (fun θ=>α θ j))
    (hα0 : ∀ θ, α θ 0=0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let D : ℝ := d+1
    let lam := D/2
    let n := fun j:Fin (r+1)=>lam/(lam+2*(j.val:ℝ))
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0,by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    (∀ j k:Fin (r+1), k≤j → ∀ ω:S,
      (∫ θ:S,α θ j*(inner ℝ (θ:E) (ω:E))^(2*k.val) ∂σ)=0) →
    ∃ q : S→Fin (r+1)→ℝ, (∀ k,Continuous (fun θ=>q θ k)) ∧
      let P := fun (θ:S) (t:ℝ)=>Complex.ofReal b⁻¹*
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e:E))
      (∫ θ:S,κ*(∫ ξ:E,‖P θ ‖ξ‖‖^2 ∂μ) ∂σ)=
        D^2*(∑ j:Fin (r+1),(∫ θ:S,(α θ j)^2 ∂σ)/n j) ∧
      (∀ g:S→ℝ, Continuous g→
        manuscript_actual_mixed_moment_functional d r q g =
          D^2*(∑ j:Fin (r+1),(∫ θ:S,α θ j*g θ ∂σ)/n j)) := by
  intro E S μ B b σ D lam n e κ hOrth
  obtain ⟨C,hSum,hZero,hMom,hNorm,hPair⟩ := manuscript_actual_radial_jacobi_ball_family d r
  have hn (j:Fin (r+1)) : 0<n j := by dsimp only [n,lam,D]; positivity
  let a := fun (θ:S) (j:Fin (r+1))=> (-D/n j)*α θ j
  have ha (j:Fin (r+1)) : Continuous (fun θ=>a θ j) := continuous_const.mul (hα j)
  let q := fun (θ:S) (k:Fin (r+1))=>∑ j:Fin (r+1),a θ j*C j k
  obtain ⟨hq,hGram⟩ := manuscript_actual_centre_angular_mixture_norm d r C a ha hNorm hPair
  refine ⟨q,hq,?_,?_⟩
  · rw [hGram,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hEq : (∫ θ:S,(a θ j)^2 ∂σ)=(-D/n j)^2*(∫ θ:S,(α θ j)^2 ∂σ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun θ=>by dsimp only [a]; rw [mul_pow])
    change n j*(∫ θ:S,(a θ j)^2 ∂σ)=D^2*((∫ θ:S,(α θ j)^2 ∂σ)/n j)
    rw [hEq]
    field_simp [(hn j).ne']
  · intro g hg
    rw [manuscript_actual_mixed_moment_finite_mixture d r C a g ha hg,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj:j=0
    · subst j
      have ha0 (θ:S) : a θ 0=0 := by dsimp only [a]; rw [hα0 θ,mul_zero]
      have hq0 : (fun (θ:S) (k:Fin (r+1))=>a θ 0*C 0 k)=(fun _ _=>0) := by
        funext θ k
        rw [ha0 θ,zero_mul]
      rw [hq0]
      unfold manuscript_actual_mixed_moment_functional
      simp only [zero_div,zero_mul,Finset.sum_const_zero,integral_zero,hα0,zero_div]
      rw [integral_zero,zero_div,mul_zero]
    · have hjpos : 0<j.val := Fin.pos_iff_ne_zero.mpr hj
      have hRadialMean :
          (∑ k:Fin (r+1),C j k*(lam/(lam+(k.val:ℝ))))=0 := by
        have hh := hMom j 0 hjpos
        rw [manuscript_actual_radial_finite_coeff_moment d r 0 (C j)] at hh
        simpa only [Nat.add_zero] using hh
      have hAngular (k:Fin (r+1)) (hk:C j k≠0) (ω:S) :
          (∫ θ:S,a θ j*(inner ℝ (θ:E) (ω:E))^(2*k.val) ∂σ)=0 := by
        have hkj : k≤j := le_of_not_gt (fun h=>hk (hZero j k h))
        change (∫ θ:S,(-D/n j)*α θ j*(inner ℝ (θ:E) (ω:E))^(2*k.val) ∂σ)=0
        simp_rw [mul_assoc]
        rw [integral_const_mul,hOrth j k hkj ω,mul_zero]
      have hCross := manuscript_actual_single_centre_cross d r (C j) (fun θ=>a θ j) g
        (ha j) hg (hSum j) hRadialMean hAngular
      rw [hCross]
      change -D*(∫ θ:S,a θ j*g θ ∂σ)=D^2*((∫ θ:S,α θ j*g θ ∂σ)/n j)
      have he : (∫ θ:S,a θ j*g θ ∂σ)=(-D/n j)*(∫ θ:S,α θ j*g θ ∂σ) := by
        change (∫ θ:S,(-D/n j)*α θ j*g θ ∂σ)=_
        simp_rw [mul_assoc]
        exact integral_const_mul _ _
      rw [he]
      ring

end TuranConvex
