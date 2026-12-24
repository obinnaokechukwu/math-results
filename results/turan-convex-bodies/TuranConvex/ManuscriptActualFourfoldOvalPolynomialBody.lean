module

public import TuranConvex.ManuscriptActualFourfoldOvalSupportArea
public import TuranConvex.ManuscriptActualPlanarEuclideanCoordinates
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Set Metric MeasureTheory
open scoped BigOperators

namespace TuranConvex

/-- Literal even polynomial inducing the fourfold angular deformation
on the Euclidean unit sphere. -/
@[expose] public noncomputable def manuscriptFourfoldOvalPolynomial :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C 8 * MvPolynomial.X 0 ^ 4 -
    MvPolynomial.C 8 * MvPolynomial.X 0 ^ 2 + 1

/-- Exact Euclidean normalization and even-polynomial family binding
for the actual support-function oval. The coordinate product measure
and Euclidean Haar volume agree by the existing genuine coordinate
isometry, and every unit direction is represented by an angle. -/
public theorem manuscript_actual_fourfold_oval_polynomial_body
    (s : ℝ) (hs : |s|<1/15) :
    let E := EuclideanSpace ℝ (Fin 2)
    let S := sphere (0:E) 1
    let P : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ => manuscriptFourfoldOvalPolynomial
    let K := {x : E | ∀ θ : S, inner ℝ x θ.val≤
      1+∑ j : Fin 1, s^(j.val+1)*MvPolynomial.eval θ.val.ofLp (P j)}
    let K₀ := {z : ℝ×ℝ | ∀ t : ℝ, z.1*Real.cos t+z.2*Real.sin t≤1+s*Real.cos (4*t)}
    (∀ j (z : Fin 2 → ℝ), MvPolynomial.eval (fun i => -z i) (P j)=MvPolynomial.eval z (P j)) ∧
    K=manuscriptPlanarEuclideanCoords ⁻¹' K₀ ∧
    (volume : Measure E).real K=Real.pi*(1-15*s^2/2) := by
  classical
  intro E S P K K₀
  obtain ⟨hMP,hSurj,hInner,_⟩ := manuscript_actual_planar_euclidean_coordinates
  have hEval (z : Fin 2 → ℝ) :
      MvPolynomial.eval z manuscriptFourfoldOvalPolynomial=8*z 0^4-8*z 0^2+1 := by
    simp [manuscriptFourfoldOvalPolynomial]
  have hEven (j : Fin 1) (z : Fin 2 → ℝ) :
      MvPolynomial.eval (fun i => -z i) (P j)=MvPolynomial.eval z (P j) := by
    dsimp only [P]
    rw [hEval,hEval]
    ring
  have hCoordSq (x : E) : ‖x‖^2 =
      (manuscriptPlanarEuclideanCoords x).1^2+(manuscriptPlanarEuclideanCoords x).2^2 := by
    rw [←real_inner_self_eq_norm_sq,hInner]
    ring
  have hAngle (θ : S) : ∃ t : ℝ,
      manuscriptPlanarEuclideanCoords θ.val=(Real.cos t,Real.sin t) := by
    let z : ℂ := ⟨(manuscriptPlanarEuclideanCoords θ.val).1,
      (manuscriptPlanarEuclideanCoords θ.val).2⟩
    have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    have hSq : ‖z‖^2=1^2 := by
      change ‖(⟨(manuscriptPlanarEuclideanCoords θ.val).1,
        (manuscriptPlanarEuclideanCoords θ.val).2⟩ : ℂ)‖^2=1^2
      rw [Complex.sq_norm,Complex.normSq_mk]
      have H := hCoordSq θ.val
      rw [hθ] at H
      nlinarith only [H]
    have hn : ‖z‖=1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hSq
    have hNz : z≠0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    refine ⟨Complex.arg z,Prod.ext ?_ ?_⟩
    · have H := Complex.cos_arg hNz
      rw [hn,div_one] at H
      exact H.symm
    · have H := Complex.sin_arg z
      rw [hn,div_one] at H
      exact H.symm
  have hSphere (t : ℝ) : ∃ θ : S,
      manuscriptPlanarEuclideanCoords θ.val=(Real.cos t,Real.sin t) := by
    obtain ⟨w,hw⟩ := hSurj (Real.cos t,Real.sin t)
    have hSq : ‖w‖^2=1^2 := by
      rw [hCoordSq,hw]
      change Real.cos t^2+Real.sin t^2=1^2
      rw [Real.cos_sq_add_sin_sq,one_pow]
    have hn := (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp hSq
    exact ⟨⟨w,mem_sphere_zero_iff_norm.mpr hn⟩,hw⟩
  have hTrig (t : ℝ) : Real.cos (4*t)=8*Real.cos t^4-8*Real.cos t^2+1 := by
    rw [show 4*t=2*(2*t) by ring,Real.cos_two_mul,Real.cos_two_mul]
    ring
  have hHeight (θ : S) (t : ℝ)
      (ht : manuscriptPlanarEuclideanCoords θ.val=(Real.cos t,Real.sin t)) :
      1+∑ j : Fin 1,s^(j.val+1)*MvPolynomial.eval θ.val.ofLp (P j)=1+s*Real.cos (4*t) := by
    simp only [Fin.sum_univ_one,Fin.val_zero,zero_add,pow_one,P,hEval]
    change 1+s*(8*(manuscriptPlanarEuclideanCoords θ.val).1^4-
      8*(manuscriptPlanarEuclideanCoords θ.val).1^2+1)=1+s*Real.cos (4*t)
    rw [ht,hTrig]
  have hEq : K=manuscriptPlanarEuclideanCoords ⁻¹' K₀ := by
    ext x
    constructor
    · intro hx
      change ∀ t : ℝ, (manuscriptPlanarEuclideanCoords x).1*Real.cos t+
        (manuscriptPlanarEuclideanCoords x).2*Real.sin t≤1+s*Real.cos (4*t)
      intro t
      obtain ⟨θ,ht⟩ := hSphere t
      have H := hx θ
      rw [hInner x θ.val,ht,hHeight θ t ht] at H
      exact H
    · intro hx
      change ∀ t : ℝ, (manuscriptPlanarEuclideanCoords x).1*Real.cos t+
        (manuscriptPlanarEuclideanCoords x).2*Real.sin t≤1+s*Real.cos (4*t) at hx
      intro θ
      obtain ⟨t,ht⟩ := hAngle θ
      have H := hx t
      rw [hInner x θ.val,ht,hHeight θ t ht]
      exact H
  obtain ⟨_,_,_,hCompact,_,_,_,_,hArea⟩ := manuscript_actual_fourfold_oval_support_area s hs
  refine ⟨hEven,hEq,?_⟩
  have hMass := Measure.map_apply (μ := (volume : Measure E)) hMP.measurable hCompact.measurableSet
  rw [hMP.map_eq] at hMass
  rw [hEq,measureReal_def,← hArea,measureReal_def]
  exact congrArg ENNReal.toReal hMass.symm

end TuranConvex
