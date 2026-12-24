module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Algebra.MvPolynomial.Basic
import TuranConvex.ManuscriptPhysicalFourierOrthogonalCovariance
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped BigOperators

namespace TuranConvex

/-- At the actual polynomial path's origin, the support is exactly one,
the half-space body is the unit closed ball, and its normalized physical
Fourier slice is the same on every unit direction, for signed frequency. -/
public theorem manuscript_actual_polynomial_fourier_zero_profile
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ : E => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    (∀ x : E, h 0 x = 1) ∧ K 0 = B ∧
      ∀ (e θ : S) (t : ℝ), ψ 0 t θ =
        Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier
          (B.indicator (fun _ : E => (1 : ℂ))) (t • e.val) := by
  classical
  intro E S μ B b h K ψ
  have h0 (x : E) : h 0 x = 1 := by
    change 1+∑ j : Fin m, (0:ℝ)^(j.val+1)*MvPolynomial.eval x.ofLp (P j) = 1
    simp
  have hK : K 0 = B := by
    ext x
    constructor
    · intro hx
      change ∀ θ : S, inner ℝ x θ.val≤h 0 θ.val at hx
      by_cases hz : x=0
      · rw [hz]
        exact mem_closedBall_self zero_le_one
      have hnz : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let v : E := ‖x‖⁻¹ • x
      have hv : ‖v‖ = 1 := by
        change ‖‖x‖⁻¹ • x‖ = 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ hnz]
      let θ : S := ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩
      have hc := hx θ
      have hId : inner ℝ x θ.val = ‖x‖ := by
        change inner ℝ x (‖x‖⁻¹ • x) = ‖x‖
        rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,←mul_assoc,
          inv_mul_cancel₀ hnz,one_mul]
      rw [hId,h0] at hc
      simpa only [B,mem_closedBall,dist_zero_right] using hc
    · intro hx
      have hx' : ‖x‖ ≤ 1 := by
        simpa only [B,mem_closedBall,dist_zero_right] using hx
      change ∀ θ : S, inner ℝ x θ.val≤h 0 θ.val
      intro θ
      have hn : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
      have hc := real_inner_le_norm x θ.val
      rw [hn,mul_one] at hc
      rw [h0]
      exact hc.trans hx'
  refine ⟨h0,hK,?_⟩
  intro e θ t
  let Q₀ := B.indicator (fun _ : E => (1 : ℂ))
  let f := B.indicator (fun _ : E => Complex.ofReal b⁻¹)
  have hN : ‖t • e.val‖ = ‖t • θ.val‖ := by
    rw [norm_smul,norm_smul,mem_sphere_zero_iff_norm.mp e.property,
      mem_sphere_zero_iff_norm.mp θ.property]
  obtain ⟨L,hL⟩ : ∃ L : E ≃ₗᵢ[ℝ] E, L (t • e.val) = t • θ.val :=
    ⟨_,Submodule.reflection_sub hN⟩
  have hF (x : E) : f (L x) = f x := by
    have hB : L x ∈ B ↔ x ∈ B := by
      simp only [B,mem_closedBall,dist_zero_right,L.norm_map]
    by_cases hx : x∈B
    · simp only [f,indicator_of_mem hx,indicator_of_mem (hB.mpr hx)]
    · simp only [f,indicator_of_notMem hx,indicator_of_notMem (mt hB.mp hx)]
  have hCov := manuscript_physical_fourier_integral_orthogonal_covariance L f (t • e.val) (-1)
  rw [hL] at hCov
  simp only [neg_one_mul] at hCov
  have hDir : compareShapeVariation_manuscriptLiteralFourier f (t • θ.val) =
      compareShapeVariation_manuscriptLiteralFourier f (t • e.val) := by
    simp only [compareShapeVariation_manuscriptLiteralFourier]
    refine hCov.symm.trans ?_
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change Complex.exp ((↑(-inner ℝ x (t • e.val)) : ℂ)*Complex.I)*f (L x) =
        Complex.exp ((↑(-inner ℝ x (t • e.val)) : ℂ)*Complex.I)*f x
      rw [hF x]
  have hInd (x : E) : f x = Complex.ofReal b⁻¹ * Q₀ x := by
    by_cases hx : x∈B
    · simp only [f,Q₀,indicator_of_mem hx,mul_one]
    · simp only [f,Q₀,indicator_of_notMem hx,mul_zero]
  calc
    ψ 0 t θ = compareShapeVariation_manuscriptLiteralFourier f (t • θ.val) := by
      dsimp only [ψ]
      rw [hK,h0,div_one]
    _ = compareShapeVariation_manuscriptLiteralFourier f (t • e.val) := hDir
    _ = Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier Q₀ (t • e.val) := by
      simp only [compareShapeVariation_manuscriptLiteralFourier]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change Complex.exp ((↑(-inner ℝ x (t • e.val)) : ℂ)*Complex.I)*f x =
          Complex.ofReal b⁻¹ * (Complex.exp ((↑(-inner ℝ x (t • e.val)) : ℂ)*Complex.I)*Q₀ x)
        rw [hInd x]
        ring

end TuranConvex
