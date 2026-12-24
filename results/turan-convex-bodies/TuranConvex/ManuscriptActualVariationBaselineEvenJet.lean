module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TuranConvex.LiteralFourierManuscriptBallPolynomial
import TuranConvex.ManuscriptBallPolynomialLiteralFourierRadial
import TuranConvex.ManuscriptActualIndicatorProjectedEvenJetMoment
import TuranConvex.ManuscriptBodyDirectionalMomentRadialPolar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Metric Set
open scoped ENNReal

namespace TuranConvex

/-- The distinguished unit-ball Fourier line has the actual zero-deformation
even moment in every unit direction. This supplies the baseline subtracted
in the original §6 mixed directional cross. -/
public theorem manuscript_actual_variation_baseline_even_jet
    (d : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) (j : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ => (1 : ℂ))) (t • (e : E))
    let n := 2*j
    (iteratedDeriv n Φ 0).re = (-1 : ℝ)^j *
      (((d+1 : ℝ)/(d+1+n : ℝ)) * ∫ θ : S, (inner ℝ (v : E) (θ : E))^n ∂σ) := by
  intro E μ ν σ S B b e Φ n
  have hB : IsCompact B := isCompact_closedBall _ _
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne' hB.measure_lt_top.ne
  have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have he : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  have hvB : (v : E) ∈ B := mem_closedBall_zero_iff.mpr hv.le
  have hS : sSup ((fun y : E => inner ℝ (v : E) y) '' B) = 1 := by
    have hTop (x : E) (hx : x ∈ B) : inner ℝ (v : E) x ≤ 1 := by
      have h0 := abs_real_inner_le_norm (v : E) x
      rw [hv,one_mul] at h0
      exact (le_abs_self _).trans (h0.trans (mem_closedBall_zero_iff.mp hx))
    have hbd : BddAbove ((fun y : E => inner ℝ (v : E) y) '' B) :=
      ⟨1,by
        rintro _ ⟨x,hx,rfl⟩
        exact hTop x hx⟩
    have hMem : inner ℝ (v : E) (v : E) ∈ ((fun y : E => inner ℝ (v : E) y) '' B) :=
      ⟨(v : E),hvB,rfl⟩
    have hNon : (((fun y : E => inner ℝ (v : E) y) '' B)).Nonempty :=
      ⟨inner ℝ (v : E) (v : E),hMem⟩
    apply le_antisymm
    · apply csSup_le hNon
      rintro _ ⟨x,hx,rfl⟩
      exact hTop x hx
    · have h0 := le_csSup hbd hMem
      rw [real_inner_self_eq_norm_sq,hv,one_pow] at h0
      exact h0
  let Q := B.indicator (fun _ : E => (1 : ℂ))
  let Qn := B.indicator (fun _ : E => (↑(b⁻¹) : ℂ))
  have hQ : Q = manuscriptBallPolynomialDensity (d+1) 0 (fun _ => 1) := by
    funext x
    change B.indicator (fun _ : E => (1 : ℂ)) x =
       B.indicator (fun y => Complex.ofReal (manuscriptBallPolynomial (fun _ : Fin 1 => 1) y)) x
    apply congrArg (fun f : E → ℂ => B.indicator f x)
    funext y
    simp [manuscriptBallPolynomial]
  have hScale (ξ : E) : compareShapeVariation_manuscriptLiteralFourier Qn ξ =
      Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier Q ξ := by
    change (∫ x : E, Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I) * Qn x ∂μ) =
      Complex.ofReal b⁻¹ * (∫ x : E, Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)*Q x ∂μ)
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all μ fun x => ?_
    by_cases hx : x ∈ B
    · simp only [Qn,Q,indicator_of_mem hx,mul_one]
      ac_rfl
    · simp only [Qn,Q,indicator_of_notMem hx,mul_zero]
  have hRad (t : ℝ) : compareShapeVariation_manuscriptLiteralFourier Q (t • (v : E)) =
      compareShapeVariation_manuscriptLiteralFourier Q (t • (e : E)) := by
    rw [hQ]
    have H (ξ : E) := manuscript_ball_polynomial_literal_Fourier_radial (d+1) 0
      (fun _ => 1) (e : E) he ξ
    have hNorm : ‖t • (v : E)‖ = ‖t • (e : E)‖ := by rw [norm_smul,norm_smul,hv,he]
    have h₁ := H (t • (v : E))
    rw [hNorm] at h₁
    exact h₁.trans (H (t • (e : E))).symm
  have hLine : (fun t : ℝ =>
      compareShapeVariation_manuscriptLiteralFourier Qn ((t /
        sSup ((fun y : E => inner ℝ (v : E) y) '' B)) • (v : E))) = Φ := by
    funext t
    change compareShapeVariation_manuscriptLiteralFourier Qn ((t /
        sSup ((fun y : E => inner ℝ (v : E) y) '' B)) • (v : E)) =
      Complex.ofReal b⁻¹ * compareShapeVariation_manuscriptLiteralFourier Q (t • (e : E))
    rw [hS,div_one,hScale,hRad]
  have hBig : B ⊆ closedBall (0 : E) 2 := closedBall_subset_closedBall (by norm_num)
  have hJet := manuscript_actual_indicator_projected_even_jet_is_moment B hB hBig v j
  change (iteratedDeriv n (fun t : ℝ =>
      compareShapeVariation_manuscriptLiteralFourier Qn ((t /
        sSup ((fun y : E => inner ℝ (v : E) y) '' B)) • (v : E))) 0).re =
      (-1 : ℝ)^j * ((∫ x in B, (inner ℝ (v : E) x)^n ∂μ) /
         (b * (sSup ((fun y : E => inner ℝ (v : E) y) '' B))^n)) at hJet
  rw [hLine,hS,one_pow,mul_one] at hJet
  have h0 : (0 : E) ∈ B := mem_closedBall_self zero_le_one
  have hRay (θ : S) (t : ℝ) (ht : 0 < t) : t • (θ : E) ∈ B ↔ t ≤ 1 := by
    have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    rw [show t • (θ : E) ∈ B ↔ ‖t • (θ : E)‖ ≤ 1 from mem_closedBall_zero_iff,
      norm_smul,hθ,mul_one,Real.norm_eq_abs,abs_of_pos ht]
  have hM := manuscript_body_directional_moment_radial_polar B hB h0 (fun _ => (1 : ℝ))
    continuous_const (fun _ => zero_lt_one) hRay (v : E) n
  let J := ∫ θ : S, (inner ℝ (v : E) (θ : E))^n ∂σ
  have hMv : (∫ x in B, (inner ℝ (v : E) x)^n ∂μ) =
      ((d+1 : ℝ)*b/(d+1+n : ℝ))*J := by
    simpa only [J,one_pow,one_mul] using hM
  have hMnorm : (∫ x in B, (inner ℝ (v : E) x)^n ∂μ) / b =
      ((d+1 : ℝ)/(d+1+n : ℝ))*J := by
    calc
      _ = (b*(((d+1 : ℝ)/(d+1+n : ℝ))*J))/b := by rw [hMv]; ring
      _ = _ := mul_div_cancel_left₀ _ hb.ne'
  rw [hMnorm] at hJet
  exact hJet

end TuranConvex
