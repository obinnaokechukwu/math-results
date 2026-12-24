module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptActualIntegrableCompactFourierDirectionalJetMoment
import TuranConvex.ManuscriptRealLineEvenJetAndFourierPhase
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open MeasureTheory Metric Set

namespace TuranConvex

/-- The actual normalized indicator's even ray jet is its literal normalized
physical moment, with the exact Fourier sign and support power in §6. -/
public theorem manuscript_actual_indicator_projected_even_jet_is_moment
    {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hTop : X ⊆ closedBall 0 2)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) (j : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let h := sSup ((fun y => inner ℝ (v : E) y) '' X)
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let ψ := fun t : ℝ => Θ ((t/h) • (v : E))
    let n := 2*j
    (iteratedDeriv n ψ 0).re =
      (-1 : ℝ)^j * ((∫ x in X, (inner ℝ (v : E) x)^n ∂μ) / (μ.real X*h^n)) := by
  intro E μ h Θ ψ n
  let U := X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ))
  let vₕ : E := h⁻¹ • (v : E)
  let w := fun x : E => (inner ℝ (v : E) x)^n
  let C : ℝ := (-1 : ℝ)^j * (h^n)⁻¹ * (μ.real X)⁻¹
  have hXm := hX.isClosed.measurableSet
  have hU : Integrable U :=
    memLp_one_iff_integrable.1 (memLp_indicator_const 1 hXm.nullMeasurableSet _
      (.inr hX.measure_lt_top.ne))
  have hS (x : E) (hx : U x ≠ 0) : ‖x‖ ≤ 2 := by
    have hxX : x ∈ X := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    exact mem_closedBall_zero_iff.mp (hTop hxX)
  have hTrace : ψ = fun t : ℝ =>
      compareShapeVariation_manuscriptLiteralFourier U (t • vₕ) := by
    funext t
    change compareShapeVariation_manuscriptLiteralFourier U ((t/h) • (v : E)) =
      compareShapeVariation_manuscriptLiteralFourier U (t • (h⁻¹ • (v : E)))
    rw [smul_smul,div_eq_mul_inv]
  have hJ : iteratedDeriv n ψ 0 =
      ∫ x : E, U x * ((↑(-inner ℝ x vₕ) : ℂ) * Complex.I)^n ∂μ := by
    rw [hTrace]
    exact manuscript_actual_integrable_compact_Fourier_directional_jet_moment U hU 2 hS vₕ n
  have hPhase₁ (a : ℝ) : ((↑(-a) : ℂ) * Complex.I)^n =
      Complex.ofReal (a^n * (-1 : ℝ)^j) := by
    change ((↑(-a) : ℂ) * Complex.I)^(2*j) = Complex.ofReal (a^(2*j) * (-1 : ℝ)^j)
    rw [Complex.ofReal_neg,neg_mul,← mul_neg,mul_pow,
      manuscript_negative_Fourier_phase_even_power,← Complex.ofReal_pow,← Complex.ofReal_mul]
  have hPhase (x : E) : ((↑(-inner ℝ x vₕ) : ℂ) * Complex.I)^n =
      Complex.ofReal ((-1 : ℝ)^j * (h^n)⁻¹ * w x) := by
    rw [hPhase₁]
    apply congrArg Complex.ofReal
    change (inner ℝ x (h⁻¹ • (v : E)))^n * (-1 : ℝ)^j =
      (-1 : ℝ)^j * (h^n)⁻¹ * (inner ℝ (v : E) x)^n
    rw [real_inner_smul_right,real_inner_comm (v : E) x,mul_pow,inv_pow]
    ac_rfl
  have hJval : iteratedDeriv n ψ 0 = ((C * (∫ x in X, w x ∂μ) : ℝ) : ℂ) := by
    calc
      _ = ∫ x : E, U x * ((↑(-inner ℝ x vₕ) : ℂ) * Complex.I)^n ∂μ := hJ
      _ = ∫ x : E, X.indicator (fun y => Complex.ofReal (C*w y)) x ∂μ := by
        apply integral_congr_ae
        refine ae_of_all μ fun x => ?_
        change U x * ((↑(-inner ℝ x vₕ) : ℂ) * Complex.I)^n =
          X.indicator (fun y => Complex.ofReal (C*w y)) x
        by_cases hx : x ∈ X
        · rw [show U x = (((μ.real X)⁻¹ : ℝ) : ℂ) from indicator_of_mem hx _,
              hPhase,indicator_of_mem hx,← Complex.ofReal_mul]
          apply congrArg Complex.ofReal
          dsimp only [C]
          ac_rfl
        · rw [show U x = 0 from indicator_of_notMem hx _,indicator_of_notMem hx,zero_mul]
      _ = _ := by rw [integral_indicator hXm,integral_complex_ofReal,integral_const_mul]
  have hReal := congrArg Complex.re hJval
  rw [Complex.ofReal_re] at hReal
  calc
    _ = C * (∫ x in X, w x ∂μ) := hReal
    _ = _ := by
      dsimp only [C,w]
      rw [div_eq_mul_inv,mul_inv_rev]
      ac_rfl

end TuranConvex
