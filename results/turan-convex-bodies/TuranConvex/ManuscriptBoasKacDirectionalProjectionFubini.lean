module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Exponential

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_directional_phase_fubini
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1)))
    (B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))))
    (hB : MeasurePreserving B volume volume)
    (hB₀ : ∀ p : ℝ × (Fin d → ℝ), inner ℝ e (B p) = p.1)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hf : Integrable f)
    (q : ℝ) :
    (∫ x, f x * Complex.exp ((-(q * inner ℝ e x) : ℝ) * Complex.I)) =
      ∫ r : ℝ, (∫ y : Fin d → ℝ, f (B (r,y))) *
        Complex.exp ((-(q * r) : ℝ) * Complex.I) := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let A (x : E) : ℂ := Complex.exp ((-(q * inner ℝ e x) : ℝ) * Complex.I)
  let G (x : E) : ℂ := f x * A x
  have hR : Continuous (fun x : E => -(q * inner ℝ e x)) :=
    (continuous_const.mul (continuous_const.inner continuous_id)).neg
  have hA : Continuous A :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hR).mul continuous_const)
  have hG : Integrable G := by
    refine hf.norm.mono' (hf.aestronglyMeasurable.mul hA.aestronglyMeasurable) ?_
    exact ae_of_all _ (fun x => by
      change ‖f x * Complex.exp ((-(q * inner ℝ e x) : ℝ) * Complex.I)‖ ≤ ‖f x‖
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl])
  have hGB : Integrable (G ∘ B) :=
    (hB.integrable_comp_emb B.measurableEmbedding).2 hG
  have H (r : ℝ) :
      (∫ y : Fin d → ℝ, (G ∘ B) (r,y)) =
        (∫ y : Fin d → ℝ, f (B (r,y))) * Complex.exp ((-(q * r) : ℝ) * Complex.I) := by
    calc
      _ = ∫ y : Fin d → ℝ, f (B (r,y)) * Complex.exp ((-(q * r) : ℝ) * Complex.I) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun y => by
          change f (B (r,y)) * Complex.exp ((-(q * inner ℝ e (B (r,y))) : ℝ) * Complex.I) = _
          rw [hB₀ (r,y)])
      _ = _ := integral_mul_const _ _
  calc
    _ = ∫ p : ℝ × (Fin d → ℝ), (G ∘ B) p := (hB.integral_comp' G).symm
    _ = ∫ r : ℝ, ∫ y : Fin d → ℝ, (G ∘ B) (r,y) := integral_prod _ hGB
    _ = _ := integral_congr_ae (ae_of_all _ H)

end TuranConvex
