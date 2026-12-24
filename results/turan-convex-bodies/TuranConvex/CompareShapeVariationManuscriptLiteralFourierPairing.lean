module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open MeasureTheory

namespace TuranConvex

/-- The physical Fourier phase, with the manuscript's unscaled frequency.
The sign and frequency convention are explicit; no stock Fourier wrapper. -/
noncomputable def compareShapeVariation_manuscriptLiteralFourier
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x, Complex.exp ((↑(-inner ℝ x ξ) : ℂ) * Complex.I) * f x

theorem compareShapeVariation_manuscriptLiteralFourier_l1_pairing
    {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x * compareShapeVariation_manuscriptLiteralFourier f x) =
      ∫ x, compareShapeVariation_manuscriptLiteralFourier g x * f x := by
  let E := EuclideanSpace ℝ (Fin d)
  let K (y x : E) := Complex.exp ((↑(-inner ℝ y x) : ℂ) * Complex.I)
  have hK : Continuous (fun p : E × E => K p.2 p.1) := by
    dsimp only [K]
    fun_prop
  have hKn (y x : E) : ‖K y x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hSym (y x : E) : K y x = K x y := by
    dsimp only [K]
    rw [real_inner_comm]
  have hInt : Integrable (fun p : E × E => g p.1 * (K p.2 p.1 * f p.2))
      ((volume : Measure E).prod volume) := by
    refine (hg.norm.mul_prod hf.norm).mono ?_ ?_
    · exact hg.aestronglyMeasurable.comp_fst.mul
        (hK.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with p
      simp only [norm_mul, hKn, one_mul, Real.norm_of_nonneg (norm_nonneg (g p.1)),
        Real.norm_of_nonneg (norm_nonneg (f p.2)), le_refl]
  change (∫ x : E, g x * ∫ y : E, K y x * f y) =
    ∫ y : E, (∫ x : E, K x y * g x) * f y
  calc
    (∫ x : E, g x * ∫ y : E, K y x * f y) =
        ∫ x : E, ∫ y : E, g x * (K y x * f y) := by
      simp only [integral_const_mul]
    _ = ∫ y : E, ∫ x : E, g x * (K y x * f y) :=
      integral_integral_swap hInt
    _ = ∫ y : E, ∫ x : E, (K x y * g x) * f y := by
      congr with y
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hSym y x, mul_comm (g x) (K x y * f y), mul_right_comm (K x y) (f y) (g x)]
    _ = ∫ y : E, (∫ x : E, K x y * g x) * f y := by
      simp only [integral_mul_const]

end TuranConvex
