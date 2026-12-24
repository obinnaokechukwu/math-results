module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Turan.Standalone.PoissonLpPairing

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

@[expose] public noncomputable def manuscript_boaskac_line_measure : Measure ℝ :=
  volume.restrict (Icc (-1) 1)

public theorem manuscript_boaskac_literal_restricted_fourier_is_continuous_real_linear
    (t : ℝ) :
    ∃ L : Lp ℂ 2 manuscript_boaskac_line_measure →L[ℝ] ℂ,
      ∀ u, L u = ∫ s : ℝ, u s * Complex.exp ((-(s*t) : ℝ) * Complex.I)
        ∂manuscript_boaskac_line_measure := by
  let μ := manuscript_boaskac_line_measure
  let g (s : ℝ) : ℂ := Complex.exp ((-(s*t) : ℝ) * Complex.I)
  let J (u : Lp ℂ 2 μ) := ∫ s, u s * g s ∂μ
  let _ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc (-1) 1
  have hgC : Continuous g := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp ((continuous_id.mul continuous_const).neg)).mul continuous_const)
  have hg₂ : MemLp g 2 μ := by
    refine (memLp_const (1 : ℂ)).of_le hgC.aestronglyMeasurable ?_
    exact ae_of_all _ fun s =>
      (Complex.norm_exp_ofReal_mul_I (-(s*t))).le.trans_eq (norm_one : ‖(1:ℂ)‖ = 1).symm
  let _ : ENNReal.HolderTriple 2 2 1 := ENNReal.HolderConjugate.instTwoTwo
  have hInt (u : Lp ℂ 2 μ) : Integrable (fun s => u s * g s) μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp u).fun_mul hg₂)
  let f : Lp ℂ 2 μ →ₗ[ℝ] ℂ :=
    { toFun := J
      map_add' := by
        intro u v
        change (∫ s, (u+v) s * g s ∂μ) =
          (∫ s, u s * g s ∂μ) + (∫ s, v s * g s ∂μ)
        rw [← integral_add (hInt u) (hInt v)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with x hx
        change (u+v) x = u x + v x at hx
        rw [hx,add_mul]
      map_smul' := by
        intro a u
        change (∫ s, (a • u) s * g s ∂μ) = a • (∫ s, u s * g s ∂μ)
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a u] with x hx
        change (a • u) x = a • u x at hx
        rw [hx,smul_mul_assoc] }
  have hf : Continuous f :=
    TuranLiteralPoisson.lp_two_literal_product_integral_continuous g hg₂
  exact ⟨⟨f,hf⟩,fun _ => rfl⟩

end TuranConvex
