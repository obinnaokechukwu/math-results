module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TuranConvex.ManuscriptBoasKacRestrictedFourierCoordinate
import TuranConvex.ManuscriptLpTwoNormSquare

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_boaskac_supported_Lp2_restrict_norm_and_transform
    (f : ℝ → ℂ) (hSupp : Function.support f ⊆ Icc (-1) 1) (hf : MemLp f 2 volume) :
    ∃ u : Lp ℂ 2 manuscript_boaskac_line_measure,
      ‖u‖^2 ≤ ∫ s : ℝ, ‖f s‖^2 ∧
      ∀ t : ℝ, (∫ s : ℝ, u s * Complex.exp ((-(s*t) : ℝ)*Complex.I)
          ∂manuscript_boaskac_line_measure) =
        ∫ s : ℝ, f s * Complex.exp ((-(s*t) : ℝ)*Complex.I) := by
  let A : Set ℝ := Icc (-1) 1
  let μ : Measure ℝ := manuscript_boaskac_line_measure
  have hm : μ ≤ (volume : Measure ℝ) := Measure.restrict_le_self
  have hfR : MemLp f 2 μ := hf.mono_measure hm
  let u : Lp ℂ 2 μ := hfR.toLp f
  have hu : (fun s : ℝ => u s) =ᵐ[μ] f := hfR.coeFn_toLp
  have hNorm : (fun s : ℝ => ‖u s‖^2) =ᵐ[μ] (fun s => ‖f s‖^2) := by
    filter_upwards [hu] with s hs
    rw [hs]
  refine ⟨u,?_,?_⟩
  · rw [manuscript_Lp2_norm_sq_eq_integral,integral_congr_ae hNorm]
    exact integral_mono_measure hm (ae_of_all _ (fun s => sq_nonneg ‖f s‖))
      (hf.integrable_norm_pow (p := (2 : ℕ)) (by decide))
  · intro t
    let K (s : ℝ) : ℂ := Complex.exp ((-(s*t) : ℝ)*Complex.I)
    calc
      _ = ∫ s : ℝ, f s * K s ∂μ := by
        apply integral_congr_ae
        filter_upwards [hu] with s hs
        rw [hs]
      _ = ∫ s : ℝ, f s * K s := by
        change (∫ s : ℝ, f s * K s ∂volume.restrict A) = _
        rw [← integral_indicator (s := A) measurableSet_Icc]
        apply integral_congr_ae
        exact ae_of_all _ fun s => by
          by_cases hs : s ∈ A
          · rw [indicator_of_mem hs]
          · have h0 : f s = 0 := by
              by_contra hn
              exact hs (hSupp hn)
            rw [indicator_of_notMem hs]
            change (0 : ℂ) = f s * K s
            rw [h0, zero_mul]

end TuranConvex
