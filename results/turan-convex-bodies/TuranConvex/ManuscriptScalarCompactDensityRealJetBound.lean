module
public import TuranConvex.ManuscriptScalarComplexPowerSeriesRealLineJet
public import TuranConvex.ManuscriptCompactScalarDensityUnitMeasureRescaling
import TuranConvex.ManuscriptScalarFourierCompactDensitySeries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory FormalMultilinearSeries
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_scalar_compact_density_real_jet_bound
    (f : ℝ → ℂ) (q : ℝ) (hq : 0 < q) (hf : Integrable f)
    (hs : Function.support f ⊆ Set.Icc (-q) q) (n : ℕ) :
    ‖iteratedDeriv n (manuscript_scalar_negative_fourier f) 0‖ ≤
      q^n * (∫ x : ℝ, ‖f x‖) := by
  obtain ⟨μ,ρ,hρ,hUnit,hNorm,hFourier⟩ :=
    manuscript_compact_scalar_density_unit_measure_rescaling f q hq hf hs
  let G := fun z : ℂ => ∫ x, ρ x * Complex.exp (((-(x : ℂ)) * Complex.I) * z) ∂μ
  let C := manuscript_scalar_fourier_moment_coefficient μ ρ
  let L : ℝ →L[ℝ] ℂ := q • Complex.ofRealCLM
  have hL (t : ℝ) : L t = ((q*t : ℝ) : ℂ) := by
    change q • Complex.ofRealCLM t = _
    rw [Complex.ofRealCLM_apply,Complex.real_smul,Complex.ofReal_mul]
  have hLine : manuscript_scalar_negative_fourier f = G ∘ L := by
    funext t
    exact (hFourier t).trans (congrArg G (hL t).symm)
  have hSeries : HasFPowerSeriesOnBall G (ofScalars ℂ C) 0 ⊤ :=
    (manuscript_scalar_fourier_compact_density_series μ ρ hρ hUnit).2
  have hCoeff : ‖C n‖ ≤ (∫ x, ‖ρ x‖ ∂μ)/(n.factorial : ℝ) :=
    (manuscript_scalar_fourier_moment_radius_top μ ρ hρ hUnit).1 n
  have hLnorm : ‖L 1‖ = q := by
    rw [hL,mul_one,Complex.norm_real,Real.norm_of_nonneg hq.le]
  have hFact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [hLine,manuscript_scalar_complex_power_series_real_line_jet G C L ⊤ hSeries n,
    Complex.norm_mul,Complex.norm_natCast,Complex.norm_mul,Complex.norm_pow,hLnorm]
  calc
    (n.factorial : ℝ) * (q^n * ‖C n‖) ≤
        (n.factorial : ℝ) * (q^n * ((∫ x, ‖ρ x‖ ∂μ)/(n.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCoeff (pow_nonneg hq.le _))
        (Nat.cast_nonneg _)
    _ = q^n * ((∫ x, ‖ρ x‖ ∂μ)/(n.factorial : ℝ) * (n.factorial : ℝ)) := by ring
    _ = q^n * (∫ x : ℝ, ‖f x‖) := by rw [div_mul_cancel₀ _ hFact,hNorm]

end TuranConvex
