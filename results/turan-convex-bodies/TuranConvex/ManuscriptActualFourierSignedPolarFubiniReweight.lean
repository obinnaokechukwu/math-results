module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

open MeasureTheory
namespace TuranConvex

/-- The exact measured signed-polar reweighting in the original Fourier bulk
row. Its iterated equality is furnished by the actual signed-polar theorem,
and integrability by the actual continuous compact radial product. -/
public theorem manuscript_actual_fourier_signed_polar_fubini_reweight
    {S : Type*} [MeasurableSpace S] (ν : Measure S) (τ : Measure ℝ)
    [SFinite ν] [SFinite τ] (d : ℕ) (M : S → ℝ)
    (e : S × ℝ → ℂ) (bulk : ℂ) :
    let f := fun v : S × ℝ => Complex.ofReal (v.2^d)*e v
    Integrable (fun v : S × ℝ => M v.1 • f v) (ν.prod τ) →
    (bulk = ∫ w : S, ∫ r : ℝ, (r^d*M w) • e (w,r) ∂τ ∂ν) →
    bulk = ∫ v : S × ℝ, M v.1 • f v ∂ν.prod τ := by
  intro f hI hPolar
  rw [hPolar,integral_prod _ hI]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun w => ?_)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun r => ?_)
  change (r^d*M w) • e (w,r)=M w • (Complex.ofReal (r^d)*e (w,r))
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

end TuranConvex
