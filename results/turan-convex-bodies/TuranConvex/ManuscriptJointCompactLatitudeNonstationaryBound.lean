module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

public import TuranConvex.ManuscriptRealParamPartial
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TuranConvex.ManuscriptJointLatitudeAdjointRows
import TuranConvex.ManuscriptCompactLatitudeAdjointUniformMeasuredBound

open Metric Set MeasureTheory
open scoped ContDiff
namespace TuranConvex

/-- Uniform scalar nonstationary estimate for the measured compact
latitude fibers. All constants are obtained from jointly smooth
functions on the actual compact parameter/support range. The only
phase hypothesis is its true first derivative lower bound on the
literal cutoff support; no iterated-amplitude bound is assumed. -/
public theorem manuscript_joint_compact_latitude_nonstationary_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K V : Set E) (hK : IsCompact K) (hVK : V⊆K) (l u : ℝ)
    (φ : ℝ × E → ℝ) (a : ℝ × E → ℂ) (hφ : ∀ n : ℕ, ContDiff ℝ n φ)
    (ha : ∀ n : ℕ, ContDiff ℝ n a) (δ : ℝ) (hδ : 0<δ)
    (hSupp : ∀ p ∈ V, tsupport (fun x : ℝ => a (x,p)) ⊆ Icc l u)
    (hLower : ∀ p ∈ V, ∀ x ∈ tsupport (fun x : ℝ => a (x,p)),
      2*δ ≤ (manuscriptRealParamPartial φ (x,p))^2) :
    ∀ j : ℕ, ∃ C ≥ 0, ∀ p ∈ V, ∀ ν : ℝ,
      |ν|^j * ‖∫ x : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*Complex.ofReal (φ (x,p))) *
        a (x,p)‖ ≤ C := by
  obtain ⟨γ,F,hF,hSmooth,hInv,hRows⟩ :=
    manuscript_joint_latitude_adjoint_rows V φ a hφ ha δ hδ hLower
  exact manuscript_compact_latitude_adjoint_uniform_measured_bound
    K V hK hVK l u φ a γ F hF hSmooth hInv hRows hSupp

end TuranConvex
