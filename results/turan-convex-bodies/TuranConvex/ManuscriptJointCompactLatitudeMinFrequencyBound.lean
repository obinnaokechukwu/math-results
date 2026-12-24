module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

public import TuranConvex.ManuscriptRealParamPartial
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TuranConvex.ManuscriptJointCompactLatitudeNonstationaryBound

open Set MeasureTheory
namespace TuranConvex

/-- The same compact annular integral has its two simultaneous bounds
from the actual scalar IBP recursion at orders zero and N. This gives
the precise small/large-frequency min used before any dyadic summation. -/
public theorem manuscript_joint_compact_latitude_min_frequency_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K V : Set E) (hK : IsCompact K) (hVK : V⊆K) (l u : ℝ)
    (φ : ℝ × E → ℝ) (a : ℝ × E → ℂ) (hφ : ∀ n : ℕ, ContDiff ℝ n φ)
    (ha : ∀ n : ℕ, ContDiff ℝ n a) (δ : ℝ) (hδ : 0<δ)
    (hSupp : ∀ p ∈ V, tsupport (fun x : ℝ => a (x,p))⊆Icc l u)
    (hLower : ∀ p ∈ V, ∀ x ∈ tsupport (fun x : ℝ => a (x,p)),
      2*δ≤(manuscriptRealParamPartial φ (x,p))^2) (N : ℕ) :
    ∃ C≥0, ∀ p∈V, ∀ ν : ℝ, ν≠0 →
      ‖∫ x : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*Complex.ofReal (φ (x,p))) *
        a (x,p)‖ ≤ C*min 1 ((|ν|⁻¹)^N) := by
  have h := manuscript_joint_compact_latitude_nonstationary_bound K V hK hVK l u φ a
    hφ ha δ hδ hSupp hLower
  obtain ⟨C₀,hC₀,h₀⟩ := h 0
  obtain ⟨CN,_,hN⟩ := h N
  let C := max C₀ CN
  refine ⟨C,hC₀.trans (le_max_left _ _),?_⟩
  intro p hp ν hν
  let I := ∫ x : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*Complex.ofReal (φ (x,p))) * a (x,p)
  have hνP : 0 < |ν| ^ N := pow_pos (abs_pos.mpr hν) _
  have hB : |ν|^N*‖I‖≤C := (hN p hp ν).trans (le_max_right _ _)
  rw [mul_min_of_nonneg _ _ (hC₀.trans (le_max_left _ _)),mul_one]
  refine le_min ?_ ?_
  · have hh := h₀ p hp ν
    rw [pow_zero,one_mul] at hh
    exact hh.trans (le_max_left _ _)
  · rw [inv_pow,← div_eq_mul_inv]
    apply (le_div_iff₀ hνP).mpr
    rwa [mul_comm]

end TuranConvex
