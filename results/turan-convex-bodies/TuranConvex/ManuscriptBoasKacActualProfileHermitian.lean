module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_real_spectrum_literal_inverse_hermitian
    (φ : ℝ → ℂ) (W : ℝ → ℝ) (c : ℝ)
    (hInv : ∀ s : ℝ, φ s = (c : ℂ) *
      ∫ t : ℝ, Complex.exp ((t*s : ℝ) * Complex.I) * (W t : ℂ)) :
    ∀ s : ℝ, φ (-s) = conj (φ s) := by
  intro s
  rw [hInv (-s), hInv s, map_mul, Complex.conj_ofReal, ← integral_conj]
  apply congrArg (fun z : ℂ => (c:ℂ)*z)
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    change Complex.exp ((t * (-s) : ℝ) * Complex.I) * (W t : ℂ) =
      conj (Complex.exp ((t*s : ℝ) * Complex.I) * (W t : ℂ))
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have h : ((t * (-s) : ℝ) : ℂ) * Complex.I =
        ((t*s : ℝ) : ℂ) * (-Complex.I) := by
      push_cast
      ring
    rw [h])

public theorem manuscript_original_compact_line_mesh_sample_window
    (φ : ℝ → ℂ) (hφ : ∀ s : ℝ, 2 ≤ |s| → φ s = 0)
    (m : ℕ) (hm : 0 < m) (k : ℤ) (hk : k ∉ Finset.Icc (-(m : ℤ)) (m : ℤ)) :
    φ ((2 / (m:ℝ)) * (k:ℝ)) = 0 := by
  have hNm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hPm : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hkR : (m:ℝ) ≤ |(k:ℝ)| := by
    by_contra hn
    have habs : |(k:ℝ)| ≤ (m:ℝ) := (lt_of_not_ge hn).le
    obtain ⟨hl,hr⟩ := abs_le.mp habs
    apply hk
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  apply hφ
  rw [abs_mul, abs_of_nonneg (div_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hPm.le)]
  calc
    (2 : ℝ) = (2 / (m:ℝ)) * (m:ℝ) := (div_mul_cancel₀ _ hNm).symm
    _ ≤ (2 / (m:ℝ)) * |(k:ℝ)| :=
      mul_le_mul_of_nonneg_left hkR (div_nonneg zero_le_two hPm.le)

end TuranConvex
