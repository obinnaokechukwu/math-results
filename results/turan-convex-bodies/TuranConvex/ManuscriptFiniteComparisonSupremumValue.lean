module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set

namespace TuranConvex

public theorem manuscript_finite_comparison_supremum_value
    (S : Set ℝ) (vol b E : ℝ) (hv : 0 < vol) (hb : 0 < b)
    (hE : 0 ≤ E) (hS : BddAbove S) (hBase : vol ∈ S)
    (hComp : ∀ I ∈ S, vol ≤ I → b/vol-b/I ≤ E) :
    0 ≤ b/vol-b/sSup S ∧ b/vol-b/sSup S ≤ E := by
  have hBaseSup : vol ≤ sSup S := le_csSup hS hBase
  have hSP : 0 < sSup S := hv.trans_le hBaseSup
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_left hb.le hv hBaseSup),?_⟩
  by_cases hCut : 0 < b/vol-E
  · have hAll : ∀ I ∈ S, I ≤ b/(b/vol-E) := by
      intro I hIS
      by_cases hI : vol ≤ I
      · have hIp : 0 < I := hv.trans_le hI
        have H : b/vol-E ≤ b/I := by linarith only [hComp I hIS hI]
        have hProd := (le_div_iff₀ hIp).1 H
        exact (le_div_iff₀ hCut).2 (by simpa only [mul_comm] using hProd)
      · have H : vol ≤ b/(b/vol-E) := by
          apply (le_div_iff₀ hCut).2
          have h := (div_mul_cancel₀ b hv.ne')
          nlinarith only [h,hE,hv.le,mul_nonneg hv.le hE]
        exact (le_of_not_ge hI).trans H
    have Hsup : sSup S ≤ b/(b/vol-E) := csSup_le ⟨vol,hBase⟩ hAll
    have HS : b/vol-E ≤ b/sSup S := by
      apply (le_div_iff₀ hSP).2
      have hProd := (le_div_iff₀ hCut).1 Hsup
      simpa only [mul_comm] using hProd
    linarith only [HS]
  · have hp : 0 ≤ b/sSup S := div_nonneg hb.le hSP.le
    linarith only [le_of_not_gt hCut,hp]

end TuranConvex
