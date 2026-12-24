module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_literal_sqrt_profile_pairing_lower
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (W a : E → ℝ) (Φ : E → ℂ)
    (hW : MemLp (fun x => Real.sqrt (W x)) 2 μ)
    (hΦ : MemLp Φ 2 μ) (ha : AEStronglyMeasurable a μ)
    (hSq : ∀ x, (a x)^2 ≤ W x)
    (s : ℝ) (hs : 0 ≤ s) :
    let F := fun x => Real.sqrt (W x)*‖Φ x‖
    let G := fun x => ((a x : ℂ)*conj (Φ x)).re
    Integrable F μ ∧ Integrable G μ ∧
      s*(∫ x, G x ∂μ) ≤ s*(∫ x, F x ∂μ) := by
  intro F G
  have hFI : Integrable F μ := hW.integrable_mul hΦ.norm
  have hGm : AEStronglyMeasurable G μ :=
    Complex.continuous_re.comp_aestronglyMeasurable
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable ha).mul
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable hΦ.aestronglyMeasurable))
  have hBound (x : E) : ‖G x‖ ≤ F x := by
    have hAx : |a x| ≤ Real.sqrt (W x) := by
      have H := Real.sqrt_le_sqrt (hSq x)
      rwa [Real.sqrt_sq_eq_abs] at H
    change ‖((a x : ℂ)*conj (Φ x)).re‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hAx (norm_nonneg _)
  have hGI : Integrable G μ := hFI.mono' hGm (ae_of_all μ hBound)
  have hLe (x : E) : G x ≤ F x :=
    ((le_abs_self (G x)).trans_eq (Real.norm_eq_abs _).symm).trans (hBound x)
  exact ⟨hFI,hGI,mul_le_mul_of_nonneg_left (integral_mono hGI hFI hLe) hs⟩

end TuranConvex
