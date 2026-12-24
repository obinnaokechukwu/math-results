module

public import TuranConvex.ManuscriptScaledCapRadialWeightRow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Metric Filter MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- The true central measured row equals the finite integral of the
frequency coefficients on the whole line. The exact cutoff kills
both coordinate endpoints and every point outside the real chart. -/
public theorem manuscript_actual_physical_central_row_exact
    (m j : ℕ) (D E : ℝ → ℂ) (c : ℕ → ℝ → ℂ) (W : ℝ → ℝ) (z : ℂ)
    (hE : Continuous E) (hc : ∀ p, Continuous (c p))
    (hW : Continuous W) (hS : tsupport W⊆Icc (-7/8:ℝ) (7/8)) :
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let f := fun y : ℝ => ((k y)^m/k y) • (manuscriptLatitudeCentralMask y • D y)
    let J := fun p : ℕ => ∫ y : ℝ, E y*(Complex.ofReal (W y)*c p y)
    (∀ y : ℝ, |y|≤9/10 → W y=(k y)^m/k y*manuscriptLatitudeCentralMask y) →
    (∀ y : ℝ, |y|≤7/8 → D y=E y*(∑ p ∈ Finset.range (j+1),z^p*c p y)) →
    (∫ y in Ioo (-1:ℝ) 1, f y)=∑ p ∈ Finset.range (j+1), z^p*J p := by
  intro k f J hWactual hD
  let U := Icc (-7/8:ℝ) (7/8)
  let I := Ioo (-1:ℝ) 1
  let P := Finset.range (j+1)
  let L := fun (p : ℕ) (y : ℝ) => E y*(Complex.ofReal (W y)*c p y)
  have hAnn := manuscript_latitude_physical_masks_data.2.2.2.2
  have hI (p : ℕ) : Integrable (L p) := by
    have hC : Continuous (L p) :=
      hE.mul ((Complex.continuous_ofReal.comp hW).mul (hc p))
    have hSub : tsupport (L p) ⊆ U := by
      change closure (Function.support (L p)) ⊆ U
      refine closure_minimal ?_ (show IsClosed U from isClosed_Icc)
      intro w hw
      apply hS
      apply subset_tsupport
      intro hz
      apply hw
      change E w*(Complex.ofReal (W w)*c p w)=0
      rw [hz,Complex.ofReal_zero,zero_mul,mul_zero]
    have hSc : HasCompactSupport (L p) :=
      (show IsCompact U from isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hSub
    exact hC.integrable_of_hasCompactSupport hSc
  have hPoint (y : ℝ) : I.indicator f y=∑ p ∈ P, z^p*L p y := by
    by_cases hy : y∈U
    · have hyB : (-7:ℝ)/8 ≤ y ∧ y ≤ (7:ℝ)/8 := Set.mem_Icc.mp hy
      have hNeg : -(7/8:ℝ) = (-7:ℝ)/8 := (neg_div _ _).symm
      have hyn : |y| ≤ (7:ℝ)/8 := abs_le.mpr (by
        rw [hNeg]
        exact hyB)
      have hyI : y∈I := ⟨(by norm_num : (-1:ℝ)< -7/8).trans_le hy.1,
        hy.2.trans_lt (by norm_num)⟩
      rw [indicator_of_mem hyI]
      change ((k y)^m/k y) • (manuscriptLatitudeCentralMask y • D y)=_
      rw [hD y hyn]
      simp only [L,hWactual y (hyn.trans (by norm_num)),Complex.real_smul,Complex.ofReal_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    · have hz : manuscriptLatitudeCentralMask y=0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hy (hAnn h))
      have hz₁ : f y=0 := by simp only [f,hz,zero_smul,smul_zero]
      have hzW : W y=0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hS h))
      rw [indicator_apply,hz₁,ite_self]
      simp only [L,hzW,Complex.ofReal_zero,zero_mul,mul_zero,Finset.sum_const_zero]
  change (∫ y in I, f y)=_
  rw [← integral_indicator measurableSet_Ioo]
  calc
    _ = ∫ y : ℝ, ∑ p ∈ P, z^p*L p y :=
      integral_congr_ae (Filter.Eventually.of_forall hPoint)
    _ = ∑ p ∈ P, ∫ y : ℝ, z^p*L p y :=
      integral_finsetSum P (fun p _ => (hI p).const_mul _)
    _ = _ := Finset.sum_congr rfl (fun p _ => integral_const_mul _ _)

end TuranConvex
