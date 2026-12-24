module

public import TuranConvex.ManuscriptPhysicalCapAnnularIntegralRescale
public import TuranConvex.ManuscriptScaledCapRadialWeightRow
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set Metric Filter MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- Exact physical annulus row for a parameter jet with its genuine
pointwise frequency factorization. The radius power, Lebesgue
Jacobian, static pole exponential, and every frequency coefficient
are all retained, with no conditioning on an unmeasured choice. -/
public theorem manuscript_actual_physical_cap_annular_row_exact
    (m j : ℕ) (R : ℝ) (hR : 0<R) (hR₂ : R≤2/3)
    (D E : ℝ → ℂ) (c : ℕ → ℝ → ℂ) (W : ℝ → ℝ) (u z : ℂ)
    (hE : Continuous E) (hc : ∀ p, Continuous (c p))
    (hW : Continuous W) (hS : tsupport W ⊆ Icc (1/2:ℝ) (9/8)) :
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    let f := fun r : ℝ => (r^m/k r) • (manuscriptLatitudeCapMask (k r) • D r)
    let J := fun p : ℕ => ∫ w : ℝ, E w*(Complex.ofReal (W w)*c p w)
    (∀ w : ℝ, |R*w|≤3/4 → W w=w^m/k (R*w)*manuscriptLatitudeCapMask (k (R*w))*
      manuscriptCapDyadicAnnularCutoff w) →
    (∀ w : ℝ, |R*w|≤3/4 → D (R*w)=u*(E w*(∑ p ∈ Finset.range (j+1),z^p*c p w))) →
    (∫ v in Ioo (0:ℝ) 1, manuscriptCapDyadicAnnularCutoff (v/R) • f v)=
      Complex.ofReal (R^(m+1))*u*(∑ p ∈ Finset.range (j+1), z^p*J p) := by
  intro k f J hWactual hD
  let U := Icc (1/2:ℝ) (9/8)
  let P := Finset.range (j+1)
  let L := fun (p : ℕ) (w : ℝ) => E w*(Complex.ofReal (W w)*c p w)
  let A := fun w : ℝ => (Complex.ofReal (R^m)*u)*(∑ p ∈ P, z^p*L p w)
  have hAnn := manuscript_cap_dyadic_cutoff_data.2.2.2.2.2
  have hI (p : ℕ) : Integrable (L p) := by
    have hC : Continuous (L p) :=
      hE.mul ((Complex.continuous_ofReal.comp hW).mul (hc p))
    have hSc : HasCompactSupport (L p) := by
      have hsupp : Function.support (L p) ⊆ U := by
        intro w hw
        apply hS
        apply subset_tsupport
        intro hz
        apply hw
        change E w*(Complex.ofReal (W w)*c p w)=0
        rw [hz,Complex.ofReal_zero,zero_mul,mul_zero]
      exact (show IsCompact U from isCompact_Icc).of_isClosed_subset
        (isClosed_tsupport _) (closure_minimal hsupp (show IsClosed U from isClosed_Icc))
    exact hC.integrable_of_hasCompactSupport hSc
  have hPoint (w : ℝ) : manuscriptCapDyadicAnnularCutoff w • f (R*w)=A w := by
    by_cases hw : w∈U
    · have hP₀ : 0≤w := (by norm_num : (0:ℝ)≤1/2).trans hw.1
      have hR₀ : |R*w|≤3/4 := by
        rw [abs_of_nonneg (mul_nonneg hR.le hP₀)]
        calc
          _ ≤ (2/3:ℝ)*(9/8) := mul_le_mul hR₂ hw.2 hP₀ (by norm_num)
          _ = _ := by norm_num
      change manuscriptCapDyadicAnnularCutoff w •
        (( (R*w)^m/k (R*w)) • (manuscriptLatitudeCapMask (k (R*w)) • D (R*w)))=_
      rw [hD w hR₀]
      simp only [A,L,hWactual w hR₀,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,
        mul_pow,Complex.ofReal_pow]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    · have hz : manuscriptCapDyadicAnnularCutoff w=0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hw (hAnn h))
      have hzW : W w=0 := image_eq_zero_of_notMem_tsupport (fun h => hw (hS h))
      simp only [hz,zero_smul,A,L,hzW,Complex.ofReal_zero,zero_mul,mul_zero,Finset.sum_const_zero]
  have hSums : (∫ w : ℝ, A w)=
      (Complex.ofReal (R^m)*u)*(∑ p ∈ P, z^p*J p) := by
    change (∫ w : ℝ, (Complex.ofReal (R^m)*u)*(∑ p ∈ P,z^p*L p w))=_
    rw [integral_const_mul,integral_finsetSum P (fun p _ => (hI p).const_mul _)]
    apply congrArg (fun y : ℂ => (Complex.ofReal (R^m)*u)*y)
    exact Finset.sum_congr rfl (fun p _ => integral_const_mul _ _)
  rw [manuscript_physical_cap_annular_integral_rescale f R hR hR₂]
  calc
    _ = R • (∫ w : ℝ, A w) := by
      exact congrArg (fun x : ℂ => R • x)
        (integral_congr_ae (Filter.Eventually.of_forall hPoint))
    _ = _ := by rw [hSums,Complex.real_smul,pow_succ,Complex.ofReal_mul]; ring

end TuranConvex
