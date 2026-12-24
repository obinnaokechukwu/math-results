module
public import TuranConvex.ManuscriptPwsCarrierRealTrace
public import TuranConvex.ManuscriptScalarFourierCompactDensityParityFactors
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptCompactDensityEntireRadialTube
import TuranConvex.ManuscriptBoasKacLineL1
import TuranConvex.ManuscriptBoasKacLineSupport
import TuranConvex.ManuscriptBoasKacLineReflection
import TuranConvex.ManuscriptBoasKacLineDensitySplit
import TuranConvex.ManuscriptBoasKacWeightedRadialCarriersL2

open MeasureTheory Set
open scoped BigOperators
open FormalMultilinearSeries

namespace TuranConvex

@[expose] public noncomputable def manuscript_boas_kac_even_radial_carrier
    (d : ℕ) (g : ℝ → ℂ) (z : Fin d → ℂ) : ℂ :=
  let μ := volume.restrict (Icc (-1 : ℝ) 1)
  let gE := fun x : ℝ => (2 : ℂ)⁻¹ * (g x + g (-x))
  ofScalarsSum (E := ℂ) (fun n => manuscript_scalar_fourier_moment_coefficient μ gE (2*n))
    (∑ j, (z j)^2)

@[expose] public noncomputable def manuscript_boas_kac_odd_radial_carrier
    (d : ℕ) (g : ℝ → ℂ) (k : Fin d) (z : Fin d → ℂ) : ℂ :=
  let μ := volume.restrict (Icc (-1 : ℝ) 1)
  let gO := fun x : ℝ => (2 : ℂ)⁻¹ * (g x - g (-x))
  z k * ofScalarsSum (E := ℂ) (fun n => manuscript_scalar_fourier_moment_coefficient μ gO (2*n+1))
    (∑ j, (z j)^2)

@[expose] public noncomputable def manuscript_pws_radial_admissible
    (d : ℕ) (F : (Fin d → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ F univ ∧
    MemLp (manuscript_pws_carrier_real_trace F) 2 volume ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
      let z : Fin d → ℂ := fun j => (x j : ℂ) + Complex.I * (y j : ℂ)
      ‖F z‖ ≤ C * (1 + ‖z‖) * Real.exp ‖y‖

public theorem manuscript_boas_kac_actual_radial_carriers_admissible
    {d : ℕ} (g : ℝ → ℂ) (W : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Icc (-1 : ℝ) 1)))
    (hW : Function.Even W)
    (hF : ∀ r : ℝ, ‖∫ x, g x * Complex.exp (((-(x : ℂ)) * Complex.I) * (r : ℂ))
      ∂(volume.restrict (Icc (-1 : ℝ) 1))‖ ^ 2 = W r)
    (hWeight : IntegrableOn (fun r : ℝ => r^d • W r) (Ioi 0)) :
    manuscript_pws_radial_admissible (d+1) (manuscript_boas_kac_even_radial_carrier (d+1) g) ∧
      ∀ k, manuscript_pws_radial_admissible (d+1) (manuscript_boas_kac_odd_radial_carrier (d+1) g k) := by
  let μ := volume.restrict (Icc (-1 : ℝ) 1)
  let E := EuclideanSpace ℝ (Fin (d+1))
  let F := fun z : ℂ => ∫ x, g x * Complex.exp (((-(x : ℂ)) * Complex.I) * z) ∂μ
  let gE := fun x : ℝ => (2 : ℂ)⁻¹ * (g x + g (-x))
  let gO := fun x : ℝ => (2 : ℂ)⁻¹ * (g x - g (-x))
  let Q := fun z : Fin (d+1) → ℂ => ∑ j, (z j)^2
  let A := ofScalarsSum (E := ℂ) (fun n => manuscript_scalar_fourier_moment_coefficient μ gE (2*n))
  let D := ofScalarsSum (E := ℂ) (fun n => manuscript_scalar_fourier_moment_coefficient μ gO (2*n+1))
  let Cₑ : (Fin (d+1) → ℂ) → ℂ := fun z => A (Q z)
  let Cₒ (k : Fin (d+1)) (z : Fin (d+1) → ℂ) := z k * D (Q z)
  have hμ : ∀ᵐ x ∂μ, |x| ≤ 1 := manuscript_boas_kac_line_support
  have hg₁ : Integrable g μ := manuscript_boas_kac_line_l1 g hg
  have hNeg : MeasurePreserving (fun x : ℝ => -x) μ μ := manuscript_boas_kac_line_reflection
  obtain ⟨hgE, hgO, hFE, hFO, hEven, hOdd⟩ := manuscript_boas_kac_line_density_split μ g hg₁ hμ hNeg
  have hAS := ((manuscript_scalar_fourier_compact_density_parity_factors μ gE hgE hμ).1 hEven).1
  have hDS := ((manuscript_scalar_fourier_compact_density_parity_factors μ gO hgO hμ).2 hOdd).1
  have hA : ∀ z : ℂ, (2 : ℂ)⁻¹ * (F z + F (-z)) = A (z^2) :=
    fun z => (hFE z).symm.trans (hAS z)
  have hD : ∀ z : ℂ, (2 : ℂ)⁻¹ * (F z - F (-z)) = z * D (z^2) :=
    fun z => (hFO z).symm.trans (hDS z)
  obtain ⟨hEA, hEB⟩ := (manuscript_compact_density_entire_radial_tube (d+1) μ gE hgE hμ).1 hEven
  obtain ⟨hOA, C, hC, hOB⟩ := (manuscript_compact_density_entire_radial_tube (d+1) μ gO hgO hμ).2 hOdd
  have hw : IntegrableOn (fun r : ℝ => r^(d+1-1) • W r) (Ioi 0) := by simpa only [Nat.add_sub_cancel] using hWeight
  obtain ⟨hL2E, hL2O⟩ := manuscript_boas_kac_actual_radial_carriers_memLp2
    (Nat.zero_lt_succ d) F A D W hW hF hw hA hD hEA hOA
  let M := ∫ x, ‖gE x‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg fun x => norm_nonneg (gE x)
  have hTheE : ∀ (x y : E),
      let z : Fin (d+1) → ℂ := fun j => (x j : ℂ) + Complex.I * (y j : ℂ)
      ‖Cₑ z‖ ≤ M * (1 + ‖z‖) * Real.exp ‖y‖ := by
    intro x y
    let z : Fin (d+1) → ℂ := fun j => (x j : ℂ) + Complex.I * (y j : ℂ)
    calc
      ‖Cₑ z‖ ≤ M * Real.exp ‖y‖ := hEB x y
      _ = (M * 1) * Real.exp ‖y‖ := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) hM)
        (Real.exp_nonneg _)
  exact ⟨⟨hEA, hL2E, M, hM, hTheE⟩, fun k => ⟨hOA k, hL2O k, C, hC, hOB k⟩⟩

end TuranConvex
