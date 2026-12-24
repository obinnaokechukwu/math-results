module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
import TuranConvex.ManuscriptComparisonIntegratedRemainderControlsValueAndL1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace TuranConvex

public structure ManuscriptIntegratedComparisonFields {X : Type*} [MeasurableSpace X]
    (ω : Measure X) (Q B Γ z W Gap : X → ℝ) (b I vol ηK2 : ℝ) : Prop where
  qIntegrable : Integrable Q ω
  pairingIntegrable : Integrable B ω
  gammaIntegrable : Integrable Γ ω
  defectIntegrable : Integrable (fun θ => (z θ)^2) ω
  indicatorIntegrable : Integrable W ω
  gapIntegrable : Integrable Gap ω
  indicatorNonneg : ∀ᵐ θ ∂ω, 0 ≤ W θ
  qMass : (∫ θ, Q θ ∂ω) = b/I-b/vol
  indicatorMass : (∫ θ, W θ ∂ω) = b/vol
  defectBound : (∫ θ, (z θ)^2 ∂ω) ≤ ηK2

public theorem manuscript_comparison_actual_weighted_integration_from_fields
    {X : Type*} [MeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]
    (Q B Γ z W Gap : X → ℝ) (b I vol ηK2 M Cp CV D ε nV : ℝ)
    (hb : 0 < b) (hv : 0 < vol) (hI : vol ≤ I)
    (hM : ω.real univ ≤ M)
    (hCp : 0 ≤ Cp) (hε : 0 ≤ ε)
    (hV : nV ≤ CV * ∫ θ, Γ θ ∂ω)
    (hPair : |∫ θ, B θ ∂ω| ≤ Cp*ε*nV)
    (data : ManuscriptIntegratedComparisonFields ω Q B Γ z W Gap b I vol ηK2) :
    let c := 2*Cp*CV
    let s := c*ε
    let R := fun θ => Q θ - (2*B θ+s*Γ θ) + 4*(z θ)^2 + (s*D)^2
    let ℰ := 4*ηK2+M*(c*D)^2*ε^2
    (∀ᵐ θ ∂ω, 0 ≤ R θ ∧ Gap θ ≤ 4*Real.sqrt (W θ)*Real.sqrt (R θ)+4*R θ) →
    0 ≤ b/vol-b/I ∧ b/vol-b/I ≤ ℰ ∧
      (∫ θ, Gap θ ∂ω) ≤ 4*(Real.sqrt (b/vol)*Real.sqrt ℰ+ℰ) := by
  intro c s R ℰ hLocal
  have hSigned : 0 ≤ 2*(∫ θ, B θ ∂ω) + s*(∫ θ, Γ θ ∂ω) := by
    have H := hPair.trans (mul_le_mul_of_nonneg_left hV (mul_nonneg hCp hε))
    have hlo := (abs_le.mp H).1
    change 0 ≤ 2*(∫ θ, B θ ∂ω) + (2*Cp*CV*ε)*(∫ θ, Γ θ ∂ω)
    nlinarith only [hlo]
  obtain ⟨hValue0,hValue,hGap⟩ := manuscript_comparison_integrated_remainder_controls_value_and_L1
    ω Q B Γ z W Gap b I vol s D M hb hv hI data.qIntegrable data.pairingIntegrable data.gammaIntegrable
    data.defectIntegrable data.indicatorIntegrable data.gapIntegrable data.indicatorNonneg hM
    data.qMass data.indicatorMass hSigned hLocal
  let ℰ₀ := 4*(∫ θ, (z θ)^2 ∂ω)+M*(s*D)^2
  have hError : ℰ₀ ≤ ℰ := by
    have hErr : M*(s*D)^2 = M*(c*D)^2*ε^2 := by
      change M*((c*ε)*D)^2 = M*(c*D)^2*ε^2
      ring
    change 4*(∫ θ, (z θ)^2 ∂ω)+M*(s*D)^2 ≤ 4*ηK2+M*(c*D)^2*ε^2
    rw [hErr]
    exact add_le_add (mul_le_mul_of_nonneg_left data.defectBound (by norm_num)) le_rfl
  refine ⟨hValue0,hValue.trans hError,hGap.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hError) (Real.sqrt_nonneg _)) hError)
    (by norm_num)

end TuranConvex
