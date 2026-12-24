module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
import TuranConvex.ManuscriptIntegrateFactorFreeComparisonResidual
import TuranConvex.ManuscriptIntegrateFactorFreeSqrtResidual
import Mathlib.Tactic.Linarith

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_comparison_integrated_remainder_controls_value_and_L1
    {X : Type*} [MeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]
    (Q B Γ z W Gap : X → ℝ) (b I vol s D M : ℝ)
    (hb : 0 < b) (hvol : 0 < vol) (hI : vol ≤ I)
    (hQ : Integrable Q ω) (hB : Integrable B ω) (hΓ : Integrable Γ ω)
    (hz : Integrable (fun θ => (z θ)^2) ω) (hW : Integrable W ω)
    (hL1 : Integrable Gap ω) (hW0 : ∀ᵐ θ ∂ω, 0 ≤ W θ)
    (hM : ω.real univ ≤ M)
    (hQInt : (∫ θ, Q θ ∂ω) = b/I-b/vol)
    (hWInt : (∫ θ, W θ ∂ω) = b/vol)
    (hSigned : 0 ≤ 2*(∫ θ, B θ ∂ω)+s*(∫ θ, Γ θ ∂ω)) :
    let E := 4*(∫ θ, (z θ)^2 ∂ω) + M*(s*D)^2
    let R := fun θ => Q θ - (2*B θ+s*Γ θ) + 4*(z θ)^2 + (s*D)^2
    (∀ᵐ θ ∂ω, 0 ≤ R θ ∧ Gap θ ≤ 4*Real.sqrt (W θ)*Real.sqrt (R θ)+4*R θ) →
    0 ≤ b/vol-b/I ∧ b/vol-b/I ≤ E ∧
      (∫ θ, Gap θ ∂ω) ≤ 4*(Real.sqrt (b/vol) * Real.sqrt E + E) := by
  intro E R hLocal
  let ℓ := fun θ => 2*B θ+s*Γ θ
  have h2B : Integrable (fun θ => (2 : ℝ)*B θ) ω := hB.const_mul 2
  have hsΓ : Integrable (fun θ => s*Γ θ) ω := hΓ.const_mul s
  have hℓ : Integrable ℓ ω := h2B.add hsΓ
  have hℓInt : 0 ≤ ∫ θ, ℓ θ ∂ω := by
    change 0 ≤ ∫ θ, (2*B θ+s*Γ θ) ∂ω
    rwa [integral_add h2B hsΓ,integral_const_mul,integral_const_mul]
  have hLocalR : ∀ᵐ θ ∂ω, 0 ≤ R θ := hLocal.mono (fun _ h => h.1)
  obtain ⟨hRI,hR0,hRIneq⟩ := manuscript_integrate_factor_free_comparison_residual
    ω Q ℓ z ((s*D)^2) M (b/I-b/vol) hQ hℓ hz (sq_nonneg _) hM hQInt hℓInt
    (hLocalR.mono (fun _ hx => ⟨0,le_rfl,by simpa only [zero_div] using hx⟩))
  have hSmall : (∫ θ, R θ ∂ω) ≤ b/I-b/vol+E := by
    change _ ≤ b/I-b/vol+(4*(∫ θ, (z θ)^2 ∂ω)+M*(s*D)^2)
    exact hRIneq.trans_eq (add_assoc _ _ _)
  have hVal : 0 ≤ b/vol-b/I :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left hb.le hvol hI)
  have hRE : (∫ θ, R θ ∂ω) ≤ E := by linarith only [hSmall,hVal]
  have hGlobal := manuscript_integrate_factor_free_sqrt_residual ω Gap W R
    hL1 hW hRI hW0 hLocalR (hLocal.mono (fun _ h => h.2))
  rw [hWInt] at hGlobal
  refine ⟨hVal,by linarith only [hSmall,hR0],?_⟩
  have hSq := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRE)
    (Real.sqrt_nonneg (b/vol))
  linarith only [hGlobal,hSq,hRE]

end TuranConvex
