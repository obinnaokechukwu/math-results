module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Complex.Trigonometric
import TuranConvex.ManuscriptActualWeightedInnerLayerTwoErrors
import TuranConvex.ManuscriptCutoffFluxLimitIdentity

open Set MeasureTheory
namespace TuranConvex

/-- The measured original cutoff identity and its two actual errors yield
the boundary flux, with the exact radial weighted phase and endpoint. -/
public theorem manuscript_actual_weighted_radial_phase_flux_limit_from_cutoffs
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (σ : Measure S) [IsFiniteMeasure σ]
    (d : ℕ) (κ M B : S → ℝ) (hMc : Continuous M) (hBc : Continuous B)
    (ζ : ℂ) (L : ℝ) (hL : 0≤L) :
    let e := fun v : S × ℝ => Complex.exp (Complex.I*Complex.ofReal (κ v.1*v.2))
    let f := fun v : S × ℝ => Complex.ofReal (v.2^d)*e v
    let ρ := σ.prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))
    let C := fun (ε r : ℝ) => Real.smoothTransition ((1-r)/ε)
    let D := fun (ε r : ℝ) => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
    Continuous f →
    (∀ w : S, ∀ r ∈ Ioc (0:ℝ) 1, ‖f (w,r)‖≤1) →
    (∀ w : S, ∀ r ∈ Icc (0:ℝ) 1, ‖f (w,r)-f (w,1)‖≤L*(1-r)) →
    (∀ ε : ℝ, 0<ε → ε<1 →
      ζ*(∫ v : S × ℝ, M v.1 • (C ε v.2 • f v) ∂ρ)=
        ∫ v : S × ℝ, B v.1 • (D ε v.2 • f v) ∂ρ) →
    ζ*(∫ v : S × ℝ, M v.1 • f v ∂ρ) = ∫ w : S, B w • e (w,1) ∂σ := by
  intro e f ρ C D hfc hAbs hLip hCutoff
  let I := ∫ v : S × ℝ, M v.1 • f v ∂ρ
  let J := ∫ w : S, B w • e (w,1) ∂σ
  let Iε := fun ε : ℝ => ∫ v : S × ℝ, M v.1 • (C ε v.2 • f v) ∂ρ
  let Jε := fun ε : ℝ => ∫ v : S × ℝ, B v.1 • (D ε v.2 • f v) ∂ρ
  let U₀ := ∫ w : S, |M w| ∂σ
  let V₀ := (∫ w : S, |B w| ∂σ)*L
  have hU₀ : 0≤U₀ := integral_nonneg (fun w => abs_nonneg _)
  have hV₀ : 0≤V₀ := mul_nonneg (integral_nonneg (fun w => abs_nonneg _)) hL
  have hOne (w : S) : f (w,1)=e (w,1) := by
    change Complex.ofReal ((1:ℝ)^d)*e (w,1)=_
    rw [one_pow,Complex.ofReal_one,one_mul]
  have hF₀ : ∫ w : S, B w • f (w,1) ∂σ=J :=
    integral_congr_ae (Filter.Eventually.of_forall fun w => congrArg (fun z => B w • z) (hOne w))
  apply manuscript_cutoff_flux_limit_identity ζ I J Iε Jε U₀ V₀ hU₀ hV₀
  intro ε hε hε₁
  have hErr := manuscript_actual_weighted_inner_layer_two_errors σ M B hMc hBc
    f hfc L hL hAbs hLip ε hε hε₁.le
  refine ⟨?_,hErr.1,?_⟩
  · exact hCutoff ε hε hε₁
  · have hErr₂ := hErr.2
    rw [hF₀] at hErr₂
    exact hErr₂

end TuranConvex
