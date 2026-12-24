module
public import TuranConvex.Interface
public import Mathlib.Analysis.Fourier.LpSpace
public section
open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
namespace TuranConvex
private theorem standard_pairing {d : ℕ} (inv : Bool) (f g : Ambient d → ℂ)
    (hf : Integrable f) (hg : Integrable g) :
    let T := if inv then (𝓕⁻ : (Ambient d → ℂ) → (Ambient d → ℂ)) else 𝓕
    (∫ x, g x * T f x) = ∫ x, T g x * f x := by
  let L := if inv then -(innerₗ (Ambient d)) else innerₗ (Ambient d)
  have hc : Continuous (fun p : Ambient d × Ambient d ↦ L p.1 p.2) := by
    cases inv
    · exact continuous_inner
    · exact continuous_inner.neg
  have hflip : L.flip=L := by
    cases inv <;> ext x y <;> simp [L,real_inner_comm]
  have H := VectorFourier.integral_bilin_fourierIntegral_eq_flip (L:=L)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar hc hf hg
  rw [hflip] at H
  cases inv
  · simpa [L,Real.fourier_eq,VectorFourier.fourierIntegral,mul_comm] using H
  · simpa [L,Real.fourierInv_eq,VectorFourier.fourierIntegral,mul_comm] using H

private theorem one_sign {d : ℕ} (inv : Bool) (f : Ambient d → ℂ)
    (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    let T := if inv then (𝓕⁻ : (Ambient d → ℂ) → (Ambient d → ℂ)) else 𝓕
    let L := if inv then (𝓕⁻ : Lp ℂ 2 (volume : Measure (Ambient d)) → Lp ℂ 2 (volume : Measure (Ambient d))) else 𝓕
    T f =ᵐ[volume] (⇑(L (h2.toLp f))) := by
  let T := if inv then (𝓕⁻ : (Ambient d → ℂ) → (Ambient d → ℂ)) else 𝓕
  let S := if inv then (𝓕⁻ : 𝓢(Ambient d,ℂ) → 𝓢(Ambient d,ℂ)) else 𝓕
  let P := if inv then (𝓕⁻ : Lp ℂ 2 (volume : Measure (Ambient d)) → Lp ℂ 2 (volume : Measure (Ambient d))) else 𝓕
  let l := h2.toLp f
  let u := P l
  have hc : Continuous (T f) := by
    cases inv
    · exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
    · exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg h1
  change T f =ᵐ[volume] (⇑u)
  refine ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
     ((Lp.memLp u).locallyIntegrable (by norm_num)) ?_
  intro g hg hcpt
  have hgC : HasCompactSupport (Complex.ofRealCLM ∘ g) := hcpt.comp_left rfl
  let ϕ : 𝓢(Ambient d,ℂ) := hgC.toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) from Complex.ofRealCLM.contDiff.comp hg)
  have hϕ (x : Ambient d) : ϕ x=(g x:ℂ) := rfl
  have hS : (⇑(S ϕ)) = T (⇑ϕ) := by
    cases inv
    · exact SchwartzMap.fourier_coe ϕ
    · exact SchwartzMap.fourierInv_coe ϕ
  have he : (∫ x, S ϕ x • l x) = ∫ x, ϕ x • u x := by
    cases inv
    · have H := congrArg (fun D : 𝓢'(Ambient d,ℂ) ↦ D ϕ) (Lp.fourier_toTemperedDistribution_eq l)
      simpa only [S,u,P,Bool.false_eq_true,ite_false,TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply] using H
    · have H := congrArg (fun D : 𝓢'(Ambient d,ℂ) ↦ D ϕ) (Lp.fourierInv_toTemperedDistribution_eq l)
      simpa only [S,u,P,ite_true,TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply] using H
  calc
    (∫ x, g x • T f x) = ∫ x, ϕ x * T f x := by
      simp only [hϕ,Complex.real_smul]
    _ = ∫ x, T (⇑ϕ) x * f x := standard_pairing inv f ϕ h1 ϕ.integrable
    _ = ∫ x, S ϕ x • l x := by
      simp only [←hS,smul_eq_mul]
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [show l x=f x from hx]
    _ = ∫ x, ϕ x • u x := he
    _ = ∫ x, g x • u x := by simp only [hϕ,smul_eq_mul,Complex.real_smul]

/-- Both signs of the standard 2π-normalized Fourier integral agree almost everywhere
with the Hilbert-space Plancherel transforms of the same genuine L¹ ∩ L² function. -/
theorem fourier_integrals_eq_L2_ae {d : ℕ} (f : Ambient d → ℂ)
    (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    (𝓕 f : Ambient d → ℂ) =ᵐ[volume] (⇑(𝓕 (h2.toLp f) : Lp ℂ 2 volume)) ∧
    (𝓕⁻ f : Ambient d → ℂ) =ᵐ[volume] (⇑(𝓕⁻ (h2.toLp f) : Lp ℂ 2 volume)) := by
  exact ⟨one_sign false f h1 h2,one_sign true f h1 h2⟩
end TuranConvex
