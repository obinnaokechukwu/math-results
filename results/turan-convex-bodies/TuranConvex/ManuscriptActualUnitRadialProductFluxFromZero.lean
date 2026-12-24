module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptContinuousUnitRadialProductIntegrable
import Mathlib.Tactic.Ring

open Set MeasureTheory
namespace TuranConvex

/-- The literal measured positive unit radial flux identity from the zero
iterated signed-polar integral, using compact joint continuity, not a
formal product-integration premise. -/
public theorem manuscript_actual_unit_radial_product_flux_from_zero
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (σ : Measure S) [IsFiniteMeasure σ]
    (ζ : ℂ) (C D : ℝ → ℝ) (B : S → ℝ)
    (e : S × ℝ → ℂ) (M : S × ℝ → ℝ)
    (hCc : Continuous C) (hDc : Continuous D) (hBc : Continuous B)
    (hEc : Continuous e) (hMc : Continuous M)
    (hZeroIter : (∫ w : S, (∫ r in Ioc (0:ℝ) 1,
      M (w,r) • (e (w,r)*(ζ*Complex.ofReal (C r)-Complex.ofReal (D r*B w)))) ∂σ)=0) :
    let ρ := σ.prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))
    ζ*(∫ v : S × ℝ, M v • (e v*Complex.ofReal (C v.2)) ∂ρ) =
      ∫ v : S × ℝ, M v • (e v*Complex.ofReal (D v.2*B v.1)) ∂ρ := by
  intro ρ
  let g := fun v : S × ℝ => e v*(ζ*Complex.ofReal (C v.2)-Complex.ofReal (D v.2*B v.1))
  have hu : Continuous (fun v : S × ℝ => e v*Complex.ofReal (C v.2)) :=
    hEc.mul (Complex.continuous_ofReal.comp (hCc.comp continuous_snd))
  have hv : Continuous (fun v : S × ℝ => e v*Complex.ofReal (D v.2*B v.1)) :=
    hEc.mul (Complex.continuous_ofReal.comp ((hDc.comp continuous_snd).mul (hBc.comp continuous_fst)))
  have hg : Continuous g :=
    hEc.mul ((continuous_const.mul (Complex.continuous_ofReal.comp (hCc.comp continuous_snd))).sub
      (Complex.continuous_ofReal.comp ((hDc.comp continuous_snd).mul (hBc.comp continuous_fst))))
  let U := fun v : S × ℝ => M v • (e v*Complex.ofReal (C v.2))
  let V := fun v : S × ℝ => M v • (e v*Complex.ofReal (D v.2*B v.1))
  let W := fun v : S × ℝ => M v • g v
  have hU : Integrable U ρ := manuscript_continuous_unit_radial_product_integrable σ U (hMc.smul hu)
  have hV : Integrable V ρ := manuscript_continuous_unit_radial_product_integrable σ V (hMc.smul hv)
  have hW : Integrable W ρ := manuscript_continuous_unit_radial_product_integrable σ W (hMc.smul hg)
  have hEq : (∫ v, W v ∂ρ)=0 := by
    rw [integral_prod _ hW]
    exact hZeroIter
  have hWUV : W=fun v => ζ*U v-V v := by
    funext v
    simp only [W,U,V,g,Complex.real_smul]
    ring
  rw [hWUV,integral_sub (hU.const_mul ζ) hV,integral_const_mul] at hEq
  exact sub_eq_zero.mp hEq

end TuranConvex
