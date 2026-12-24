module
public import TuranConvex.ManuscriptActualFinitePolynomialFourierBulkSmoothKernel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TuranConvex.ManuscriptCompactMeasuredProfileLocalIteratedDerivativeTransport
import Mathlib.MeasureTheory.Measure.Prod

open Set Metric MeasureTheory Filter
open scoped BigOperators Topology ContDiff
namespace TuranConvex

/-- Genuine parameter derivatives of every literal iterated jet on
the original local signed interval; the compact bulk argument covers
zero frequency too, without differentiating a totalized zero. -/
public theorem manuscript_actual_finite_polynomial_fourier_bulk_iterated_hasDerivAt
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let Ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ : E => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∃ δ>0, ∀ (j : ℕ) (s : ℝ), |s|<δ → ∀ (θ : S) (t : ℝ),
      HasDerivAt (iteratedDeriv j (fun u : ℝ => Ψ u t θ))
        (iteratedDeriv (j+1) (fun u : ℝ => Ψ u t θ) s) s := by
  intro E S μ h K Ψ
  obtain ⟨f,hf,δ,hδ,hBulk⟩ := manuscript_actual_finite_polynomial_fourier_bulk_smooth_kernel d m P he
  let v := volume.restrict (Ioc (0:ℝ) 1)
  let ν := μ.toSphere.prod v
  let _ : IsFiniteMeasure v := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μ.toSphere.prod v))
  let g := fun w : S × ℝ => (w.1.val,w.2)
  let Y : Set (E×ℝ) := sphere (0:E) 1 ×ˢ Icc (0:ℝ) 1
  have hY : IsCompact Y := (isCompact_sphere _ _).prod isCompact_Icc
  have hg : Continuous g := (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have hRange : ∀ᵐ w ∂ν, g w∈Y := by
    have h : ∀ᵐ w ∂ν, w.2 ∈ Ioc (0:ℝ) 1 :=
      (Measure.ae_prod_iff_ae_ae (μ := μ.toSphere) (ν := v)
        (measurableSet_Ioc.preimage measurable_snd)).2
          (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc)
    exact h.mono fun w hw => ⟨w.1.property,Ioc_subset_Icc_self hw⟩
  refine ⟨δ,hδ,fun j s hs θ t => ?_⟩
  let gθ := fun w : S×ℝ => (t,θ.val,w.1.val,w.2)
  let Yθ : Set (ℝ × E × E × ℝ) := {t} ×ˢ ({θ.val} ×ˢ Y)
  have hYθ : IsCompact Yθ := isCompact_singleton.prod (isCompact_singleton.prod hY)
  have hGθ : Continuous gθ := continuous_const.prodMk (continuous_const.prodMk hg)
  have hAE : ∀ᵐ w ∂ν,gθ w∈Yθ :=
    hRange.mono fun _ hw => ⟨mem_singleton _,mem_singleton _,hw⟩
  exact manuscript_compact_measured_profile_local_iterated_derivative_transport
    ν gθ hGθ Yθ hYθ hAE f hf (fun u : ℝ => Ψ u t θ) δ
    (fun u hu => hBulk u hu θ t) j s hs

end TuranConvex
