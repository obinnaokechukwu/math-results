module

public import TuranConvex.ManuscriptActualFinitePolynomialFourierBulkSmoothKernel
public import TuranConvex.ManuscriptActualCompactParameterIntegralIteratedDeriv
public import TuranConvex.ManuscriptIteratedRealParamPartialJoint
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Prod

open Set Metric MeasureTheory Filter
open scoped Topology BigOperators ContDiff

namespace TuranConvex

/-- Joint frequency/direction continuity of every ordinary
parameter jet on the same signed local interval of the actual
normalized polynomial path. This covers the actual profile at
nonzero s and the Taylor coefficients at zero. -/
public theorem manuscript_actual_tay_local_jets_joint_continuous
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let h := fun (s : ℝ) (x : E) =>
      1+∑ i : Fin m, s^(i.val+1)*MvPolynomial.eval x.ofLp (P i)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ : E => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∃ δ>0, ∀ (j : ℕ) (s₀ : ℝ), |s₀|<δ →
      Continuous (fun u : ℝ × S => iteratedDeriv j (fun s : ℝ => ψ s u.1 u.2) s₀) := by
  intro E S μ h K ψ
  obtain ⟨F,hF,δ,hδ,hBulk⟩ :=
    manuscript_actual_finite_polynomial_fourier_bulk_smooth_kernel d m P he
  refine ⟨δ,hδ,?_⟩
  intro j s₀ hs₀
  obtain ⟨J,hJ,hJet⟩ := manuscript_iterated_real_param_partial_joint F hF j
  let ri := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let ν := μ.toSphere.prod ri
  let _ : IsFiniteMeasure ri := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μ.toSphere.prod ri))
  have hRad : ∀ᵐ wr : S×ℝ ∂ν, wr.2∈Ioc (0:ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (μ := μ.toSphere) (ν := ri)
      (measurableSet_Ioc.preimage measurable_snd)).2
      (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc)
  let T := (univ : Set S) ×ˢ Icc (0:ℝ) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hT : IsCompact T := isCompact_univ.prod isCompact_Icc
  have hTAE : ∀ᵐ wr : S×ℝ ∂ν, wr∈T :=
    hRad.mono (fun wr hr => ⟨mem_univ _,Ioc_subset_Icc_self hr⟩)
  let A := fun (u : ℝ×S) (wr : S×ℝ) =>
    J (s₀,u.1,u.2.val,wr.1.val,wr.2)
  have hAC : Continuous (Function.uncurry A) := by
    apply (hJ 0).continuous.comp
    exact continuous_const.prodMk
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd))))
  have hI := continuous_parametric_integral_of_continuous (μ := ν) hAC hT
  change Continuous (fun u : ℝ×S => ∫ wr : S×ℝ, A u wr ∂(ν.restrict T)) at hI
  rw [Measure.restrict_eq_self_of_ae_mem hTAE] at hI
  have hRep : (fun u : ℝ×S => iteratedDeriv j (fun s : ℝ => ψ s u.1 u.2) s₀) =
      fun u : ℝ×S => ∫ wr : S×ℝ, A u wr ∂ν := by
    funext u
    let g := fun wr : S×ℝ => (u.1,u.2.val,wr.1.val,wr.2)
    let G : Set (ℝ × E × E × ℝ) :=
      {u.1} ×ˢ ({u.2.val} ×ˢ (sphere (0:E) 1 ×ˢ Icc (0:ℝ) 1))
    have hG : IsCompact G := isCompact_singleton.prod
      (isCompact_singleton.prod ((isCompact_sphere _ _).prod isCompact_Icc))
    have hg : Continuous g := continuous_const.prodMk (continuous_const.prodMk
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
    have hGAE : ∀ᵐ wr : S×ℝ ∂ν, g wr∈G :=
      hRad.mono (fun wr hr => ⟨mem_singleton _,mem_singleton _,wr.1.property,
        Ioc_subset_Icc_self hr⟩)
    let Pf := fun s : ℝ => ∫ wr : S×ℝ, F (s,g wr) ∂ν
    have hNear : ∀ᶠ s : ℝ in 𝓝 s₀, |s|<δ := by
      have h : Tendsto (fun s : ℝ => |s|) (𝓝 s₀) (𝓝 |s₀|) :=
        continuous_abs.continuousAt.tendsto
      exact h.eventually (gt_mem_nhds hs₀)
    have hEq : (fun s : ℝ => ψ s u.1 u.2)=ᶠ[𝓝 s₀] Pf :=
      hNear.mono (fun s hs => hBulk s hs u.2 u.1)
    have hD := manuscript_actual_compact_parameter_integral_iterated_deriv
      ν g hg G hG hGAE F hF j
    rw [(hEq.iteratedDeriv j).eq_of_nhds,hD.1 s₀]
    apply integral_congr_ae
    exact ae_of_all _ fun wr => hJet s₀ (g wr)

  rw [hRep]
  exact hI

end TuranConvex
