module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualFinitePolynomialFourierBulkSmoothKernel
import TuranConvex.ManuscriptCompactMeasuredProfileDerivativeUniform
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter Metric MeasureTheory
open scoped BigOperators Topology
namespace TuranConvex

/-- The actual normalized Fourier profile and all its true parameter
derivatives are uniformly bounded on |t|≤1, including t=0. The bound
comes from the compact physical signed bulk representation, with no
input derivative or Fourier decay assumption. -/
public theorem manuscript_actual_finite_polynomial_fourier_low_frequency
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∃ δ>0, ∀ j : ℕ, ∃ C≥0, ∀ t : ℝ, |t|≤1 → ∀ θ : S,
      ContinuousOn (iteratedDeriv j (fun s => ψ s t θ)) (Ioo (-δ) δ) ∧
      ∀ s : ℝ, |s|<δ → ‖iteratedDeriv j (fun u => ψ u t θ) s‖≤C := by
  intro E S μ h K ψ
  let V := ℝ × E × E × ℝ
  let ri := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let ν := μ.toSphere.prod ri
  let _ : IsFiniteMeasure ri := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μ.toSphere.prod ri))
  obtain ⟨F,hF,δ,hδ,hKernel⟩ := manuscript_actual_finite_polynomial_fourier_bulk_smooth_kernel d m P he
  let K₀ : Set V := Icc (-1:ℝ) 1 ×ˢ (S ×ˢ (S ×ˢ Icc (0:ℝ) 1))
  have hK₀ : IsCompact K₀ :=
    isCompact_Icc.prod ((isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod isCompact_Icc))
  let I := {t : ℝ // |t|≤1} × S
  let G := fun (i : I) (wr : S × ℝ) => (i.1.val,i.2.val,wr.1.val,wr.2)
  have hG (i : I) : Continuous (G i) := continuous_const.prodMk (continuous_const.prodMk
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
  have hAE_r : ∀ᵐ wr : S × ℝ ∂ν, wr.2∈Ioc (0:ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (μ := μ.toSphere) (ν := ri)
      (measurableSet_Ioc.preimage measurable_snd)).2
      (ae_of_all _ (fun _ => ae_restrict_mem measurableSet_Ioc))
  have hAE (i : I) : ∀ᵐ wr ∂ν, G i wr∈K₀ :=
    hAE_r.mono (fun wr hr => ⟨abs_le.mp i.1.property,i.2.property,wr.1.property,
      Ioc_subset_Icc_self hr⟩)
  have hEq (s : ℝ) (hs : |s|<δ) (i : I) :
      ψ s i.1.val i.2=∫ wr, F (s,G i wr) ∂ν :=
    hKernel s hs i.2 i.1.val
  have H := manuscript_compact_measured_profile_derivative_uniform
    ν F hF K₀ hK₀ G hG hAE δ hδ (fun s i => ψ s i.1.val i.2) hEq
  refine ⟨δ,hδ,?_⟩
  intro j
  obtain ⟨C,hC,hBound⟩ := H j
  exact ⟨C,hC,fun t ht θ => hBound (⟨t,ht⟩,θ)⟩

end TuranConvex
