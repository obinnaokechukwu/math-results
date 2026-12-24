module
public import TuranConvex.ManuscriptAmbientTaylorWeightedRayMax
public import TuranConvex.ManuscriptActualAmbientDiscrepancyTaylor
public import TuranConvex.ManuscriptActualComparisonSupportBounds

open MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace Pointwise

namespace TuranConvex

/-- The paper's actual ambient discrepancy polynomial J through order 2r
has Euclidean coefficient norm bounded by the actual Γ integral. The measure
is exactly the normalized polar sphere with the paper's h^(-D) density. -/
public theorem manuscript_actual_ambient_J_le_weighted_Gamma (d r : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Set E), IsCompact K → (∀ x ∈ K, -x ∈ K) →
        closedBall (0 : E) (1/2) ⊆ K → K ⊆ closedBall (0 : E) 2 →
        0 < μ.real K →
        ∀ f : E → ℂ, Continuous f → HasCompactSupport f →
          Function.support f ⊆ (2 : ℝ) • K →
          let F := compareShapeVariation_manuscriptLiteralFourier f
          let Θ := compareShapeVariation_manuscriptLiteralFourier
            (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
          let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
          let Z := fun ξ : E => (F ξ-(Θ ξ)^2)/(2*Θ ξ)
          let Zline := fun (θ : sphere (0 : E) 1) (t : ℝ) => Z ((t/h θ) • (θ : E))
          let Γ := fun θ =>
            (Finset.range (2*r+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos (2*r))⟩
              (fun n => ‖iteratedDeriv n (Zline θ) 0‖)
          let ω := σ.withDensity (fun θ => ↑(manuscriptComparisonSphereWeight h θ))
          F 0 = 1 → (∀ ξ, (F ξ).im = 0) → Function.Even F →
          ∃ p : FormalMultilinearSeries ℝ E ℂ,
            HasFPowerSeriesAt Z p 0 ∧
            HasFPowerSeriesAt (fun ξ => (Z ξ).re) (Complex.reCLM.compFormalMultilinearSeries p) 0 ∧
            Z 0 = 0 ∧ (∀ ξ, (Z ξ).im = 0) ∧ Function.Even Z ∧
            Continuous Γ ∧ Integrable Γ ω ∧
            ‖manuscriptAmbientTaylorCoefficientVector p (2*r)‖ ≤ C * ∫ θ, Γ θ ∂ω := by
  intro E μ ν σ
  obtain ⟨C,hC,hbound⟩ := manuscript_ambient_taylor_le_weighted_ray_max d (2*r)
  refine ⟨C,hC,?_⟩
  intro K hK hSym hLower hUpper hb f hf hComp hSupp F Θ h Z Zline Γ ω hF0 hFreal hFe
  obtain ⟨p,hp,hpR,hZ0,hZreal,hZe,hRay⟩ :=
    manuscript_actual_ambient_discrepancy_taylor_and_rays K hK hSym hUpper hb
      f hf hComp hSupp hF0 hFreal hFe
  have hH := manuscript_actual_comparison_support_bounds K hK hLower hUpper
  have hΓ : manuscriptAmbientTaylorRayMax p (2*r) h = Γ := by
    funext θ
    change (Finset.range (2*r+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos (2*r))⟩
      (fun n => ‖((n.factorial : ℝ)/(h θ)^n) • p n (fun _ => (θ : E))‖) =
        (Finset.range (2*r+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos (2*r))⟩
          (fun n => ‖iteratedDeriv n (Zline θ) 0‖)
    apply congrArg ((Finset.range (2*r+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos (2*r))⟩)
    funext n
    exact congrArg norm (hRay θ n).symm
  refine ⟨p,hp,hpR,hZ0,hZreal,hZe,?_⟩
  simpa only [hΓ] using hbound p h hH.1 hH.2

end TuranConvex
