module
public import TuranConvex.ManuscriptActualAmbientJWeightedGamma
public import TuranConvex.ManuscriptActualCommonEvenVDirectionalTaylor
import TuranConvex.ManuscriptAmbientTaylorCoefficientCoordinate

open MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace Pointwise ContDiff

namespace TuranConvex

public theorem manuscript_actual_original_weighted_common_even_V (d r : ℕ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    ∃ C : ℝ, 0 ≤ C ∧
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
          let omegaK := σ.withDensity (fun θ => ↑(manuscriptComparisonSphereWeight h θ))
          F 0 = 1 → (∀ ξ, (F ξ).im = 0) → Function.Even F →
          Continuous Γ ∧ Integrable Γ omegaK ∧
          ∃ V : E → ℝ, ContDiff ℝ ∞ V ∧ Function.Even V ∧ HasCompactSupport V ∧
            tsupport V ⊆ ball 0 (1/2) ∧ Integrable V ∧
            MemLp (fun x => (V x : ℂ)) 2 μ ∧ (∫ x, V x) = 0 ∧
            Real.sqrt (∫ x, (V x)^2) ≤ C * ∫ θ, Γ θ ∂omegaK ∧
            ∀ (θ : sphere (0 : E) 1) (n : ℕ), n ≤ 2*r →
              iteratedDeriv n (fun t : ℝ =>
                compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
                  ((t / h θ) • (θ : E))) 0 = iteratedDeriv n (Zline θ) 0 := by
  intro E μ ν σ
  obtain ⟨CJ,hCJ,selectJ⟩ := manuscript_actual_ambient_J_le_weighted_Gamma d r
  obtain ⟨CV,hCV,selectV⟩ := manuscript_actual_common_even_V_matches_scaled_directional_Taylor d (2*r)
  refine ⟨CV * CJ,mul_nonneg hCV hCJ.le,?_⟩
  intro K hK hSym hLower hUpper hb f hf hComp hSupp F Θ h Z Zline Γ omegaK hF0 hFreal hFe
  obtain ⟨p,hp,_hpR,hZ0,hZreal,hZe,hΓ,hΓI,hJ⟩ :=
    selectJ K hK hSym hLower hUpper hb f hf hComp hSupp hF0 hFreal hFe
  let A : ℝ := CJ * ∫ θ, Γ θ ∂omegaK
  have hA : 0 ≤ A := (norm_nonneg _).trans hJ
  have hC (n : ℕ) (hn : n ≤ 2*r) (α : ManuscriptTaylorBox (d+1) (2*r)) :
      ‖manuscriptTaylorHomCoeff (p n) hn α‖ ≤ A :=
    (manuscript_ambient_taylor_coefficient_le_vector_norm p hn α).trans hJ
  obtain ⟨V,hVSmooth,hVEven,hVCompact,hVS,hVI,hV₂,hV0,hVB,hMatch⟩ :=
    selectV Z p hp hZ0 hZreal hZe A hA hC
  refine ⟨hΓ,hΓI,V,hVSmooth,hVEven,hVCompact,hVS,hVI,hV₂,hV0,?_,?_⟩
  · exact hVB.trans_eq (mul_assoc _ _ _).symm
  · intro θ n hn
    exact hMatch (θ : E) (mem_sphere_zero_iff_norm.mp θ.property) (h θ) n hn

end TuranConvex
