module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalC1GeometryVariation
import TuranConvex.ManuscriptActualOriginalSupportPathRelativeWeight
import TuranConvex.ManuscriptActualIndicatorRelativeEnergyTransfer
import TuranConvex.ManuscriptActualRelativeWeightAsymptoticTransfer

open MeasureTheory Set Metric
open scoped ComplexConjugate ENNReal

namespace TuranConvex

/-- Original manuscript §6 p=0 actual C¹ path variation in the
unweighted angular squared profile norm. Geometry line1009 and
actual weighted identity lines994–997 are joined by the literal
relative density transfer line998. No unweighted integrability or
rate is assumed. -/
public theorem manuscript_actual_original_C1_indicator_energy_variation
    {d : ℕ}
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (G₀ : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let b := μ.real (closedBall (0:E) 1)
    let D : ℝ := (d+1:ℕ)
    let _H := fun (s : ℝ) (θ : sphere (0:E) 1) => sSup ((fun z : E => inner ℝ z (θ:E)) '' K s)
    let S := sphere (0:E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun (s : ℝ) (θ : S) => sSup ((fun y : E => inner ℝ (θ:E) y) '' K s)
    let Θ := fun s : ℝ => compareShapeVariation_manuscriptLiteralFourier
      ((K s).indicator (fun _ : E => (↑((μ.real (K s))⁻¹) : ℂ)))
    let ψ := fun (s : ℝ) (θ : S) (t : ℝ) => Θ s ((t/h s θ) • (θ:E))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        ((closedBall (0:E) 1).indicator (fun _ => (1:ℂ))) (t • (e:E))
    let κ := b * ((2*Real.pi)^(d+1))⁻¹
    let A := fun (s : ℝ) (θ : S) => κ * ∫ ξ : E, ‖ψ s θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ
    let _W := fun s : ℝ => b/μ.real (K s)-(∫ θ:S,(h s θ ^ (d+1))⁻¹ ∂σ)
    let U := fun s : ℝ => ∫ θ:S,A s θ ∂σ
    let Q₀ := D/2*(∫ θ:S, ‖G₀ (θ:E)‖^2 ∂σ)
      -D^2*((∫ θ:S,(F₀ (θ:E))^2 ∂σ)-(∫ θ:S,F₀ (θ:E) ∂σ)^2)
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G s x) x = 0) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    ContinuousOn F₀ (sphere (0:E) 1) →
    ContinuousOn G₀ (sphere (0:E) 1) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ sphere (0:E) 1, |F s x-F₀ x| < ε) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ sphere (0:E) 1, ‖G s x-G₀ x‖ < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) →
    (∀ s : ℝ, s ≠ 0 → ContinuousOn (G s) (sphere (0:E) 1)) →
    ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      Integrable (A s) σ ∧ |U s-s^2*Q₀| ≤ ε*s^2 := by
  intro E μ σ b D H S e h Θ ψ Φ κ A W U Q₀ hK htan hF hF₀ hG₀ hvconv hgconv hSupport hGcontinuous
  have hEq (s : ℝ) : H s = h s := by
    funext θ
    change sSup ((fun z : E => inner ℝ z (θ:E)) '' K s) =
      sSup ((fun z : E => inner ℝ (θ:E) z) '' K s)
    simp only [real_inner_comm (θ:E)]
  have hVar := manuscript_actual_original_C1_geometry_variation K F F₀ G G₀
    hK htan hF hF₀ hG₀ hvconv hgconv hSupport hGcontinuous
  have hW : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      |W s-s^2*Q₀| ≤ ε*s^2 := by
    intro ε hε
    obtain ⟨δ,hδ,hv⟩ := hVar ε hε
    refine ⟨δ,hδ,?_⟩
    intro s hs hsmall
    have hh := hv s hs hsmall
    change |b/μ.real (K s)-(∫ θ:S,(H s θ ^ (d+1))⁻¹ ∂σ)-s^2*Q₀| ≤ ε*s^2 at hh
    rw [hEq s] at hh
    exact hh
  obtain ⟨C,hC,δS,hδS,hS⟩ := manuscript_actual_original_support_path_relative_weight
    K F F₀ hK hF₀ hvconv hSupport
  have hTransfer : ∃ δ₀ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ₀ →
      U s ≤ 2*W s ∧ |W s-U s| ≤ C * |s| * U s := by
    refine ⟨δS,hδS,?_⟩
    intro s hs hsmall
    obtain ⟨hKs,hsym,hHalf,hTop,_,_,hRel,hsmallw⟩ := hS s hs hsmall
    obtain ⟨_,hc,_,hint⟩ := hK s hs
    have hClose (θ : S) : |(h s θ ^ (d+1))⁻¹-1| ≤ C * |s| := by
      simpa only [finrank_euclideanSpace_fin] using hRel θ
    have hT := manuscript_actual_indicator_relative_energy_transfer (K s)
      hKs hc hsym hint hHalf hTop (C * |s|) hsmallw hClose
    exact ⟨hT.2.2.2.1,hT.2.2.2.2⟩
  have hFinal := manuscript_actual_relative_weight_asymptotic_transfer W U Q₀ C hC hW hTransfer
  intro ε hε
  obtain ⟨δA,hδA,hA⟩ := hFinal ε hε
  refine ⟨min δA δS,lt_min hδA hδS,?_⟩
  intro s hs hsmall
  have hsA := hsmall.trans_le (min_le_left _ _)
  have hsS := hsmall.trans_le (min_le_right _ _)
  obtain ⟨hKs,hsym,hHalf,hTop,_,_,hRel,hsmallw⟩ := hS s hs hsS
  obtain ⟨_,hc,_,hint⟩ := hK s hs
  have hClose (θ : S) : |(h s θ ^ (d+1))⁻¹-1| ≤ C * |s| := by
    simpa only [finrank_euclideanSpace_fin] using hRel θ
  have hT := manuscript_actual_indicator_relative_energy_transfer (K s)
    hKs hc hsym hint hHalf hTop (C * |s|) hsmallw hClose
  exact ⟨hT.2.1,hA s hs hsA⟩

end TuranConvex
