module
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptActualOriginalC1FourierGeometry
import TuranConvex.ManuscriptActualOriginalC1GaugeQuotientFirstOrder
import TuranConvex.ManuscriptActualOriginalSupportPathRelativeWeight
import TuranConvex.UniformNullModulusOfAllFields

open Set Filter Metric
open scoped Topology
namespace TuranConvex

/-- The actual original intrinsic C¹ body path satisfies the radial and
support field data of the genuine angular mixed Fourier cross derivative.
Both fields and both moduli are derived from the same physical K(s). -/
public theorem manuscript_actual_original_C1_cross_path_fields
    (d : ℕ)
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (G₀ : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let R := fun (s : ℝ) (θ : S) => (gauge (K s) (θ:E))⁻¹
    let h := fun (s : ℝ) (θ : S) => sSup ((fun y => inner ℝ (θ:E) y) '' K s)
    let Fᵣ := fun (s : ℝ) (θ : S) => (R s θ-1)/s
    let Fₕ := fun (s : ℝ) (θ : S) => F s θ.val
    let g := fun θ : S => F₀ θ.val
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G s x) x = 0) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    ContinuousOn F₀ S → ContinuousOn G₀ S →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, |F s x-F₀ x| < ε) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, ‖G s x-G₀ x‖ < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) →
    ∃ (B:ℝ) (αᵣ αₕ:ℝ→ℝ), 0≤B ∧
      Tendsto αᵣ (𝓝[≠] (0:ℝ)) (𝓝 0) ∧ Tendsto αₕ (𝓝[≠] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ s : ℝ in (𝓝[≠] (0:ℝ)),
        IsCompact (K s) ∧ Convex ℝ (K s) ∧
        (∀ x ∈ K s, -x ∈ K s) ∧ (interior (K s)).Nonempty ∧
        closedBall (0:E) (1/2) ⊆ K s ∧ K s ⊆ closedBall 0 2 ∧
        (∀ θ, R s θ = 1+s*Fᵣ s θ) ∧ (∀ θ, h s θ = 1+s*Fₕ s θ) ∧
        (∀ θ, |Fᵣ s θ| ≤ B) ∧ (∀ θ, |Fₕ s θ| ≤ B) ∧
        (∀ θ, |Fᵣ s θ-g θ| ≤ αᵣ s) ∧ (∀ θ, |Fₕ s θ-g θ| ≤ αₕ s) ∧ B* |s| ≤ 1/2 := by
  intro E S R h Fᵣ Fₕ g hK htan hF hFc hGc hv hg hSupport
  let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
    rw [mem_sphere,dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
  let _ : Nonempty S := ⟨e⟩
  have hRadial := manuscript_actual_original_C1_gauge_quotient_first_order
    K F F₀ G G₀ hK htan hF hFc hGc hv hg hSupport
  obtain ⟨αᵣ,hαᵣ,hAr⟩ := uniform_null_modulus_of_all_fields Fᵣ g hRadial
  have hSupportMod : ∀ ε>0, ∃ δ>0, ∀ s:ℝ,s≠0→|s|<δ→
      ∀ θ:S, |Fₕ s θ-g θ|≤ε := by
    intro ε hε
    obtain ⟨δ,hδ,hvδ⟩ := hv ε hε
    exact ⟨δ,hδ,fun s hs hsδ θ => (hvδ s hs hsδ θ.val θ.property).le⟩
  obtain ⟨αₕ,hαₕ,hAh⟩ := uniform_null_modulus_of_all_fields Fₕ g hSupportMod
  obtain ⟨_,B,hB,δR,hδR,hR⟩ := manuscript_actual_original_C1_fourier_geometry
    K F F₀ G G₀ hK htan hF hFc hGc hv hg hSupport
  obtain ⟨_,_,δK,hδK,hKb⟩ := manuscript_actual_original_support_path_relative_weight
    K F F₀ hK hFc hv hSupport
  let δ := min δR δK
  have hδ : 0<δ := lt_min hδR hδK
  have hNear₀ : ∀ᶠ s : ℝ in (𝓝 (0:ℝ)), |s|<δ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with s hs
    have hd : dist s 0 < δ := hs
    simpa only [Real.dist_eq,sub_zero] using hd
  have hNear : ∀ᶠ s : ℝ in (𝓝[≠] (0:ℝ)), |s|<δ :=
    eventually_nhdsWithin_of_eventually_nhds hNear₀
  refine ⟨B,αᵣ,αₕ,hB.le,hαᵣ,hαₕ,?_⟩
  filter_upwards [hNear,self_mem_nhdsWithin,hAr,hAh] with s hsmall hs hArs hAhs
  have hsne : s≠0 := hs
  have hsR := hsmall.trans_le (min_le_left δR δK)
  have hsK := hsmall.trans_le (min_le_right δR δK)
  obtain ⟨hc,hcv,hsym,hi⟩ := hK s hsne
  obtain ⟨_,_,hHalf,hTop,_,_,_,_⟩ := hKb s hsne hsK
  obtain ⟨_,hRraw,hBounds,hBsmall⟩ := hR s hsne hsR
  have hReq (θ:S) : R s θ=1+s*Fᵣ s θ := by
    have hh := hRraw θ
    simpa only [ite_eq_right hsne,R,Fᵣ] using hh
  have hFr (θ:S) : |Fᵣ s θ|≤B := by
    have hh := (hBounds θ).1
    simpa only [ite_eq_right hsne,R,Fᵣ] using hh
  have hFh (θ:S) : |Fₕ s θ|≤B := (hBounds θ).2
  have hheq (θ:S) : h s θ=1+s*Fₕ s θ := by
    change sSup ((fun y:E=>inner ℝ (θ:E) y) '' K s)=_
    have he : (fun y:E=>inner ℝ (θ:E) y)=(fun y:E=>inner ℝ y (θ:E)) :=
      funext (fun y=>real_inner_comm _ _)
    rw [he]
    exact hSupport s hsne θ.val (mem_sphere_zero_iff_norm.mp θ.property)
  exact ⟨hc,hcv,hsym,hi,hHalf,hTop,hReq,hheq,hFr,hFh,hArs,hAhs,hBsmall⟩

end TuranConvex
