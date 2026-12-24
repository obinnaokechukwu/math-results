module
public import TuranConvex.ManuscriptActualOriginalC1Shape
public import TuranConvex.ManuscriptActualOriginalC2MaxNormNearGainOfC1Rate

open Set
namespace TuranConvex

/-- The C¹ result's gain component is exactly the original C²
subsequence argument's sole remaining input. -/
public theorem manuscript_actual_original_C1_gain_rate (d:ℕ) :
    ManuscriptActualOriginalC1GainRate d := by
  intro K F F₀ G G₀ hK hTan hDeriv hFc hGc hv hg hSupport hCont ε hε
  obtain ⟨a,ha,hRate⟩ := manuscript_actual_original_C1_shape K F F₀ G G₀
    hK hTan hDeriv hFc hGc hv hg hSupport hCont ε hε
  refine ⟨a,ha,?_⟩
  intro s hs hsmall
  exact ⟨(hRate s hs hsmall).1,(hRate s hs hsmall).2.1⟩

/-- Uniform original intrinsic C² max-norm near-ellipsoid theorem;
the C¹ gain premise is discharged by the actual original C¹ proof. -/
public theorem manuscript_actual_original_C2_max_norm_near_gain
    {d : ℕ} :
    let E := EuclideanSpace ℝ (Fin (d+1))
    ∀ ε > 0, ∃ δ > 0,
      ∀ (K : Set E) (G : E → E)
        (A : ∀ x : E, LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E),
      IsCompact K → Convex ℝ K → (∀ z ∈ K,-z ∈ K) → (interior K).Nonempty →
      let h := fun x : E => sSup ((fun z : E => inner ℝ z x) '' K)
      let Q := fun (x : E) (z : LinearMap.ker ((innerSL ℝ x).toLinearMap)) =>
        A x z-inner ℝ x (A x z) • x
      let R : Set ℝ := {r |
        r=0 ∨
        (∃ x : E, ‖x‖=1 ∧ r=|h x-1|) ∨
        (∃ x : E, ‖x‖=1 ∧ r=‖G x‖) ∨
        (∃ x : E, ‖x‖=1 ∧ ∃ z : LinearMap.ker ((innerSL ℝ x).toLinearMap),
          ‖z‖≤1 ∧ r=‖Q x z‖)}
      let s := sSup R
      BddAbove R → 0 < s → s < δ →
      (∀ x : E, ‖x‖=1 → inner ℝ (G x) x=0) →
      (∀ x : E, ‖x‖=1 → HasFDerivAt
        (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
          h ((v:E)+Real.sqrt (1-‖(v:E)‖^2) • x))
        ((innerSL ℝ (G x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
      (∀ x : E, ‖x‖=1 → HasFDerivAt
        (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
          G ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) (A x) 0) →
      |manuscriptActualBodyGain K| ≤ ε*s^2 := manuscript_actual_original_C2_max_norm_near_gain_of_C1_rate
    (manuscript_actual_original_C1_gain_rate d)

end TuranConvex
