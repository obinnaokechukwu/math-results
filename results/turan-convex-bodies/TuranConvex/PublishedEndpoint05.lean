module
public import TuranConvex.PublishedStatementSurface
public import TuranConvex.ManuscriptActualOriginalC2MaxNormNearGain
import all TuranConvex.ManuscriptActualComplexAndRealTuranMasses
import all TuranConvex.ManuscriptActualOriginalC2SequenceGainOfC1Rate
import all TuranConvex.ManuscriptComplexPDRealPart

public section

namespace TuranPublished
open Set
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
      |manuscriptActualBodyGain K| ≤ ε*s^2 := by
  exact TuranConvex.manuscript_actual_original_C2_max_norm_near_gain (d := d)
end TuranPublished
