module
public import TuranConvex.ManuscriptActualOriginalC2UniformGainOfC1Rate
public import TuranConvex.ManuscriptActualIntrinsicC2MaxNormBounds

open Set
namespace TuranConvex

/-- Uniform original near-ellipsoid gain with the literal intrinsic
C² max-norm convention on the support difference and its true
gradient and covariant Hessian fields. The scale is the actual
supremum, not an auxiliary number chosen by the proof. The sole
outstanding mathematical input is the original C¹ gain theorem. -/
public theorem manuscript_actual_original_C2_max_norm_near_gain_of_C1_rate
    {d : ℕ} (hPath : ManuscriptActualOriginalC1GainRate d) :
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
  intro E ε hε
  obtain ⟨δ,hδ,hRate⟩ := manuscript_actual_original_C2_uniform_gain_of_C1_rate hPath ε hε
  refine ⟨δ,hδ,?_⟩
  intro K G A hK hConv hSym hInt h Q R s hB hs hsδ hTan hDeriv hHess
  obtain ⟨_,hVal,hGrad,hHessBound⟩ :=
    manuscript_actual_intrinsic_C2_max_norm_bounds K G A hB
  let X : ManuscriptActualC2SupportData d :=
    ⟨K,G,s,hs,hK,hConv,hSym,hInt,hVal,hGrad,hTan,hDeriv,
      fun x hx => ⟨A x,hHess x hx,hHessBound x hx⟩⟩
  exact hRate X hsδ

end TuranConvex
