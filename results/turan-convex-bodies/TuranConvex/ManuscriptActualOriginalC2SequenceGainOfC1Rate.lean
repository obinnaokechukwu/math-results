module
public import TuranConvex.ManuscriptActualOriginalC2SequenceToC1Path
public import TuranConvex.ManuscriptActualComplexAndRealTuranMasses

open Set Metric MeasureTheory Filter
open scoped Topology
namespace TuranConvex

/-- The original intrinsic C² scale is bounded by the maximum of the
actual zeroth, first and covariant second derivative fields. A user
may take s to be that C² norm itself; allowing any such positive upper
bound is stronger and preserves the usual equivalent norm choices. -/
public structure ManuscriptActualC2SupportData (d : ℕ) where
  body : Set (EuclideanSpace ℝ (Fin (d+1)))
  gradient : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))
  scale : ℝ
  scale_pos : 0 < scale
  compact : IsCompact body
  convex : Convex ℝ body
  symmetric : ∀ z ∈ body, -z ∈ body
  interior_nonempty : (interior body).Nonempty
  value_bound : ∀ x : EuclideanSpace ℝ (Fin (d+1)), ‖x‖=1 →
    |sSup ((fun z => inner ℝ z x) '' body)-1| ≤ scale
  gradient_bound : ∀ x, ‖x‖=1 → ‖gradient x‖ ≤ scale
  tangent : ∀ x, ‖x‖=1 → inner ℝ (gradient x) x=0
  support_derivative : ∀ x, ‖x‖=1 → HasFDerivAt
    (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
      sSup ((fun z : EuclideanSpace ℝ (Fin (d+1)) =>
        inner ℝ z ((v:EuclideanSpace ℝ (Fin (d+1)))+
          Real.sqrt (1-‖(v:EuclideanSpace ℝ (Fin (d+1)))‖^2) • x)) '' body))
    ((innerSL ℝ (gradient x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0
  covariant_hessian_bound : ∀ x, ‖x‖=1 →
    ∃ A : LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] EuclideanSpace ℝ (Fin (d+1)),
      HasFDerivAt
        (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
          gradient ((v:EuclideanSpace ℝ (Fin (d+1)))+
            Real.sqrt (1-‖(v:EuclideanSpace ℝ (Fin (d+1)))‖^2) • x)) A 0 ∧
      ∀ z, ‖A z-inner ℝ x (A z) • x‖ ≤ scale*‖z‖

@[expose] public noncomputable def manuscriptActualBodyGain {d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin (d+1)))) : ℝ :=
  manuscriptComplexTuranValue K /
    (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K-1

/-- Exact actual C¹ gain rate interface, namely the first conclusion
of the original manuscript path theorem. It will be discharged by
that theorem, not treated as a mathematical axiom. -/
@[expose] public def ManuscriptActualOriginalC1GainRate (d : ℕ) : Prop :=
  let E := EuclideanSpace ℝ (Fin (d+1))
  let S := sphere (0:E) 1
  ∀ (K : ℝ → Set E) (F : ℝ → E → ℝ) (F₀ : E → ℝ) (G : ℝ → E → E) (G₀ : E → E),
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖=1 → inner ℝ (G s x) x=0) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖=1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v:E)+Real.sqrt (1-‖(v:E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    ContinuousOn F₀ S → ContinuousOn G₀ S →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, |F s x-F₀ x| < ε) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, ‖G s x-G₀ x‖ < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖=1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) →
    (∀ s : ℝ, s ≠ 0 → ContinuousOn (G s) S) →
    ∀ ε > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
      0 ≤ manuscriptActualBodyGain (K s) ∧ manuscriptActualBodyGain (K s) ≤ ε*s^2

/-- Every sequence of the original C² support bodies, at genuine
positive scales tending to zero, has a subsequence with the C¹ gain
rate at its original scale. The sole outstanding input here is the
actual C¹ theorem, not a presumed sequential C² rate. -/
public theorem manuscript_actual_original_C2_sequence_gain_of_C1_rate
    {d : ℕ} (hPath : ManuscriptActualOriginalC1GainRate d)
    (X : ℕ → ManuscriptActualC2SupportData d)
    (hLim : Tendsto (fun n => (X n).scale) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        |manuscriptActualBodyGain (X (φ n)).body| ≤ ε*((X (φ n)).scale)^2 := by
  obtain ⟨φ,K,F,G,F₀,G₀,hφ,hOriginal,hFc,hGc,hK,hTan,hDeriv,hF,hG,hSupport,hCont⟩ :=
    manuscript_actual_original_C2_sequence_to_C1_path
      (fun n => (X n).body) (fun n => (X n).scale) (fun n => (X n).gradient)
      (fun n => (X n).scale_pos) hLim
      (fun n => ⟨(X n).compact,(X n).convex,(X n).symmetric,(X n).interior_nonempty⟩)
      (fun n => (X n).value_bound) (fun n => (X n).gradient_bound)
      (fun n => (X n).tangent) (fun n => (X n).support_derivative)
      (fun n => (X n).covariant_hessian_bound)
  have hLim' : Tendsto (fun n => (X (φ n)).scale) atTop (𝓝 0) :=
    hLim.comp hφ.tendsto_atTop
  refine ⟨φ,hφ,?_⟩
  intro ε hε
  obtain ⟨a,ha,hRate⟩ := hPath K F F₀ G G₀ hK hTan hDeriv hFc hGc hF hG hSupport hCont ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hLim' a ha
  refine ⟨N,?_⟩
  intro n hn
  have hs : |(X (φ n)).scale| < a := by
    simpa only [Real.dist_eq,sub_zero] using hN n hn
  obtain ⟨h0,hBound⟩ := hRate _ (X (φ n)).scale_pos.ne' hs
  rw [hOriginal n] at h0 hBound
  rw [abs_of_nonneg h0]
  exact hBound

end TuranConvex
