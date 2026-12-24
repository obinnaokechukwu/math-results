module
public import TuranConvex.ManuscriptActualIntrinsicC2SupportNormalization
public import TuranConvex.ManuscriptActualIntrinsicC2SequenceToC1Path

open Set Metric Filter
open scoped Topology
namespace TuranConvex

/-- Embed a subsequence of genuine original C² support bodies, at
their actual positive C² scales approaching zero, into an original
two-sided C¹ body path. The normalized fields are derived directly
from each body's literal support and intrinsic gradient/Hessian. -/
public theorem manuscript_actual_original_C2_sequence_to_C1_path
    {d : ℕ}
    (K : ℕ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (u : ℕ → ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (hu : ∀ n, 0 < u n) (huLim : Tendsto u atTop (𝓝 0)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let h := fun (n : ℕ) (x : E) => sSup ((fun z : E => inner ℝ z x) '' K n)
    (∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧
      (∀ z ∈ K n, -z ∈ K n) ∧ (interior (K n)).Nonempty) →
    (∀ n x, ‖x‖ = 1 → |h n x-1| ≤ u n) →
    (∀ n x, ‖x‖ = 1 → ‖G n x‖ ≤ u n) →
    (∀ n x, ‖x‖ = 1 → inner ℝ (G n x) x = 0) →
    (∀ n x, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        h n ((v:E) + Real.sqrt (1-‖(v:E)‖^2) • x))
      ((innerSL ℝ (G n x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    (∀ n x, ‖x‖ = 1 →
      ∃ A : LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E,
        HasFDerivAt
          (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
            G n ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) A 0 ∧
        ∀ z, ‖A z-inner ℝ x (A z) • x‖ ≤ u n*‖z‖) →
    ∃ (φ : ℕ → ℕ) (K' : ℝ → Set E) (F' : ℝ → E → ℝ) (G' : ℝ → E → E)
      (F₀ : E → ℝ) (G₀ : E → E),
      StrictMono φ ∧
      (∀ n, K' (u (φ n)) = K (φ n)) ∧
      ContinuousOn F₀ S ∧ ContinuousOn G₀ S ∧
      (∀ s : ℝ, s ≠ 0 → IsCompact (K' s) ∧ Convex ℝ (K' s) ∧
        (∀ z ∈ K' s, -z ∈ K' s) ∧ (interior (K' s)).Nonempty) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G' s x) x = 0) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
        (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
          F' s ((v:E) + Real.sqrt (1-‖(v:E)‖^2) • x))
        ((innerSL ℝ (G' s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) ∧
      (∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        ∀ x ∈ S, |F' s x-F₀ x| < e) ∧
      (∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        ∀ x ∈ S, ‖G' s x-G₀ x‖ < e) ∧
      (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
        sSup ((fun z : E => inner ℝ z x) '' K' s) = 1+s*F' s x) ∧
      (∀ s : ℝ, s ≠ 0 → ContinuousOn (G' s) S) := by
  intro E S h hK hVal hG hTan hDeriv hHess
  let F' (n : ℕ) (x : E) := (u n)⁻¹*(h n x-1)
  let G' (n : ℕ) (x : E) := (u n)⁻¹ • G n x
  have hNorm (n : ℕ) := manuscript_actual_intrinsic_C2_support_normalization
    (K n) (hK n).2.2.1 (G n) (u n) (hu n) (hVal n) (hG n) (hTan n)
    (hDeriv n) (hHess n)
  exact manuscript_actual_intrinsic_C2_sequence_to_C1_path K u F' G'
    1 1 1 zero_le_one zero_le_one zero_le_one hu huLim
    (fun n => ⟨(hK n).1,(hK n).2.1,(hK n).2.2.2.mono interior_subset⟩)
    (fun n x _ => (hNorm n).1 x)
    (fun n => (hNorm n).2.1)
    (fun n => (hNorm n).2.2.1)
    (fun n => (hNorm n).2.2.2.1)
    (fun n => (hNorm n).2.2.2.2.1)
    (fun n => (hNorm n).2.2.2.2.2.1)
    (fun n => (hNorm n).2.2.2.2.2.2)

end TuranConvex
