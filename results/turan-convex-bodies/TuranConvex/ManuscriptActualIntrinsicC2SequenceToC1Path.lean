module
public import TuranConvex.ManuscriptActualIntrinsicC2SupportGradientSubsequence
public import TuranConvex.ManuscriptActualIntrinsicC2FamilyUniformActivation
public import TuranConvex.ManuscriptActualIntrinsicSequenceBodyPath
import TuranConvex.ManuscriptPositiveNullSequenceShrinkingSubsequence
import TuranConvex.ManuscriptShrinkingStrictSequenceInterpolationIndex
import Mathlib.Tactic.Positivity

open Set Metric Filter
open scoped Topology
namespace TuranConvex

/-- The true C² normalized fields along any sequence of convex bodies
approaching the ball admit a subsequence embedded in an actual
two-sided C¹ body path, preserving the original bodies and scales.
The compactness and interpolation are performed before applying
the manuscript's C¹ near-ellipsoid theorem. -/
public theorem manuscript_actual_intrinsic_C2_sequence_to_C1_path
    {d : ℕ}
    (K : ℕ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (u : ℕ → ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (B M H : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hu : ∀ n, 0 < u n) (huLim : Tendsto u atTop (𝓝 0)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    (∀ n, IsCompact (K n) ∧ Convex ℝ (K n) ∧ (K n).Nonempty) →
    (∀ n x, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K n) = 1+u n*F n x) →
    (∀ n x, ‖x‖ = 1 → |F n x| ≤ B) →
    (∀ n x, ‖x‖ = 1 → ‖G n x‖ ≤ M) →
    (∀ n x, F n (-x) = F n x) →
    (∀ n x, ‖x‖ = 1 → inner ℝ (G n x) x = 0) →
    (∀ n x, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F n ((v:E) + Real.sqrt (1-‖(v:E)‖^2) • x))
      ((innerSL ℝ (G n x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    (∀ n x, ‖x‖ = 1 →
      ∃ A : LinearMap.ker ((innerSL ℝ x).toLinearMap) →L[ℝ] E,
        HasFDerivAt
          (fun z : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
            G n ((z:E)+Real.sqrt (1-‖(z:E)‖^2) • x)) A 0 ∧
        ∀ z, ‖A z-inner ℝ x (A z) • x‖ ≤ H*‖z‖) →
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
  intro E S hOrg hSupport hFval hGval hEven hTan hDeriv hHess
  classical
  obtain ⟨hCont,δ,hδ,hBody⟩ := manuscript_actual_intrinsic_C2_family_uniform_activation
    F G B M H hB hM hH hFval hGval hEven hTan hDeriv hHess
  obtain ⟨f₀,g₀,ρ,hρ,hLimit⟩ := manuscript_actual_intrinsic_C2_support_gradient_subsequence
    F G B M H hB hM hH hFval hGval hTan hDeriv hHess
  let v (n : ℕ) := u (ρ n)
  have hvLim : Tendsto v atTop (𝓝 0) := huLim.comp hρ.tendsto_atTop
  obtain ⟨ψ,hψ,hAnti,hBounds⟩ :=
    manuscript_positive_null_sequence_shrinking_subsequence v (fun n => hu (ρ n)) hvLim
  have hUV : Tendsto (fun n => v (ψ n)) atTop (𝓝 0) := hvLim.comp hψ.tendsto_atTop
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hUV δ hδ
  let φ (n : ℕ) := ρ (ψ (n+N))
  have hφ : StrictMono φ := fun a b hab => hρ (hψ (Nat.add_lt_add_right hab _))
  have hSmall (n : ℕ) : |u (φ n)| < δ := by
    have h := hN (n+N) (Nat.le_add_left N n)
    simpa only [Real.dist_eq,sub_zero,v,φ] using h
  have hAnti' : StrictAnti (fun n => u (φ n)) :=
    fun a b hab => hAnti (Nat.add_lt_add_right hab _)
  have hHarm (n : ℕ) : u (φ n) < 1/((n:ℝ)+1) := by
    calc
      _ < 1/(((n+N:ℕ):ℝ)+1) := (hBounds (n+N)).2
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by
        have hncast : (n:ℝ) ≤ ((n+N:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_add_right n N)
        simpa only [add_comm] using (add_le_add_right hncast (1:ℝ)))
  obtain ⟨j,hj,hjLarge⟩ := manuscript_shrinking_strict_sequence_interpolation_index
    (fun n => u (φ n)) (fun n => hu (φ n)) hAnti' hHarm
  let F₀ (x : E) : ℝ := if hx : x ∈ S then f₀ ⟨x,hx⟩ else 0
  let G₀ (x : E) : E := if hx : x ∈ S then g₀ ⟨x,hx⟩ else 0
  have hFc : ContinuousOn F₀ S := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply f₀.continuous.congr
    intro x
    change f₀ x = (if hx : (x:E) ∈ S then f₀ ⟨x.val,hx⟩ else 0)
    have hx : (x:E) ∈ S := x.property
    have hsub : x = (⟨x.val,hx⟩ : S) := Subtype.ext rfl
    have hEq : (if hy : (x:E) ∈ S then f₀ ⟨x.val,hy⟩ else 0) = f₀ ⟨x.val,hx⟩ := by
      rw [dite_eq_left hx]
    exact (congrArg (fun y : S => f₀ y) hsub).trans hEq.symm
  have hGc : ContinuousOn G₀ S := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply g₀.continuous.congr
    intro x
    change g₀ x = (if hx : (x:E) ∈ S then g₀ ⟨x.val,hx⟩ else 0)
    have hx : (x:E) ∈ S := x.property
    have hsub : x = (⟨x.val,hx⟩ : S) := Subtype.ext rfl
    have hEq : (if hy : (x:E) ∈ S then g₀ ⟨x.val,hy⟩ else 0) = g₀ ⟨x.val,hx⟩ := by
      rw [dite_eq_left hx]
    exact (congrArg (fun y : S => g₀ y) hsub).trans hEq.symm
  have hLimits (e : ℝ) (he : 0 < e) :
      ∃ T : ℕ, ∀ n ≥ T, ∀ x ∈ S,
        |F (φ n) x-F₀ x| < e ∧ ‖G (φ n) x-G₀ x‖ < e := by
    obtain ⟨T,hT⟩ := hLimit e he
    refine ⟨T,?_⟩
    intro n hn x hx
    have hidx : T ≤ ψ (n+N) :=
      hn.trans ((Nat.le_add_right n N).trans (hψ.id_le (n+N)))
    have h := hT _ hidx ⟨x,hx⟩
    simpa only [F₀,G₀,dite_eq_left hx,φ] using h
  have hfLim : ∀ e > 0, ∃ T : ℕ, ∀ n ≥ T, ∀ x ∈ S, |F (φ n) x-F₀ x| < e := by
    intro e he
    obtain ⟨T,hT⟩ := hLimits e he
    exact ⟨T,fun n hn x hx => (hT n hn x hx).1⟩
  have hgLim : ∀ e > 0, ∃ T : ℕ, ∀ n ≥ T, ∀ x ∈ S, ‖G (φ n) x-G₀ x‖ < e := by
    intro e he
    obtain ⟨T,hT⟩ := hLimits e he
    exact ⟨T,fun n hn x hx => (hT n hn x hx).2⟩
  obtain ⟨K',F',G',hOriginal,hK',hTan',hDeriv',hF',hG',hSupport',hCont'⟩ :=
    manuscript_actual_intrinsic_sequence_body_path
      (fun n => K (φ n)) (fun n => u (φ n)) (fun n => F (φ n)) (fun n => G (φ n))
      F₀ G₀ j δ hδ hj hjLarge hSmall (fun n => hOrg (φ n))
      (fun n => hSupport (φ n)) (fun n => hTan (φ n)) (fun n => hDeriv (φ n))
      (fun n => hCont (φ n)) hfLim hgLim (fun n => hBody (φ n))
  exact ⟨φ,K',F',G',F₀,G₀,hφ,hOriginal,hFc,hGc,hK',hTan',hDeriv',hF',hG',hSupport',hCont'⟩

end TuranConvex
