module
public import TuranConvex.ManuscriptActualOriginalReferenceSupportDifference
public import TuranConvex.ManuscriptActualPolynomialSupportBodies
public import TuranConvex.ManuscriptActualOriginalSupportPathRelativeWeight
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Set Metric
namespace TuranConvex

/-- Genuine common comparison geometry for the original body path and
a fixed even polynomial reference. Both bodies are the actual compact
convex domains, with their actual support discrepancy O(|s|).
No spectral definition or coefficient assumption enters here. -/
public theorem manuscript_actual_original_reference_comparison_geometry
    {d : ℕ}
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (p : MvPolynomial (Fin (d+1)) ℝ)
    (hpEven : ∀ z : Fin (d+1) → ℝ, MvPolynomial.eval (fun i => -z i) p = MvPolynomial.eval z p) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let L := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val ≤ 1+s*MvPolynomial.eval θ.val.ofLp p}
    let h := fun (X : Set E) (θ : S) => sSup ((fun y => inner ℝ (θ:E) y) '' X)
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    ContinuousOn F₀ S →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ ∈ S, |F s θ-F₀ θ| < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ θ : E, ‖θ‖ = 1 →
      sSup ((fun z : E => inner ℝ z θ) '' K s) = 1+s*F s θ) →
    ∃ Cδ ≥ 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
      IsCompact (K s) ∧ IsCompact (L s) ∧ Convex ℝ (K s) ∧
      (∀ x ∈ K s, -x ∈ K s) ∧ (∀ x ∈ L s, -x ∈ L s) ∧
      closedBall (0:E) (1/2) ⊆ K s ∧ K s ⊆ closedBall 0 2 ∧
      closedBall (0:E) (1/2) ⊆ L s ∧ L s ⊆ closedBall 0 2 ∧
      ∀ θ, |h (K s) θ-h (L s) θ| ≤ Cδ* |s| := by
  intro E S L h hK hFc hconv hSupport
  obtain ⟨aL,haL,hLactual⟩ := manuscript_actual_polynomial_support_bodies (d+1) p hpEven
  have hLs (s : ℝ) (hs : |s| < aL) :
      IsCompact (L s) ∧ (∀ x ∈ L s, -x ∈ L s) ∧
      closedBall (0:E) (1/2) ⊆ L s ∧ L s ⊆ closedBall 0 2 ∧
      (∀ θ : E, ‖θ‖ = 1 → sSup ((fun z : E => inner ℝ z θ) '' L s) =
        1+s*MvPolynomial.eval θ.ofLp p) := by
    obtain ⟨hLc,_,hLsym,_,hLLo,hLHi,hLsup,_,_⟩ := hLactual s hs
    refine ⟨hLc,hLsym,hLLo,hLHi,?_⟩
    intro θ hθ
    let y : S := ⟨θ,mem_sphere_zero_iff_norm.mpr hθ⟩
    exact (hLsup y).2.2
  have hLsupport : ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a → ∀ θ : E, ‖θ‖ = 1 →
      sSup ((fun z : E => inner ℝ z θ) '' L s) = 1+s*MvPolynomial.eval θ.ofLp p :=
    ⟨aL,haL,fun s _ hsmall => (hLs s hsmall).2.2.2.2⟩
  obtain ⟨Cδ,hCδ,aδ,haδ,hδ⟩ :=
    manuscript_actual_original_reference_support_difference K L F F₀ p hFc hconv hSupport hLsupport
  obtain ⟨_,_,aK,haK,hKs⟩ :=
    manuscript_actual_original_support_path_relative_weight K F F₀ hK hFc hconv hSupport
  refine ⟨Cδ,hCδ,min aK (min aL aδ),lt_min haK (lt_min haL haδ),?_⟩
  intro s hs hsmall
  have hsK := hsmall.trans_le (min_le_left _ _)
  have hsR := hsmall.trans_le (min_le_right aK _)
  have hsL := hsR.trans_le (min_le_left _ _)
  have hsδ := hsR.trans_le (min_le_right aL _)
  obtain ⟨hKc,hKsym,hKLo,hKHi,_,_,_,_⟩ := hKs s hs hsK
  obtain ⟨hLc,hLsym,hLLo,hLHi,_⟩ := hLs s hsL
  exact ⟨hKc,hLc,(hK s hs).2.1,hKsym,hLsym,hKLo,hKHi,hLLo,hLHi,hδ s hs hsδ⟩

end TuranConvex
