module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import TuranConvex.CompareShapeVariationActualPhysicalFieldPowerBundle
import TuranConvex.CompareShapeVariationActualInverseSupportPowerFamily
import TuranConvex.ManuscriptActualOriginalGeometryPathVariation

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- Line 1009, directly from the original actual symmetric-body C¹
path representation and its intrinsic gradient. Radial and reciprocal
Taylor errors, measurable fields, uniform bounds, and final o(s²)
modulus are derived, not supplied to the headline. -/
public theorem manuscript_actual_original_C1_geometry_variation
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
    let H := fun (s : ℝ) (θ : sphere (0:E) 1) => sSup ((fun z : E => inner ℝ z (θ:E)) '' K s)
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
      |b/μ.real (K s)-(∫ θ,(H s θ ^ (d+1))⁻¹ ∂σ) -
        s^2*(D/2*(∫ θ : sphere (0:E) 1, ‖G₀ (θ:E)‖^2 ∂σ)
          -D^2*((∫ θ : sphere (0:E) 1, (F₀ (θ:E))^2 ∂σ)
            -(∫ θ : sphere (0:E) 1, F₀ (θ:E) ∂σ)^2))| ≤ ε*s^2 := by
  intro E μ σ b D H hK htan hF hF₀ hG₀ hvconv hgconv hSupport hGcontinuous
  let T := sphere (0:E) 1
  let Fs (s : ℝ) (θ : T) := F s (θ:E)
  let Gs (s : ℝ) (θ : T) := G s (θ:E)
  let F0 (θ : T) := F₀ (θ:E)
  let G0 (θ : T) := G₀ (θ:E)
  let U (s : ℝ) (θ : T) := H s θ-1
  let g (s : ℝ) (θ : T) := s • Gs s θ
  have hnorm (θ : T) : ‖(θ:E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hsup (s : ℝ) (hs : s ≠ 0) (θ : T) : H s θ = 1+s*Fs s θ :=
    hSupport s hs (θ:E) (hnorm θ)
  have hUeq (s : ℝ) (hs : s ≠ 0) (θ : T) : U s θ = s*Fs s θ := by
    change H s θ-1 = _
    rw [hsup s hs θ]
    ring
  have hF0c : Continuous F0 := continuousOn_iff_continuous_domRestrict.mp hF₀
  have hG0c : Continuous G0 := continuousOn_iff_continuous_domRestrict.mp hG₀
  have : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  obtain ⟨B₀,hB₀⟩ := (isCompact_range hF0c.norm).bddAbove
  obtain ⟨M₀,hM₀⟩ := (isCompact_range hG0c.norm).bddAbove
  let B := max B₀ 0+1
  let M := max M₀ 0+1
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) zero_le_one
  have hM : 0 ≤ M := add_nonneg (le_max_right _ _) zero_le_one
  have hF0b (θ : T) : |F0 θ| ≤ B := by
    have hb : ‖F0 θ‖ ≤ B₀ := hB₀ ⟨θ,rfl⟩
    rw [Real.norm_eq_abs] at hb
    exact hb.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hG0b (θ : T) : ‖G0 θ‖ ≤ M := by
    have hm : ‖G0 θ‖ ≤ M₀ := hM₀ ⟨θ,rfl⟩
    exact hm.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨δF,hδF,hFclose⟩ := hvconv 1 zero_lt_one
  obtain ⟨δG,hδG,hGclose⟩ := hgconv 1 zero_lt_one
  have hPhysical := compareShapeVariation_actualPhysicalFieldPowerBundle K F F₀ G G₀
    hK htan hF hF₀ hG₀ hvconv hgconv hSupport hGcontinuous
  have hInverse := compareShapeVariation_actualInverseSupportPowerFamily K F F₀
    hF₀ hvconv hSupport
  obtain ⟨δP,hδP,hP1⟩ := hPhysical 1 zero_lt_one
  let δ₀ := min δF (min δG δP)
  have hδ₀ : 0 < δ₀ := lt_min hδF (lt_min hδG hδP)
  have hNear : ∀ s : ℝ, s ≠ 0 → |s| < δ₀ →
      Measurable (Fs s) ∧ Measurable (Gs s) ∧
      (∀ θ, |Fs s θ| ≤ B) ∧ (∀ θ, ‖Gs s θ‖ ≤ M) := by
    intro s hs hsmall
    have hsf : |s| < δF := hsmall.trans_le (min_le_left _ _)
    have hsr : |s| < min δG δP := hsmall.trans_le (min_le_right _ _)
    have hsg : |s| < δG := hsr.trans_le (min_le_left _ _)
    have hsp : |s| < δP := hsr.trans_le (min_le_right _ _)
    obtain ⟨_,hUc,hgc,_,_⟩ := hP1 s hs hsp
    have hFsEq : Fs s = fun θ => s⁻¹ * U s θ := by
      funext θ
      rw [hUeq s hs θ,←mul_assoc,inv_mul_cancel₀ hs,one_mul]
    have hGsEq : Gs s = fun θ => s⁻¹ • g s θ := by
      funext θ
      change Gs s θ = s⁻¹ • (s • Gs s θ)
      rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
    refine ⟨?_,?_,?_,?_⟩
    · rw [hFsEq]
      exact measurable_const.mul hUc.measurable
    · rw [hGsEq]
      exact hgc.measurable.const_smul (s⁻¹:ℝ)
    · intro θ
      have hb : |F0 θ| ≤ B₀ := by
        simpa only [Real.norm_eq_abs] using hB₀ ⟨θ,rfl⟩
      have ht : |Fs s θ-F0 θ| < 1 := hFclose s hs hsf (θ:E) θ.property
      calc
        _ = |(Fs s θ-F0 θ)+F0 θ| := by rw [sub_add_cancel]
        _ ≤ |Fs s θ-F0 θ|+|F0 θ| := abs_add_le _ _
        _ ≤ 1+B₀ := add_le_add ht.le hb
        _ ≤ B := by
          change 1+B₀ ≤ max B₀ 0+1
          rw [add_comm 1 B₀]
          exact add_le_add (le_max_left _ _) le_rfl
    · intro θ
      have hm : ‖G0 θ‖ ≤ M₀ := hM₀ ⟨θ,rfl⟩
      have ht : ‖Gs s θ-G0 θ‖ < 1 := hGclose s hs hsg (θ:E) θ.property
      calc
        _ = ‖(Gs s θ-G0 θ)+G0 θ‖ := by rw [sub_add_cancel]
        _ ≤ ‖Gs s θ-G0 θ‖+‖G0 θ‖ := norm_add_le _ _
        _ ≤ 1+M₀ := add_le_add ht.le hm
        _ ≤ M := by
          change 1+M₀ ≤ max M₀ 0+1
          rw [add_comm 1 M₀]
          exact add_le_add (le_max_left _ _) le_rfl
  have hFc : ∀ η > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ, |Fs s θ-F0 θ| < η := by
    intro η hη
    obtain ⟨δ,hδ,hc⟩ := hvconv η hη
    exact ⟨δ,hδ,fun s hs hsmall θ => hc s hs hsmall (θ:E) θ.property⟩
  have hGc : ∀ η > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ, ‖Gs s θ-G0 θ‖ < η := by
    intro η hη
    obtain ⟨δ,hδ,hc⟩ := hgconv η hη
    exact ⟨δ,hδ,fun s hs hsmall θ => hc s hs hsmall (θ:E) θ.property⟩
  have hBody : ∀ e > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ : T, ∃ ρ : ℝ,
        (∀ r : ℝ, 0 ≤ r → (r • (θ:E) ∈ K s ↔ r ≤ ρ)) ∧
        |ρ^(d+1)-(1+D*U s θ+(D*(D-1)/2)*(U s θ)^2-(D/2)*‖s • Gs s θ‖^2)| ≤ e*s^2 := by
    intro e he
    obtain ⟨δ,hδ,hP⟩ := hPhysical e he
    refine ⟨δ,hδ,?_⟩
    intro s hs hsmall
    obtain ⟨_,_,_,_,hh⟩ := hP s hs hsmall
    simpa only [finrank_euclideanSpace_fin] using hh
  have hPol : ∀ e > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ θ : T,
        |(H s θ ^ (d+1))⁻¹-(1-D*U s θ+(D*(D+1)/2)*(U s θ)^2)| ≤ e*s^2 := by
    intro e he
    obtain ⟨δ,hδ,hP⟩ := hInverse e he
    refine ⟨δ,hδ,?_⟩
    intro s hs hsmall θ
    simpa only [finrank_euclideanSpace_fin] using (hP s hs hsmall θ).2
  exact manuscript_actual_original_geometry_path_variation K Fs Gs F0 G0
    B M δ₀ hB hM hδ₀ hF0c.measurable hG0c.measurable hF0b hG0b hK hNear hFc hGc
    hsup hBody hPol

end TuranConvex
