module

public import TuranConvex.StripPolynomialApproximation
public import TuranConvex.RegularLevelNormal
import all TuranConvex.RegularLevelNormal
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # The actual oriented Riesz-level witness for the strip polynomial
The actual full sublevel has a unit supporting outward Riesz normal; at
the exact level the true second fundamental form is strictly positive. -/

public section

open Filter
open scoped BigOperators ContDiff RealInnerProductSpace Topology

namespace TuranConvex

/-- The literal 059A polynomial Hessian on an actual diagonal pair, not merely
a second derivative of a separately supplied scalar model. -/
theorem symmetricStripPolynomial_hessian_diagonal {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) (p v : Ambient d) :
    let Φ := symmetricStripPolynomial ell k ε
    let H := iteratedFDeriv ℝ 2 Φ p ![v, v]
    H =
      (∑ i, ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) *
        (ell i p) ^ (2 * k - 2) * (ell i v) ^ 2) + 2 * ε * ‖v‖ ^ 2 ∧
      2 * ε * ‖v‖ ^ 2 ≤ H := by
  let Φ := symmetricStripPolynomial ell k ε
  let H := iteratedFDeriv ℝ 2 Φ p ![v, v]
  change H =
    (∑ i, ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) *
      (ell i p) ^ (2 * k - 2) * (ell i v) ^ 2) + 2 * ε * ‖v‖ ^ 2 ∧
    2 * ε * ‖v‖ ^ 2 ≤ H
  have hSmooth : ContDiff ℝ 2 Φ :=
    (symmetricStripPolynomial_properties ell k hk ε hε).1.of_le (by simp)
  let L : ℝ →L[ℝ] Ambient d := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let F : Ambient d → ℝ := fun x ↦ Φ (p+x)
  have hF : ContDiff ℝ 2 F := hSmooth.comp (contDiff_const.add contDiff_id)
  have hL (t : ℝ) : L t = t • v := rfl
  have hScalar : (fun t : ℝ ↦ Φ (p+t • v)) = F ∘ L := by
    funext t
    rw [Function.comp_apply, hL]
  have hTransfer : iteratedDeriv 2 (fun t : ℝ ↦ Φ (p+t • v)) 0 = H := by
    rw [hScalar, iteratedDeriv_eq_iteratedFDeriv,
      L.iteratedFDeriv_comp_right hF (0 : ℝ) (i := 2) le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDeriv ℝ 2 (fun x : Ambient d ↦ Φ (p+x)) (L 0)
      (fun _ ↦ L 1) = H
    rw [iteratedFDeriv_comp_add_left]
    simp only [hL, zero_smul, add_zero, one_smul]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← hTransfer]
  exact symmetricStripPolynomial_second_directional_derivative ell k hk ε hε p v

/-- The actual level-one normalized gradient is nonzero, unit length, and
supports the actual polynomial sublevel with the outward sign. -/
theorem symmetricStripPolynomial_outward_unit_normal {d M : ℕ}
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) (p : Ambient d)
    (hp : symmetricStripPolynomial ell k ε p = 1) :
    let Φ := symmetricStripPolynomial ell k ε
    levelRieszGradient Φ p ≠ 0 ∧
      ‖levelOutwardUnitNormal Φ p‖ = 1 ∧
      ∀ y : Ambient d, Φ y ≤ 1 →
        inner ℝ (levelOutwardUnitNormal Φ p) (y - p) ≤ 0 := by
  let Φ := symmetricStripPolynomial ell k ε
  change levelRieszGradient Φ p ≠ 0 ∧
    ‖levelOutwardUnitNormal Φ p‖ = 1 ∧
    ∀ y : Ambient d, Φ y ≤ 1 → inner ℝ (levelOutwardUnitNormal Φ p) (y - p) ≤ 0
  have hRiesz (w : Ambient d) :
      inner ℝ (levelRieszGradient Φ p) w = (fderiv ℝ Φ p) w :=
    InnerProductSpace.toDual_symm_apply
  have hrad : 0 < (fderiv ℝ Φ p) p :=
    (symmetricStripPolynomial_radial_derivative ell k hk ε hε p).2 hp
  have hn : levelRieszGradient Φ p ≠ 0 := by
    intro h
    rw [← hRiesz p, h, inner_zero_left] at hrad
    exact (lt_irrefl 0) hrad
  have hnorm := norm_pos_iff.mpr hn
  refine ⟨hn, ?_, ?_⟩
  · rw [levelOutwardUnitNormal, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  · intro y hy
    let Q : Set (Ambient d) := {w | Φ w ≤ 1}
    obtain ⟨hC, hSC, -⟩ := symmetricStripPolynomial_properties ell k hk ε hε
    have hconv : Convex ℝ Q := by
      simpa only [Q, Set.mem_univ, true_and] using
        ((hSC.strictConvexOn (by positivity)).convexOn.convex_le 1)
    have hmax : IsMaxOn Φ Q p := by
      intro w hw
      change Φ w ≤ Φ p
      change Φ w ≤ 1 at hw
      simpa only [show Φ p = 1 from hp] using hw
    have htangent : y-p ∈ posTangentConeAt Q p :=
      sub_mem_posTangentConeAt_of_segment_subset
        (hconv.segment_subset (show p ∈ Q from hp.le) (show y ∈ Q from hy))
    have hdiff := (hC.differentiable (by simp) p).hasFDerivAt
    have hle := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
      hdiff.hasFDerivWithinAt htangent
    rw [levelOutwardUnitNormal, real_inner_smul_left, hRiesz]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnorm.le) hle

/-- The actual polynomial sublevel and its actual frontier have an oriented
Riesz-level witness. This does not state or assume a chart realization. -/
theorem symmetricStripPolynomial_oriented_level_witness {d M : ℕ}
    (K : SymmetricBody d)
    (ell : Fin M → Ambient d →L[ℝ] ℝ) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε)
    (hK : (K.1 : Set (Ambient d)) =
      {w | symmetricStripPolynomial ell k ε w ≤ 1})
    (hFront : frontier (K.1 : Set (Ambient d)) =
      {w | symmetricStripPolynomial ell k ε w = 1}) :
    HasSmoothPositiveCurvatureBoundary K := by
  intro p hp
  let Φ := symmetricStripPolynomial ell k ε
  have hp1 : Φ p = 1 := by
    rw [hFront] at hp
    exact hp
  have hC : ContDiff ℝ ∞ Φ :=
    (symmetricStripPolynomial_properties ell k hk ε hε).1
  obtain ⟨hg, _, hN⟩ :=
    symmetricStripPolynomial_outward_unit_normal ell k hk ε hε p hp1
  refine ⟨Φ, hC, hg, ?_, ?_, ?_, ?_⟩
  · apply Filter.Eventually.of_forall
    intro y
    rw [hK, hp1]
    rfl
  · apply Filter.Eventually.of_forall
    intro y
    rw [hFront, hp1]
    rfl
  · intro y hy
    rw [hK] at hy
    exact hN y hy
  · intro v hv
    have hC₂ : ContDiffAt ℝ 2 Φ p := (hC.of_le (by simp)).contDiffAt
    rw [(levelSecondFundamentalForm_eq_hessian hC₂ hg).2 v v]
    have hv' : (v : Ambient d) ≠ 0 := by
      intro hz
      exact hv (Subtype.ext hz)
    refine div_pos (?_) (norm_pos_iff.mpr hg)
    exact lt_of_lt_of_le (by positivity : 0 < 2 * ε * ‖(v : Ambient d)‖ ^ 2)
      (symmetricStripPolynomial_hessian_diagonal ell k hk ε hε p v).2

end TuranConvex
