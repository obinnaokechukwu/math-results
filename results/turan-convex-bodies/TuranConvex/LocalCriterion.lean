module
public import TuranConvex.GlobalSign
import TuranConvex.BodyAutocorrelation
import TuranConvex.CorrectionClearance
import TuranConvex.RealCorrection
import all TuranConvex.Interface
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

public section
open Filter MeasureTheory
open scoped ComplexOrder Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- Proposition (Local asymptotic criterion) for actual planar symmetric convex bodies. -/
theorem planar_local_asymptotic_criterion {n : ℕ} (K : SymmetricBody 2)
    (p : Fin n → Ambient 2) (a η : Fin n → ℝ) (i₀ i₁ : Fin n) (hne : i₀ ≠ i₁)
    (_hp : ∀ j, p j ∈ frontier (K.1 : Set (Ambient 2))) (ha : ∀ j, a j ≠ 0)
    (hsep : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j)
    (hmix : ∀ i j, i ≠ j →
      p i + p j ∈ interior ((2 : ℝ) • (K.1 : Set (Ambient 2))) ∧
      p i - p j ∈ interior ((2 : ℝ) • (K.1 : Set (Ambient 2))))
    (hshort : p i₀ - p i₁ ∈ interior (K.1 : Set (Ambient 2)))
    (e : Ambient 2) (he : ‖e‖ = 1) (α : ℝ) (hα : 0 < α)
    (hmodel : BoundedWindowModel (K.1 : Set (Ambient 2)) p a η e α) :
    (volume (K.1 : Set (Ambient 2))).toReal <
      turanConstant ((2 : ℝ) • (K.1 : Set (Ambient 2))) := by
  let S := (K.1 : Set (Ambient 2))
  let U := (2 : ℝ) • S
  let V := (volume S).toReal
  let A := bodyAutocorrelation S
  let Q := determinantMinorant p a η i₀ i₁
  obtain ⟨q, hqSupp, hqzero, hqpos, hqexp⟩ :=
    determinantMinorant_finite_spectrum K p a η i₀ i₁ hne (ha i₀) (ha i₁) hsep hmix hshort
  have hqreal : q 0 = ((q 0).re : ℂ) := by
    nth_rw 1 [hqzero]
    simp only [hqzero, Complex.ofReal_re]
  have hqne : q 0 ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hqpos
    exact (lt_irrefl 0) hqpos
  have hzero : (0 : Ambient 2) ∈ interior U := hqSupp (Finsupp.mem_support_iff.mpr hqne)
  obtain ⟨h, hh, _, hclear⟩ :=
    exists_planarCorrection_clearance (interior U) isOpen_interior hzero q hqSupp 1 (by norm_num)
  obtain ⟨δ, hδ, hδq⟩ := exists_planarCorrection_delta h hh q hqpos
  let D := splineWindowPlane h 0 * ((q 0).re - δ * (1 + 3 * 2 / (4 * h ^ 2)))
  have hD : 0 < D :=
    (planarShiftedCorrection_at_zero (interior U) h δ hh 0 q hclear hqreal hδq).1
  obtain ⟨hAc, hAi, hAs⟩ := bodyAutocorrelation_regular K
  obtain ⟨hV, hA0, hAm, hAF⟩ := bodyAutocorrelation_identities K
  change 0 < V at hV
  change A 0 = (V : ℂ) at hA0
  change (∫ x, A x) = ((V ^ 2 : ℝ) : ℂ) at hAm
  have hAhat (ξ : Ambient 2) :
      angularFourier A ξ = ((‖angularFourier (bodyIndicator S) ξ‖ ^ 2 : ℝ) : ℂ) := hAF ξ
  have hbodyReal : (fun x ↦ star (bodyIndicator S x)) = bodyIndicator S := by
    classical
    funext x
    by_cases hx : x ∈ S <;> simp [bodyIndicator, hx]
  have hAsym (ξ : Ambient 2) : angularFourier A ξ = star (angularFourier A (-ξ)) := by
    have hF := angularFourier_star (bodyIndicator S) ξ
    rw [hbodyReal] at hF
    rw [hAhat ξ, hAhat (-ξ), hF]
    simp
  let W : Ambient 2 → ℝ := fun u ↦ Real.sinc (h * u 0) ^ 4 * Real.sinc (h * u 1) ^ 4
  have hW (u : Ambient 2) : 0 ≤ W u ∧ W u ≤ 1 := by
    have hb := splineWindowPlane_angularFourier_bounds h hh u
    rw [splineWindowPlane_angularFourier h hh] at hb
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  have hsign :=
    corrected_indicator_spectrum_nonneg S p a η i₀ i₁ hne e α δ hα hδ W hW hmodel
  let M := (∑ i, |a i|)^2 + min (a i₀ ^ 2) (a i₁ ^ 2) / 2
  let R := max (1 : ℝ) (M / δ)
  have hR : 1 ≤ R := le_max_left _ _
  have hRM : M / δ ≤ R := le_max_right _ _
  have hτ : Tendsto (fun L : ℝ ↦ L ^ (-2 * α)) atTop (𝓝 0) := by
    simpa only [neg_mul] using
      (tendsto_rpow_neg_atTop (y := 2 * α) (by positivity))
  have hsmall : ∀ᶠ L : ℝ in atTop, L ^ (-2 * α) < V / D :=
    hτ.eventually (Iio_mem_nhds (div_pos hV hD))
  obtain ⟨L, hLR, hτD, hpos⟩ := ((eventually_gt_atTop R).and (hsmall.and hsign)).exists
  have hL : 0 < L := by linarith
  let τ := L ^ (-2 * α)
  have hτpos : 0 < τ := Real.rpow_pos_of_pos hL _
  have hdenom : 0 < V - τ * D := sub_pos.mpr ((lt_div_iff₀ hD).mp hτD)
  let ω := L • e
  let g := planarShiftedCorrection h δ ω q
  have hG (ξ : Ambient 2) :
      angularFourier g ξ =
        ((W (ξ - ω) * (δ * (1 + ‖ξ - ω‖ ^ 2) - Q ξ) : ℝ) : ℂ) := by
    change angularFourier (planarShiftedCorrection h δ ω q) ξ = _
    rw [planarShiftedCorrection_angularFourier h δ hh]
    have hqe : (Q ξ : ℂ) = planarCorrectionMinorant q ξ := hqexp ξ
    change ((W (ξ - ω) : ℝ) : ℂ) *
      ((((δ * (1 + ‖ξ - ω‖^2) : ℝ)) : ℂ) - planarCorrectionMinorant q ξ) = _
    rw [← hqe, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  have hpos' (ξ : Ambient 2) : (0 : ℂ) ≤ angularFourier A ξ + (τ : ℂ) * angularFourier g ξ := by
    rw [hAhat, hG, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact Complex.zero_le_real.mpr (by simpa only [τ, ω, Q, mul_assoc] using hpos ξ)
  have hgm : 0 ≤ (∫ x, g x).re := by
    have hnorm : ‖(0 : Ambient 2) - ω‖ = L := by
      simp [ω, norm_smul, Real.norm_eq_abs, abs_of_pos hL, he]
    have hM : Q 0 ≤ M :=
      (le_abs_self _).trans (determinantModel_minorant_abs_le p a η i₀ i₁ 0).2
    have hδL : M ≤ δ * L := by
      have h' := (div_le_iff₀ hδ).mp hRM
      have h'' := mul_le_mul_of_nonneg_left hLR.le hδ.le
      linarith
    have hLL : L ≤ 1 + L^2 := by nlinarith [sq_nonneg (L - 1)]
    have hc : 0 ≤ δ * (1 + ‖(0 : Ambient 2) - ω‖ ^ 2) - Q 0 := by
      rw [hnorm]
      exact sub_nonneg.mpr (hM.trans (hδL.trans (mul_le_mul_of_nonneg_left hLL hδ.le)))
    have hgF : (0 : ℂ) ≤ angularFourier g 0 := by
      rw [hG]
      exact Complex.zero_le_real.mpr (mul_nonneg (hW _).1 hc)
    exact (Complex.nonneg_iff.mp (by simpa [angularFourier] using hgF)).1
  have hgs : tsupport g ⊆ U :=
    (planarShiftedCorrection_tsupport_subset (interior U) h δ hh ω q hclear).trans interior_subset
  obtain ⟨hgc, hgi⟩ := planarShiftedCorrection_continuous_integrable h δ hh ω q
  have hg0 : g 0 = -(D : ℂ) :=
    (planarShiftedCorrection_at_zero (interior U) h δ hh ω q hclear hqreal hδq).2
  have hcorrected := correctedRealTest_angularFourier_nonneg A g hAi hgi τ hAsym hpos'
  obtain ⟨hadm, hstrict⟩ :=
    normalizedCorrectedRealTest_admissible_strict U A g τ V D
      hAc hgc hAi hgi hAs hgs hA0 hg0 hAm hgm hτpos hD hdenom hcorrected
  have hU : IsCompact U := K.1.isCompact.smul (2 : ℝ)
  exact lt_turanConstant_of_admissible_objective U V _
    hadm (objectiveValues_bddAbove_isCompact hU) hstrict

end TuranConvex
