module

public import TuranConvex.PSDFourier
public import TuranConvex.BodyAutocorrelation
public import TuranConvex.RealCorrection
import all TuranConvex.Interface
import TuranConvex.PositiveDefinite

public section

open MeasureTheory
open scoped ComplexOrder Pointwise FourierTransform

namespace TuranConvex

private theorem reciprocal_integrable {d : ℕ} {U : Set (Ambient d)} {f : Ambient d → ℂ}
    (hU : IsCompact U) (hc : Continuous f) (hs : tsupport f ⊆ U) : Integrable f :=
  hc.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset hU (isClosed_tsupport f) hs)

private theorem reciprocal_eq_re {z : ℂ} (hz : (0 : ℂ) ≤ z) :
    z = (z.re : ℂ) :=
  Complex.eq_re_of_ofReal_le (r := 0) (by simpa only [Complex.ofReal_zero] using hz)

private theorem reciprocal_star_eq {z : ℂ} (hz : (0 : ℂ) ≤ z) : star z = z := by
  rw [reciprocal_eq_re hz, Complex.star_def, Complex.conj_ofReal]

private theorem reciprocal_angular_zero {d : ℕ} (f : Ambient d → ℂ) :
    angularFourier f 0 = ∫ x, f x := by simp [angularFourier]

private theorem reciprocal_angular_const {d : ℕ} (f : Ambient d → ℂ) (c : ℂ) (ξ : Ambient d) :
    angularFourier (fun x ↦ c * f x) ξ = c * angularFourier f ξ := by
  unfold angularFourier
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem reciprocal_support_const {d : ℕ} (f : Ambient d → ℂ) (c : ℂ) :
    tsupport (fun x ↦ c * f x) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  exact Function.mem_support.mpr (fun h ↦ (Function.mem_support.mp hx) (by simp [h]))

private theorem reciprocal_angular_const_nonneg {d : ℕ} (f : Ambient d → ℂ) (c : ℝ)
    (hc : 0 ≤ c) (hf : ∀ ξ, (0 : ℂ) ≤ angularFourier f ξ) (ξ : Ambient d) :
    (0 : ℂ) ≤ angularFourier (fun x ↦ (c : ℂ) * f x) ξ := by
  rw [reciprocal_angular_const, reciprocal_eq_re (hf ξ), ← Complex.ofReal_mul]
  exact Complex.zero_le_real.mpr (mul_nonneg hc (Complex.nonneg_iff.mp (hf ξ)).1)

private theorem reciprocal_angular_continuous {d : ℕ} {f : Ambient d → ℂ}
    (hf : Integrable f) : Continuous (angularFourier f) := by
  let a : ℝ := 2 * Real.pi
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have he : angularFourier f = fun x : Ambient d ↦ (𝓕 f) (a⁻¹ • x) := by
    funext x
    have hmul : a • (a⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
    simpa only [a, angularFourier_two_pi] using
      (congrArg (angularFourier f) hmul).symm
  rw [he]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf).comp (continuous_const_smul (a⁻¹ : ℝ))

theorem admissible_physicalRealPart_spectral_zero {d : ℕ} {U : Set (Ambient d)}
    {f : Ambient d → ℂ} (hU : IsCompact U) (hf : Admissible U f) :
    Admissible U (physicalRealPart f) ∧
      (∀ x, (physicalRealPart f x).im = 0) ∧ Function.Even (physicalRealPart f) ∧
      angularFourier (physicalRealPart f) 0 = angularFourier f 0 := by
  obtain ⟨hpos, _, _⟩ := admissible_angularFourier_spectrum hU hf
  have hi : Integrable f := reciprocal_integrable hU hf.1 hf.2.2.2
  have hc : Continuous (physicalRealPart f) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp hf.1)
  have hs : tsupport (physicalRealPart f) ⊆ U := by
    apply Set.Subset.trans _ hf.2.2.2
    apply closure_mono
    intro x hx
    exact Function.mem_support.mpr
      (fun h ↦ (Function.mem_support.mp hx) (by simp [physicalRealPart, h]))
  have hp (ξ : Ambient d) : (0 : ℂ) ≤ angularFourier (physicalRealPart f) ξ := by
    rw [angularFourier_physicalRealPart f hi, reciprocal_star_eq (hpos (-ξ))]
    have hscale : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_cast
    have eqavg : (angularFourier f ξ + angularFourier f (-ξ)) / 2 =
        (((angularFourier f ξ).re + (angularFourier f (-ξ)).re) / 2 : ℝ) := by
      conv_lhs =>
        rw [reciprocal_eq_re (hpos ξ), reciprocal_eq_re (hpos (-ξ))]
      rw [hscale, ← Complex.ofReal_add, ← Complex.ofReal_div]
    rw [eqavg]
    exact Complex.zero_le_real.mpr
      (div_nonneg (add_nonneg (Complex.nonneg_iff.mp (hpos ξ)).1
        (Complex.nonneg_iff.mp (hpos (-ξ))).1) (by norm_num))
  refine ⟨⟨hc, positiveDefinite_of_angularFourier_nonneg_L1 hc hi.re.ofReal hp,
    ?_, hs⟩, ?_, ?_, ?_⟩
  · simp [physicalRealPart, hf.2.2.1]
  · intro x
    simp [physicalRealPart]
  · intro x
    simp only [physicalRealPart, positiveDefinite_neg hf.2.1 x, Complex.star_def, Complex.conj_re]
  · rw [angularFourier_physicalRealPart f hi, neg_zero, reciprocal_star_eq (hpos 0)]
    ring

theorem dualNormalizedPhysicalTest_spectral_mass {d : ℕ} {U : Set (Ambient d)}
    {f : Ambient d → ℂ} (hU : IsCompact U) (hf : DualNormalizedPhysicalTest U f) :
    Integrable (angularFourier f) ∧ 0 < (f 0).re ∧
      ((2 * Real.pi)^d)⁻¹ * (∫ ξ : Ambient d, (angularFourier f ξ).re) = (f 0).re := by
  obtain ⟨hc, hs, _, _, hp, h0⟩ := hf
  have hi := reciprocal_integrable hU hc hs
  obtain ⟨hFi, hm⟩ := angularFourier_integrable_and_integral_of_nonneg hi hc.continuousAt hp
  have hFr (ξ : Ambient d) : 0 ≤ (angularFourier f ξ).re :=
    (Complex.nonneg_iff.mp (hp ξ)).1
  have hz : (angularFourier f (0 : Ambient d)).re ≠ 0 := by simp [h0]
  have hpos : 0 < ∫ ξ : Ambient d, (angularFourier f ξ).re :=
    integral_pos_of_integrable_nonneg_ne_zero
      (Complex.continuous_re.comp (reciprocal_angular_continuous hi)) hFi.re hFr hz
  have hmR : (∫ ξ : Ambient d, (angularFourier f ξ).re) =
      ((2 * Real.pi)^d) * (f 0).re := by
    have hre : (∫ ξ : Ambient d, (angularFourier f ξ).re) =
        (∫ ξ : Ambient d, angularFourier f ξ).re := integral_re hFi
    rw [hre, hm]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have ha : 0 < ((2 * Real.pi)^d : ℝ) := by positivity
  have he : ((2 * Real.pi)^d)⁻¹ * (∫ ξ : Ambient d, (angularFourier f ξ).re) =
      (f 0).re := by
    rw [hmR, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  exact ⟨hFi, he ▸ mul_pos (inv_pos.mpr ha) hpos, he⟩

theorem dualNormalizedObjectiveValues_eq_positive_primal_inv {d : ℕ} {U : Set (Ambient d)}
    (hU : IsCompact U) :
    DualNormalizedObjectiveValues U =
      (fun r : ℝ ↦ r⁻¹) '' (ObjectiveValues U ∩ Set.Ioi 0) := by
  classical
  ext r
  constructor
  · intro hr
    obtain ⟨f, hf, hobj⟩ := hr
    obtain ⟨_, h0, hm⟩ := dualNormalizedPhysicalTest_spectral_mass hU hf
    obtain ⟨hc, hs, hreal, _, hp, hz⟩ := hf
    let c : ℝ := (f 0).re
    let g : Ambient d → ℂ := fun x ↦ (c⁻¹ : ℝ) * f x
    have hcc : c ≠ 0 := h0.ne'
    have hf0 : f 0 = (c : ℂ) :=
      Complex.ext (by simp [c]) (by simp [hreal])
    have hgc : Continuous g := continuous_const.mul hc
    have hgs : tsupport g ⊆ U := (reciprocal_support_const _ _).trans hs
    have hgp : ∀ ξ, (0 : ℂ) ≤ angularFourier g ξ :=
      reciprocal_angular_const_nonneg f c⁻¹ (inv_nonneg.mpr h0.le) hp
    have hg0 : g 0 = 1 := by
      dsimp only [g]
      rw [hf0, Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast hcc)]
    have hga : Admissible U g := ⟨hgc, positiveDefinite_of_angularFourier_nonneg_L1 hgc
      (reciprocal_integrable hU hgc hgs) hgp, hg0, hgs⟩
    have hgInt : (∫ x, g x).re = c⁻¹ := by
      rw [← reciprocal_angular_zero]
      change (angularFourier (fun x ↦ ((c⁻¹ : ℝ) : ℂ) * f x) 0).re = _
      rw [reciprocal_angular_const, hz, mul_one, Complex.ofReal_re]
    refine ⟨c⁻¹, ⟨⟨g, hga, hgInt.symm⟩, inv_pos.mpr h0⟩, ?_⟩
    change c⁻¹⁻¹ = r
    rw [inv_inv, hobj, hm]
  · rintro ⟨x, ⟨hx, hxp⟩, hxr⟩
    obtain ⟨f, hf, hfx⟩ := hx
    have hxp' : 0 < x := hxp
    obtain ⟨ha, hr, he, hfz⟩ := admissible_physicalRealPart_spectral_zero hU hf
    let w := physicalRealPart f
    let g : Ambient d → ℂ := fun t ↦ ((x⁻¹ : ℝ) : ℂ) * w t
    have hwpos := (admissible_angularFourier_spectrum hU ha).1
    have hfpos := (admissible_angularFourier_spectrum hU hf).1
    have hw0 : angularFourier w 0 = (x : ℂ) := by
      change angularFourier (physicalRealPart f) 0 = _
      rw [hfz, reciprocal_eq_re (hfpos 0)]
      rw [reciprocal_angular_zero, ← hfx]
    have hga : DualNormalizedPhysicalTest U g := by
      refine ⟨continuous_const.mul ha.1, (reciprocal_support_const _ _).trans ha.2.2.2,
        ?_, ?_, reciprocal_angular_const_nonneg w x⁻¹ (inv_nonneg.mpr hxp'.le) hwpos, ?_⟩
      · intro t
        simp [g, w, Complex.mul_im, hr t]
      · intro t
        change ((x⁻¹ : ℝ) : ℂ) * w (-t) = ((x⁻¹ : ℝ) : ℂ) * w t
        exact congrArg (fun z : ℂ ↦ ((x⁻¹ : ℝ) : ℂ) * z) (he t)
      · change angularFourier (fun t ↦ ((x⁻¹ : ℝ) : ℂ) * w t) 0 = 1
        rw [reciprocal_angular_const, hw0, Complex.ofReal_inv,
          inv_mul_cancel₀ (by exact_mod_cast hxp'.ne')]
    have hg0 : (g 0).re = x⁻¹ := by
      change (((x⁻¹ : ℝ) : ℂ) * physicalRealPart f 0).re = _
      rw [ha.2.2.1, mul_one, Complex.ofReal_re]
    refine ⟨g, hga, ?_⟩
    rw [(dualNormalizedPhysicalTest_spectral_mass hU hga).2.2, hg0]
    exact hxr.symm

theorem dualNormalizedObjectiveValues_zero_empty {d : ℕ} {U : Set (Ambient d)}
    (hU : IsCompact U) :
    (∀ r ∈ ObjectiveValues U, 0 ≤ r) ∧
      (DualNormalizedObjectiveValues U = ∅ ↔ ¬ ∃ r ∈ ObjectiveValues U, 0 < r) := by
  constructor
  · rintro r ⟨f, hf, hobj⟩
    have hp := ((admissible_angularFourier_spectrum hU hf).1 0)
    rw [reciprocal_angular_zero] at hp
    rw [hobj]
    exact (Complex.nonneg_iff.mp hp).1
  · rw [dualNormalizedObjectiveValues_eq_positive_primal_inv hU]
    constructor
    · intro he ⟨r, hr, hp⟩
      have hm : r⁻¹ ∈ (fun x : ℝ ↦ x⁻¹) '' (ObjectiveValues U ∩ Set.Ioi 0) :=
        ⟨r, ⟨hr, hp⟩, rfl⟩
      rw [he] at hm
      exact hm
    · intro hn
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨x, ⟨hx, hp⟩, _⟩
      exact hn ⟨x, hx, hp⟩

theorem dualNormalizedObjectiveValues_inf_of_pos {d : ℕ} {U : Set (Ambient d)}
    (hU : IsCompact U) (hp : ∃ r ∈ ObjectiveValues U, 0 < r) :
    (DualNormalizedObjectiveValues U).Nonempty ∧ 0 < turanConstant U ∧
      sInf (DualNormalizedObjectiveValues U) = (turanConstant U)⁻¹ := by
  obtain ⟨u, hu, hup⟩ := hp
  let S := ObjectiveValues U
  let T := turanConstant U
  let D := DualNormalizedObjectiveValues U
  have he : D = (fun r : ℝ ↦ r⁻¹) '' (S ∩ Set.Ioi 0) :=
    dualNormalizedObjectiveValues_eq_positive_primal_inv hU
  have hne : D.Nonempty := by
    rw [he]
    exact ⟨u⁻¹, u, ⟨hu, hup⟩, rfl⟩
  have hB : BddAbove S := objectiveValues_bddAbove_isCompact hU
  have ht : 0 < T := hup.trans_le (le_csSup hB hu)
  have hLb : ∀ r ∈ D, T⁻¹ ≤ r := by
    rw [he]
    rintro _ ⟨x, ⟨hx, hxp⟩, rfl⟩
    exact inv_anti₀ hxp (le_csSup hB hx)
  have hD : BddBelow D := ⟨T⁻¹, hLb⟩
  have hlo : T⁻¹ ≤ sInf D := le_csInf hne hLb
  refine ⟨hne, ht, le_antisymm ?_ hlo⟩
  let i := sInf D
  have hip : 0 < i := (inv_pos.mpr ht).trans_le hlo
  have hT : T ≤ i⁻¹ := by
    apply csSup_le ⟨u, hu⟩
    intro x hx
    by_cases hxp : 0 < x
    · have hxD : x⁻¹ ∈ D := by rw [he]; exact ⟨x, ⟨hx,hxp⟩, rfl⟩
      have hix : i ≤ x⁻¹ := csInf_le hD hxD
      simpa only [inv_inv] using inv_anti₀ hip hix
    · exact (le_of_not_gt hxp).trans (inv_pos.mpr hip).le
  simpa only [inv_inv] using inv_anti₀ ht hT

theorem dualNormalizedObjectiveValues_body_inf {d : ℕ} (K : SymmetricBody d) :
    let U := (2 : ℝ) • (K.val : Set (Ambient d))
    (DualNormalizedObjectiveValues U).Nonempty ∧ 0 < turanConstant U ∧
      sInf (DualNormalizedObjectiveValues U) = (turanConstant U)⁻¹ := by
  dsimp only
  have hc := K.val.isCompact.smul (2 : ℝ)
  obtain ⟨hpos, _, _, _⟩ := bodyAutocorrelation_identities K
  obtain ⟨ha, hm⟩ := normalized_bodyAutocorrelation_admissible K
  exact dualNormalizedObjectiveValues_inf_of_pos hc ⟨_, ⟨_, ha, hm.symm⟩, hpos⟩

end TuranConvex
