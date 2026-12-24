module
public import TuranConvex.Interface
public import TuranConvex.GaussianPositivity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Fourier.Convolution
import all TuranConvex.Interface
import TuranConvex.PositiveDefinite
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public section
open MeasureTheory
open scoped Topology Pointwise Convolution ComplexOrder RealInnerProductSpace
namespace TuranConvex

private theorem indicator_norm_le {d : ℕ} (s : Set (Ambient d)) (x : Ambient d) :
    ‖bodyIndicator s x‖ ≤ 1 := by
  classical
  by_cases h : x ∈ s <;> simp [bodyIndicator,h]

private theorem indicator_measurable {d : ℕ} {s : Set (Ambient d)} (hs : MeasurableSet s) :
    Measurable (bodyIndicator s) := measurable_const.indicator hs

private theorem indicator_integrable {d : ℕ} (K : SymmetricBody d) :
    Integrable (bodyIndicator (K.1 : Set (Ambient d))) :=
  (integrable_indicator_iff K.1.isClosed.measurableSet).mpr (integrableOn_const K.1.isCompact.measure_ne_top)

private theorem reflected_indicator {d : ℕ} (K : SymmetricBody d) :
    (fun x ↦ star (bodyIndicator (K.1 : Set (Ambient d)) (-x))) = bodyIndicator (K.1 : Set (Ambient d)) := by
  funext x
  have hneg : -x ∈ K.1 ↔ x ∈ K.1 := ⟨fun h ↦ by simpa using K.2.1 (-x) h, K.2.1 x⟩
  by_cases h : x ∈ K.1
  · simp [bodyIndicator,h,hneg.mpr h]
  · simp [bodyIndicator,h,mt hneg.mp h]

private theorem indicator_continuousAt_off {d : ℕ} {s : Set (Ambient d)} (hs : IsClosed s)
    {x : Ambient d} (hx : x ∉ frontier s) : ContinuousAt (bodyIndicator s) x := by
  by_cases h : x ∈ s
  · have hi : x ∈ interior s := by
      by_contra hn
      exact hx ⟨hs.closure_eq.symm ▸ h, hn⟩
    apply (continuousAt_const (y := (1 : ℂ))).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    simp [bodyIndicator,hy]
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hs.isOpen_compl.mem_nhds h] with y hy
    exact Set.indicator_of_notMem hy _

private theorem angular_reflected {d : ℕ} (f : Ambient d → ℂ) (ξ : Ambient d) :
    angularFourier (fun x ↦ star (f (-x))) ξ = star (angularFourier f ξ) := by
  unfold angularFourier
  rw [← integral_neg_eq_self (fun x : Ambient d ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * star (f (-x))) volume]
  change _ = (starRingEnd ℂ) (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x)
  rw [← integral_conj]
  congr 1
  funext x
  simp only [neg_neg,inner_neg_left, Complex.ofReal_neg, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.star_def]
  ring_nf

private theorem indicator_integral {d : ℕ} (K : SymmetricBody d) :
    (∫ x, bodyIndicator (K.1 : Set (Ambient d)) x) = ((volume (K.1 : Set (Ambient d))).toReal : ℂ) := by
  rw [bodyIndicator,integral_indicator_const _ K.1.isClosed.measurableSet]
  simp [Measure.real,Complex.real_smul]

/-- The physical autocorrelation is continuous and integrable, with topological support in 2K. -/
theorem bodyAutocorrelation_regular {d : ℕ} (K : SymmetricBody d) :
    Continuous (bodyAutocorrelation (K.1 : Set (Ambient d))) ∧
    Integrable (bodyAutocorrelation (K.1 : Set (Ambient d))) ∧
    tsupport (bodyAutocorrelation (K.1 : Set (Ambient d))) ⊆ (2 : ℝ) • (K.1 : Set (Ambient d)) := by
  let s := (K.1 : Set (Ambient d))
  let f := bodyIndicator s
  have hm : Measurable f := indicator_measurable K.1.isClosed.measurableSet
  have hf : Integrable f := indicator_integrable K
  rw [bodyAutocorrelation,reflected_indicator K]
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    change ContinuousAt (fun x ↦ ∫ t, f t * f (x-t)) x
    apply continuousAt_of_dominated (bound := fun t ↦ ‖f t‖)
    · exact Filter.Eventually.of_forall fun y ↦ (hm.mul (hm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · apply Filter.Eventually.of_forall; intro y
      apply Filter.Eventually.of_forall; intro t
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (indicator_norm_le s _) (norm_nonneg _)).trans_eq (mul_one _)
    · exact hf.norm
    · have hnull : ∀ᵐ y : Ambient d, y ∉ frontier s := by
        rw [ae_iff]
        simpa [s] using K.1.convex.addHaar_frontier volume
      filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hnull] with t ht
      change x - t ∉ frontier s at ht
      have hh : ContinuousAt (fun y : Ambient d ↦ y - t) x := continuousAt_id.sub continuousAt_const
      exact continuousAt_const.mul ((indicator_continuousAt_off K.1.isClosed ht).comp (f := fun y ↦ y-t) hh)
  constructor
  · exact hf.integrable_convolution _ hf
  · apply closure_minimal _ (K.1.isCompact.smul (2:ℝ)).isClosed
    apply (support_convolution_subset _).trans
    rintro x ⟨u,hu,v,hv,rfl⟩
    have hsub : Function.support f ⊆ s := by
      intro w hw
      by_contra hn
      exact (Function.mem_support.mp hw) (Set.indicator_of_notMem hn _)
    refine ⟨midpoint ℝ u v,K.1.convex.midpoint_mem (hsub hu) (hsub hv), ?_⟩
    change (2:ℝ) • midpoint ℝ u v = u + v
    rw [midpoint_eq_smul_add, smul_smul, mul_invOf_self, one_smul]

/-- The three identities of the manuscript's initial display, in its exact angular convention. -/
theorem bodyAutocorrelation_identities {d : ℕ} (K : SymmetricBody d) :
    let s := (K.1 : Set (Ambient d))
    0 < (volume s).toReal ∧
    bodyAutocorrelation s 0 = ((volume s).toReal : ℂ) ∧
    (∫ x, bodyAutocorrelation s x) = (((volume s).toReal)^2 : ℝ) ∧
    ∀ ξ, angularFourier (bodyAutocorrelation s) ξ =
      ((‖angularFourier (bodyIndicator s) ξ‖^2 : ℝ) : ℂ) := by
  dsimp only
  let s := (K.1 : Set (Ambient d))
  let f := bodyIndicator s
  have hf : Integrable f := indicator_integrable K
  have hv : 0 < (volume s).toReal := ENNReal.toReal_pos
    (ne_of_gt ((isOpen_interior.measure_pos volume K.2.2).trans_le (measure_mono interior_subset))) K.1.isCompact.measure_ne_top
  refine ⟨hv,?_,?_,?_⟩
  · change (∫ t, f t * star (f (-(0-t)))) = _
    rw [← indicator_integral K]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ s <;> simp [f,bodyIndicator,s] at ht ⊢ <;> simp_all
  · rw [bodyAutocorrelation,reflected_indicator K,integral_convolution _ hf hf,indicator_integral K]
    simp [ContinuousLinearMap.mul_apply',sq]
  · intro ξ
    let w := (2*Real.pi)⁻¹ • ξ
    have hres : (2*Real.pi) • w = ξ := by
      change (2*Real.pi) • (2*Real.pi)⁻¹ • ξ = ξ
      rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero),one_smul]
    have he := Real.fourier_mul_convolution_eq hf (f₂ := fun x ↦ star (f (-x)))
      (by change Integrable (fun x ↦ star (bodyIndicator (K.1 : Set (Ambient d)) (-x))); rw [reflected_indicator]; exact hf) w
    rw [← angularFourier_two_pi,← angularFourier_two_pi,← angularFourier_two_pi,hres,angular_reflected] at he
    change angularFourier (f ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x ↦ star (f (-x)))) ξ = _
    rw [he,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Genuine admissibility and objective of the normalized test. -/
theorem normalized_bodyAutocorrelation_admissible {d : ℕ} (K : SymmetricBody d) :
    let s := (K.1 : Set (Ambient d))
    let f := fun x ↦ (((volume s).toReal : ℂ))⁻¹ * bodyAutocorrelation s x
    Admissible ((2 : ℝ) • s) f ∧ (∫ x, f x).re = (volume s).toReal := by
  dsimp only
  let s := (K.1 : Set (Ambient d))
  let c := (volume s).toReal
  let A := bodyAutocorrelation s
  obtain ⟨hc,hz,hi,hs⟩ := bodyAutocorrelation_identities K
  obtain ⟨ha,hai,has⟩ := bodyAutocorrelation_regular K
  have hcz : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨⟨continuous_const.mul ha, ?_, ?_, ?_⟩, ?_⟩
  · apply positiveDefinite_of_angularFourier_nonneg_L1 (continuous_const.mul ha) (hai.const_mul _)
    intro ξ
    have hid : angularFourier (fun x ↦ ((c:ℂ))⁻¹ * A x) ξ = ((c:ℂ))⁻¹ * angularFourier A ξ := by
      unfold angularFourier
      rw [← integral_const_mul]
      congr 1; funext x; ring
    change 0 ≤ angularFourier (fun x ↦ (c:ℂ)⁻¹ * A x) ξ
    rw [hid]
    change 0 ≤ (c:ℂ)⁻¹ * angularFourier (bodyAutocorrelation _) ξ
    rw [hs]
    exact_mod_cast (mul_nonneg (inv_nonneg.mpr hc.le) (sq_nonneg ‖angularFourier (bodyIndicator s) ξ‖))
  · change (c:ℂ)⁻¹ * bodyAutocorrelation _ 0 = 1
    rw [hz, inv_mul_cancel₀ hcz]
  · refine Set.Subset.trans ?_ has
    apply closure_mono
    intro x hx
    exact Function.mem_support.mpr (fun h ↦ (Function.mem_support.mp hx) (by simp [h]))
  · rw [integral_const_mul,hi]
    change (((c : ℂ)⁻¹ * (((c^2 : ℝ) : ℂ))).re) = c
    push_cast
    rw [show (c:ℂ)⁻¹ * (c:ℂ)^2 = c by field_simp]
    rfl

/-- The paper's elementary two-sided bounds for its actual supremum. -/
theorem turanConstant_volume_bounds {d : ℕ} (K : SymmetricBody d) :
    let s := (K.1 : Set (Ambient d))
    (volume s).toReal ≤ turanConstant ((2 : ℝ) • s) ∧
      turanConstant ((2 : ℝ) • s) ≤ (volume ((2 : ℝ) • s)).toReal := by
  dsimp only
  let s := (K.1 : Set (Ambient d))
  let U := (2:ℝ) • s
  have hu := K.1.isCompact.smul (2:ℝ)
  have hb : ∀ r ∈ ObjectiveValues U, r ≤ (volume U).toReal := by
    rintro r ⟨f,hf,rfl⟩
    have hz (x : Ambient d) (hx : x ∉ U) : f x = 0 := Function.notMem_support.mp
      (fun h ↦ hx (hf.2.2.2 (subset_tsupport _ h)))
    have hind : U.indicator f = f := by
      funext x
      by_cases hx : x ∈ U <;> simp [hx,hz]
    calc
      _ ≤ ‖∫ x, f x‖ := Complex.re_le_norm _
      _ = ‖∫ x in U, f x‖ := by rw [← integral_indicator hu.isClosed.measurableSet, hind]
      _ ≤ _ := by simpa only [one_mul,Measure.real] using norm_setIntegral_le_of_norm_le_const (C := 1) hu.measure_lt_top (fun x _ ↦ admissible_norm_le_one hf x)
  obtain ⟨hg,hi⟩ := normalized_bodyAutocorrelation_admissible K
  have hh : (volume s).toReal ∈ ObjectiveValues U := ⟨_,hg,hi.symm⟩
  exact ⟨le_csSup ⟨_,hb⟩ hh, csSup_le ⟨_,hh⟩ hb⟩

theorem objectiveValues_bddAbove_isCompact {d : ℕ} {U : Set (Ambient d)} (hu : IsCompact U) :
    BddAbove (ObjectiveValues U) := by
  refine ⟨(volume U).toReal, ?_⟩
  rintro r ⟨f,hf,rfl⟩
  have hz (x : Ambient d) (hx : x ∉ U) : f x = 0 := Function.notMem_support.mp
    (fun h ↦ hx (hf.2.2.2 (subset_tsupport _ h)))
  have hind : U.indicator f = f := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx,hz]
  calc
    _ ≤ ‖∫ x, f x‖ := Complex.re_le_norm _
    _ = ‖∫ x in U, f x‖ := by rw [← integral_indicator hu.isClosed.measurableSet, hind]
    _ ≤ _ := by simpa only [one_mul,Measure.real] using norm_setIntegral_le_of_norm_le_const (C := 1) hu.measure_lt_top (fun x _ ↦ admissible_norm_le_one hf x)
end TuranConvex
