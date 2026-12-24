module

public import TuranConvex.Interface
public import TuranConvex.GlobalSign
import TuranConvex.BodyAutocorrelation
import TuranConvex.RealCorrection
public import TuranConvex.UniformSplineCorrection
import all TuranConvex.UniformSplineCorrection
import all TuranConvex.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # From the actual local Fourier criterion to strict Turán excess -/

public section
open Filter MeasureTheory
open scoped ComplexOrder Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- The actual angular Fourier transform of the literal indicator is even
and real for an origin-symmetric compact convex body. -/
theorem bodyIndicator_angularFourier_even_real {d : ℕ} (K : SymmetricBody d) :
    let S := (K.1 : Set (Ambient d))
    let F := angularFourier (bodyIndicator S)
    Function.Even F ∧ ∀ ξ : Ambient d, (F ξ).im = 0 := by
  classical
  let S := (K.1 : Set (Ambient d))
  let f := bodyIndicator S
  let F := angularFourier f
  have hfEven : Function.Even f := by
    intro x
    have hneg : -x ∈ S ↔ x ∈ S := by
      change -x ∈ K.1 ↔ x ∈ K.1
      exact ⟨fun h ↦ by simpa using K.2.1 (-x) h, K.2.1 x⟩
    by_cases hx : x ∈ S
    · simp [f, bodyIndicator, hx, hneg.mpr hx]
    · simp [f, bodyIndicator, hx, mt hneg.mp hx]
  have hfStar : (fun x ↦ star (f x)) = f := by
    funext x
    by_cases hx : x ∈ S <;> simp [f, bodyIndicator, hx]
  have hFEven : Function.Even F := by
    intro ξ
    change (∫ x, Complex.exp (-Complex.I * (inner ℝ x (-ξ) : ℂ)) * f x) =
      ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x
    rw [← integral_neg_eq_self
      (fun x : Ambient d ↦ Complex.exp (-Complex.I * (inner ℝ x (-ξ) : ℂ)) * f x) volume]
    simp only [inner_neg_left, inner_neg_right, neg_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      congrArg (fun v : ℂ ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * v) (hfEven x))
  change Function.Even F ∧ ∀ ξ, (F ξ).im = 0
  refine ⟨hFEven, ?_⟩
  intro ξ
  have hConj := angularFourier_star f ξ
  rw [hfStar] at hConj
  change F ξ = star (F (-ξ)) at hConj
  rw [hFEven ξ] at hConj
  have hi := congrArg Complex.im hConj
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith only [hi]

/-- The real-valued window statement for the same actual indicator and
angular transform, including the true scaling and every fixed bounded ball. -/
theorem boundedWindowModel_iff_real_angularFourier {d n : ℕ} (K : SymmetricBody d)
    (p : Fin n → Ambient d) (a η : Fin n → ℝ) (e : Ambient d) (α : ℝ) :
    let S := (K.1 : Set (Ambient d))
    BoundedWindowModel S p a η e α ↔
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
        ∀ u : Ambient d, ‖u‖ ≤ R →
          |L^α * (angularFourier (bodyIndicator S) (L • e + u)).re -
            determinantModel p a η (L • e + u)| < ε := by
  let S := (K.1 : Set (Ambient d))
  let F := angularFourier (bodyIndicator S)
  have hreal (ξ : Ambient d) : F ξ = ((F ξ).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using (bodyIndicator_angularFourier_even_real K).2 ξ
  have herror (L : ℝ) (u : Ambient d) :
      ‖((L^α : ℝ) : ℂ) * F (L • e + u) -
          (determinantModel p a η (L • e + u) : ℂ)‖ =
        |L^α * (F (L • e + u)).re - determinantModel p a η (L • e + u)| := by
    calc
      _ = ‖((L^α * (F (L • e + u)).re -
          determinantModel p a η (L • e + u) : ℝ) : ℂ)‖ := by
        nth_rw 1 [hreal (L • e + u)]
        simp only [Complex.ofReal_mul, Complex.ofReal_sub]
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]
  change BoundedWindowModel S p a η e α ↔
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ u : Ambient d, ‖u‖ ≤ R →
        |L^α * (F (L • e + u)).re - determinantModel p a η (L • e + u)| < ε
  constructor
  · intro H R hR ε hε
    filter_upwards [H R hR ε hε] with L hL
    intro u hu
    exact (herror L u) ▸ hL u hu
  · intro H R hR ε hε
    filter_upwards [H R hR ε hε] with L hL
    intro u hu
    rw [herror L u]
    exact hL u hu

/-- The arbitrary-dimensional actual local asymptotic criterion of the main
paper. This is conditional on the literal indicator asymptotic, not density. -/
theorem local_asymptotic_criterion {d n : ℕ} (K : SymmetricBody d)
    (p : Fin n → Ambient d) (a η : Fin n → ℝ) (i₀ i₁ : Fin n) (hne : i₀ ≠ i₁)
    (_hp : ∀ j, p j ∈ frontier (K.1 : Set (Ambient d))) (ha : ∀ j, a j ≠ 0)
    (hsep : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ -p j)
    (hmix : ∀ i j, i ≠ j →
      p i + p j ∈ interior ((2 : ℝ) • (K.1 : Set (Ambient d))) ∧
      p i - p j ∈ interior ((2 : ℝ) • (K.1 : Set (Ambient d))))
    (hshort : p i₀ - p i₁ ∈ interior (K.1 : Set (Ambient d)))
    (e : Ambient d) (he : ‖e‖ = 1) (α : ℝ) (hα : 0 < α)
    (hmodel : BoundedWindowModel (K.1 : Set (Ambient d)) p a η e α) :
    (volume (K.1 : Set (Ambient d))).toReal <
      turanConstant ((2 : ℝ) • (K.1 : Set (Ambient d))) := by
  let S := (K.1 : Set (Ambient d))
  let U := (2 : ℝ) • S
  let V := (volume S).toReal
  let A := bodyAutocorrelation S
  let Q := determinantMinorant p a η i₀ i₁
  obtain ⟨q, hqSupp, hqzero, hqpos, hqexp⟩ :=
    determinantMinorant_finite_spectrum K p a η i₀ i₁ hne (ha i₀) (ha i₁)
      hsep hmix hshort
  have hqreal : q 0 = ((q 0).re : ℂ) := by
    nth_rw 1 [hqzero]
    simp only [hqzero, Complex.ofReal_re]
  have hqne : q 0 ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hqpos
    exact (lt_irrefl 0) hqpos
  have hzero : (0 : Ambient d) ∈ interior U :=
    hqSupp (Finsupp.mem_support_iff.mpr hqne)
  obtain ⟨h, δ, hh, hδ, _, hfamily⟩ :=
    exists_uniform_coordinateSplineCorrection_properties (interior U) isOpen_interior
      hzero q hqSupp hqpos
  let ψ0 := coordinateSplineWindow (d := d) h 0
  let r := 1 + 3 * (d : ℝ) / (4 * h^2)
  let D := ψ0 * ((q 0).re - δ * r)
  have hD : 0 < D := by
    obtain ⟨_, _, _, _, _, hRe, hneg, _⟩ := hfamily (0 : Ambient d)
    change (coordinateSplineCorrection h δ (0 : Ambient d) q 0).re = ψ0 * (δ * r - (q 0).re) at hRe
    change (coordinateSplineCorrection h δ (0 : Ambient d) q 0).re < 0 at hneg
    rw [hRe] at hneg
    change 0 < ψ0 * ((q 0).re - δ * r)
    linarith only [hneg]
  obtain ⟨hAc, hAi, hAs⟩ := bodyAutocorrelation_regular K
  obtain ⟨hV, hA0, hAm, hAF⟩ := bodyAutocorrelation_identities K
  change 0 < V at hV
  change A 0 = (V : ℂ) at hA0
  change (∫ x, A x) = ((V ^ 2 : ℝ) : ℂ) at hAm
  have hAhat (ξ : Ambient d) :
      angularFourier A ξ = ((‖angularFourier (bodyIndicator S) ξ‖ ^ 2 : ℝ) : ℂ) := hAF ξ
  have hEven : Function.Even (angularFourier (bodyIndicator S)) :=
    (bodyIndicator_angularFourier_even_real K).1
  have hAsym (ξ : Ambient d) : angularFourier A ξ = star (angularFourier A (-ξ)) := by
    rw [hAhat ξ, hAhat (-ξ), hEven ξ]
    simp
  let W := coordinateSplineSpectrum (d := d) h
  have hW (u : Ambient d) : 0 ≤ W u ∧ W u ≤ 1 :=
    (coordinateSplineWindow_fourier h hh u).1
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
  let g := coordinateSplineCorrection h δ ω q
  obtain ⟨hgc, _, hgi, hgsOpen, hgzero, _, _, hgFourier⟩ := hfamily ω
  have hG (ξ : Ambient d) :
      angularFourier g ξ =
        ((W (ξ - ω) * (δ * (1 + ‖ξ - ω‖ ^ 2) - Q ξ) : ℝ) : ℂ) := by
    change angularFourier (coordinateSplineCorrection h δ ω q) ξ = _
    rw [hgFourier]
    have hqe : (Q ξ : ℂ) =
        ∑ v ∈ q.support, q v * Complex.exp (-Complex.I * (inner ℝ v ξ : ℂ)) := hqexp ξ
    rw [← hqe, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  have hpos' (ξ : Ambient d) :
      (0 : ℂ) ≤ angularFourier A ξ + (τ : ℂ) * angularFourier g ξ := by
    rw [hAhat, hG, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact Complex.zero_le_real.mpr (by simpa only [τ, ω, Q, mul_assoc] using hpos ξ)
  have hgm : 0 ≤ (∫ x, g x).re := by
    have hnorm : ‖(0 : Ambient d) - ω‖ = L := by
      simp [ω, norm_smul, Real.norm_eq_abs, abs_of_pos hL, he]
    have hM : Q 0 ≤ M :=
      (le_abs_self _).trans (determinantModel_minorant_abs_le p a η i₀ i₁ 0).2
    have hδL : M ≤ δ * L := by
      have h' := (div_le_iff₀ hδ).mp hRM
      have h'' := mul_le_mul_of_nonneg_left hLR.le hδ.le
      linarith
    have hLL : L ≤ 1 + L^2 := by nlinarith [sq_nonneg (L - 1)]
    have hc : 0 ≤ δ * (1 + ‖(0 : Ambient d) - ω‖ ^ 2) - Q 0 := by
      rw [hnorm]
      exact sub_nonneg.mpr (hM.trans (hδL.trans (mul_le_mul_of_nonneg_left hLL hδ.le)))
    have hgF : (0 : ℂ) ≤ angularFourier g 0 := by
      rw [hG]
      exact Complex.zero_le_real.mpr (mul_nonneg (hW _).1 hc)
    exact (Complex.nonneg_iff.mp (by simpa [angularFourier] using hgF)).1
  have hgs : tsupport g ⊆ U := hgsOpen.trans interior_subset
  have hg0 : g 0 = -(D : ℂ) := by
    change g 0 = ((δ * ψ0 * r : ℝ) : ℂ) - q 0 * (ψ0 : ℂ) at hgzero
    rw [hgzero, hqreal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_neg]
    congr 1
    dsimp only [D]
    ring
  have hcorrected := correctedRealTest_angularFourier_nonneg A g hAi hgi τ hAsym hpos'
  obtain ⟨hadm, hstrict⟩ :=
    normalizedCorrectedRealTest_admissible_strict U A g τ V D
      hAc hgc hAi hgi hAs hgs hA0 hg0 hAm hgm hτpos hD hdenom hcorrected
  have hU : IsCompact U := K.1.isCompact.smul (2 : ℝ)
  exact lt_turanConstant_of_admissible_objective U V _
    hadm (objectiveValues_bddAbove_isCompact hU) hstrict

end TuranConvex
