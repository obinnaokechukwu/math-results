module
public import TuranConvex.GaussianPositivity
import all TuranConvex.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open MeasureTheory
open scoped ComplexOrder RealInnerProductSpace

namespace TuranConvex

private theorem corrected_phase_integrable {d : ℕ} {f : Ambient d → ℂ}
    (hf : Integrable f) (ξ : Ambient d) :
    Integrable (fun x : Ambient d ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * f x) := by
  apply hf.bdd_mul (c := 1)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · apply Filter.Eventually.of_forall
    intro x
    rw [show -Complex.I * (inner ℝ x ξ : ℂ) =
      ((-(inner ℝ x ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le

private theorem corrected_angular_add {d : ℕ} {f g : Ambient d → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Ambient d) :
    angularFourier (fun x ↦ f x + g x) ξ = angularFourier f ξ + angularFourier g ξ := by
  unfold angularFourier
  simp_rw [mul_add]
  exact integral_add (corrected_phase_integrable hf ξ) (corrected_phase_integrable hg ξ)

private theorem corrected_angular_const {d : ℕ} (f : Ambient d → ℂ) (c : ℂ) (ξ : Ambient d) :
    angularFourier (fun x ↦ c * f x) ξ = c * angularFourier f ξ := by
  unfold angularFourier
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem corrected_angular_div {d : ℕ} (f : Ambient d → ℂ) (c : ℂ) (ξ : Ambient d) :
    angularFourier (fun x ↦ f x / c) ξ = angularFourier f ξ / c := by
  simp_rw [div_eq_mul_inv, mul_comm _ c⁻¹]
  exact corrected_angular_const f c⁻¹ ξ

private theorem corrected_physicalRealPart_integrable {d : ℕ} {g : Ambient d → ℂ}
    (hg : Integrable g) : Integrable (physicalRealPart g) := hg.re.ofReal

/-- Conjugating the physical function conjugates its Fourier transform at −ξ. -/
theorem angularFourier_star {d : ℕ} (g : Ambient d → ℂ) (ξ : Ambient d) :
    angularFourier (fun x ↦ star (g x)) ξ = star (angularFourier g (-ξ)) := by
  unfold angularFourier
  simp_rw [Complex.star_def]
  rw [← integral_conj]
  congr 1
  funext x
  rw [map_mul, ← Complex.exp_conj]
  simp only [inner_neg_right, Complex.ofReal_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal, neg_neg, mul_neg, neg_mul]

/-- The real physical part gives genuine opposite-frequency averaging. -/
theorem angularFourier_physicalRealPart {d : ℕ} (g : Ambient d → ℂ)
    (hg : Integrable g) (ξ : Ambient d) :
    angularFourier (physicalRealPart g) ξ =
      (angularFourier g ξ + star (angularFourier g (-ξ))) / 2 := by
  have hgstar : Integrable (fun x ↦ star (g x)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg
  have he : physicalRealPart g = fun x ↦ (1 / 2 : ℂ) * (g x + star (g x)) := by
    funext x
    unfold physicalRealPart
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]
      norm_num
    rw [hc]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [he, corrected_angular_const, corrected_angular_add hg hgstar, angularFourier_star]
  ring

/-- The actual correction keeps the nonnegativity of the unaveraged spectral sum. -/
theorem correctedRealTest_angularFourier_nonneg {d : ℕ} (A g : Ambient d → ℂ)
    (hA : Integrable A) (hg : Integrable g) (τ : ℝ)
    (hAsym : ∀ ξ, angularFourier A ξ = star (angularFourier A (-ξ)))
    (hpos : ∀ ξ, (0 : ℂ) ≤ angularFourier A ξ + (τ : ℂ) * angularFourier g ξ) :
    ∀ ξ, (0 : ℂ) ≤ angularFourier (correctedRealTest A g τ) ξ := by
  intro ξ
  have hgR := corrected_physicalRealPart_integrable hg
  let B := fun w : Ambient d ↦ angularFourier A w + (τ : ℂ) * angularFourier g w
  have hb (w : Ambient d) : (0 : ℂ) ≤ B w := hpos w
  have he : angularFourier (correctedRealTest A g τ) ξ = (B ξ + star (B (-ξ))) / 2 := by
    unfold correctedRealTest
    rw [corrected_angular_add hA (hgR.const_mul _), corrected_angular_const,
      angularFourier_physicalRealPart g hg]
    simp only [B, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, ← hAsym ξ]
    ring
  rw [he]
  have hbReal (w : Ambient d) : B w = ((B w).re : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa only [Complex.ofReal_zero] using hb w)
  nth_rw 1 [hbReal ξ]
  nth_rw 1 [hbReal (-ξ)]
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_add,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_div]
  exact Complex.zero_le_real.mpr (div_nonneg (add_nonneg (Complex.nonneg_iff.mp (hb ξ)).1
    (Complex.nonneg_iff.mp (hb (-ξ))).1) (by norm_num))

/-- Exact continuity, integrability, support, mass and origin of the corrected test. -/
theorem correctedRealTest_properties {d : ℕ} (U : Set (Ambient d))
    (A g : Ambient d → ℂ) (τ V D : ℝ)
    (hAc : Continuous A) (hgc : Continuous g) (hAi : Integrable A) (hgi : Integrable g)
    (hAs : tsupport A ⊆ U) (hgs : tsupport g ⊆ U)
    (hA0 : A 0 = (V : ℂ)) (hg0 : g 0 = -(D : ℂ))
    (hAm : (∫ x, A x) = ((V ^ 2 : ℝ) : ℂ)) :
    Continuous (correctedRealTest A g τ) ∧
      Integrable (correctedRealTest A g τ) ∧
      tsupport (correctedRealTest A g τ) ⊆ U ∧
      correctedRealTest A g τ 0 = ((V - τ * D : ℝ) : ℂ) ∧
      (∫ x, correctedRealTest A g τ x).re = V ^ 2 + τ * (∫ x, g x).re := by
  have hr : Continuous (physicalRealPart g) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp hgc)
  have hi := (corrected_physicalRealPart_integrable hgi).const_mul (τ : ℂ)
  refine ⟨hAc.add (continuous_const.mul hr), hAi.add hi, ?_, ?_, ?_⟩
  · have hsub : Function.support (correctedRealTest A g τ) ⊆ tsupport A ∪ tsupport g := by
      intro x hx
      by_contra hn
      have hzA : A x = 0 := Function.notMem_support.mp
        (fun hm ↦ hn (Or.inl (subset_tsupport A hm)))
      have hzg : g x = 0 := Function.notMem_support.mp
        (fun hm ↦ hn (Or.inr (subset_tsupport g hm)))
      exact (Function.mem_support.mp hx) (by simp [correctedRealTest, physicalRealPart, hzA, hzg])
    exact (closure_minimal hsub ((isClosed_tsupport A).union (isClosed_tsupport g))).trans
      (Set.union_subset hAs hgs)
  · simp [correctedRealTest, physicalRealPart, hA0, hg0, sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
  · change (∫ x, A x + (τ : ℂ) * physicalRealPart g x).re = _
    rw [integral_add hAi hi, integral_const_mul, hAm]
    unfold physicalRealPart
    have hre : (∫ x, (g x).re) = (∫ x, g x).re := integral_re hgi
    rw [integral_complex_ofReal, hre]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Division by the actual positive origin gives an admissible test above volume. -/
theorem normalizedCorrectedRealTest_admissible_strict {d : ℕ} (U : Set (Ambient d))
    (A g : Ambient d → ℂ) (τ V D : ℝ)
    (hAc : Continuous A) (hgc : Continuous g) (hAi : Integrable A) (hgi : Integrable g)
    (hAs : tsupport A ⊆ U) (hgs : tsupport g ⊆ U)
    (hA0 : A 0 = (V : ℂ)) (hg0 : g 0 = -(D : ℂ))
    (hAm : (∫ x, A x) = ((V ^ 2 : ℝ) : ℂ))
    (hgm : 0 ≤ (∫ x, g x).re)
    (hτ : 0 < τ) (hD : 0 < D) (hdenom : 0 < V - τ * D)
    (hpos : ∀ ξ, (0 : ℂ) ≤ angularFourier (correctedRealTest A g τ) ξ) :
    let f := correctedRealTest A g τ
    let normalized := fun x ↦ f x / f 0
    Admissible U normalized ∧ V < (∫ x, normalized x).re := by
  let f := correctedRealTest A g τ
  let n : Ambient d → ℂ := fun x ↦ f x / f 0
  change Admissible U n ∧ V < (∫ x, n x).re
  obtain ⟨hfc, hfi, hfs, hf0, hfm⟩ :=
    correctedRealTest_properties U A g τ V D hAc hgc hAi hgi hAs hgs hA0 hg0 hAm
  change Continuous f at hfc
  change Integrable f at hfi
  change tsupport f ⊆ U at hfs
  change f 0 = _ at hf0
  change (∫ x, f x).re = _ at hfm
  have hnC : Continuous n := hfc.div_const _
  have hnI : Integrable n := by
    simpa only [n, div_eq_mul_inv, mul_comm _ ((f 0)⁻¹)] using hfi.const_mul ((f 0)⁻¹)
  have hf0ne : f 0 ≠ 0 := by rw [hf0]; exact_mod_cast hdenom.ne'
  have hn0 : n 0 = 1 := div_self hf0ne
  have hnS : tsupport n ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    apply subset_tsupport f
    exact Function.mem_support.mpr (fun hfx ↦ (Function.mem_support.mp hx) (by simp [n, hfx]))
  have hnF (ξ : Ambient d) : (0 : ℂ) ≤ angularFourier n ξ := by
    change (0 : ℂ) ≤ angularFourier (fun x ↦ f x / f 0) ξ
    rw [corrected_angular_div, hf0]
    have hp : (0 : ℂ) ≤ angularFourier f ξ := hpos ξ
    have hreal : angularFourier f ξ = ((angularFourier f ξ).re : ℂ) :=
      Complex.eq_re_of_ofReal_le (r := 0) (by simpa only [Complex.ofReal_zero] using hp)
    rw [hreal, ← Complex.ofReal_div]
    exact Complex.zero_le_real.mpr (div_nonneg (Complex.nonneg_iff.mp hp).1 hdenom.le)
  refine ⟨⟨hnC, positiveDefinite_of_angularFourier_nonneg_L1 hnC hnI hnF, hn0, hnS.trans hfs⟩, ?_⟩
  have hintegral : (∫ x, n x).re = (∫ x, f x).re / (V - τ * D) := by
    change (∫ x, f x / f 0).re = _
    rw [integral_div, hf0]
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  rw [hintegral, hfm, lt_div_iff₀ hdenom]
  have htD : 0 < τ * D := mul_pos hτ hD
  have hV : 0 < V := by linarith
  have hVG := mul_pos hV htD
  have hGain := mul_nonneg hτ.le hgm
  nlinarith

/-- A concrete admissible objective above V witnesses the strict supremum bound. -/
theorem lt_turanConstant_of_admissible_objective {d : ℕ} (U : Set (Ambient d)) (V : ℝ)
    (f : Ambient d → ℂ) (hf : Admissible U f) (hb : BddAbove (ObjectiveValues U))
    (h : V < (∫ x, f x).re) : V < turanConstant U := by
  apply h.trans_le
  apply le_csSup hb
  exact ⟨f, hf, rfl⟩

end TuranConvex
