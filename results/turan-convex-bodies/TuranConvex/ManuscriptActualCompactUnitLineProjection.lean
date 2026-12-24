module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
import Mathlib.Tactic.Linarith
import TuranConvex.ManuscriptBoasKacActualProjectedLineFourier

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_actual_compact_unit_line_projection_before_even_symmetrization
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ y ∈ K, -y ∈ K)
    (e : EuclideanSpace ℝ (Fin (d+1))) (he : ‖e‖ = 1)
    (hbar : 0 < sSup ((fun y => inner ℝ e y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Integrable f) (hSupp : Function.support f ⊆ K) :
    let h := sSup ((fun y => inner ℝ e y) '' K)
    ∃ B : (ℝ × (Fin d → ℝ)) ≃ᵐ (EuclideanSpace ℝ (Fin (d+1))),
      MeasurePreserving B volume volume ∧
      (∀ p : ℝ × (Fin d → ℝ), inner ℝ e (B p) = p.1) ∧
      let φ := fun s : ℝ => h • ∫ y : Fin d → ℝ, f (B (h*s,y))
      Integrable φ ∧ Function.support φ ⊆ Icc (-1) 1 ∧
      ∀ t : ℝ, compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e) =
        ∫ s : ℝ, φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I) := by
  intro h
  obtain ⟨B,hB,hB₀,hLine⟩ := manuscript_actual_directional_projected_line_fourier e he h hbar f hf
  let P := fun s : ℝ => ∫ y : Fin d → ℝ, f (B (s,y))
  let φ := fun s : ℝ => h • P (h*s)
  have hProd : Integrable (fun p : ℝ × (Fin d → ℝ) => f (B p))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    hB.integrable_comp_of_integrable hf
  have hP : Integrable P := hProd.integral_prod_left
  let L : ℝ ≃ᵐ ℝ := (Homeomorph.smul (isUnit_iff_ne_zero.2 hbar.ne').unit).toMeasurableEquiv
  have hIntMap : Integrable P (Measure.map (fun t : ℝ => h • t) volume) := by
    rw [Measure.map_addHaar_smul volume hbar.ne', Module.finrank_self, pow_one]
    exact hP.smul_measure ENNReal.ofReal_ne_top
  have hScaled : Integrable (fun t : ℝ => P (h*t)) := (integrable_map_equiv L P).mp hIntMap
  have hφ : Integrable φ := Integrable.smul h hScaled
  have hb : BddAbove ((fun y => inner ℝ e y) '' K) :=
    (hK.image (continuous_const.inner continuous_id)).bddAbove
  have hUpper (y : EuclideanSpace ℝ (Fin (d+1))) (hy : y ∈ K) : inner ℝ e y ≤ h :=
    le_csSup hb ⟨y,hy,rfl⟩
  have hStrip (s : ℝ) (hs : s ∉ Icc (-1 : ℝ) 1) (y : Fin d → ℝ) :
      f (B (h*s,y)) = 0 := by
    by_contra hn
    have hx := hSupp (Function.mem_support.mpr hn)
    have hplus := hUpper _ hx
    have hminus := hUpper _ (hSym _ hx)
    rw [hB₀ (h*s,y)] at hplus
    rw [inner_neg_right, hB₀ (h*s,y)] at hminus
    have hLow : -(h:ℝ) ≤ h*s := by linarith only [hminus]
    apply hs
    constructor
    · refine le_of_mul_le_mul_left (a := h) ?_ hbar
      simpa only [mul_neg, mul_one] using hLow
    · refine le_of_mul_le_mul_left (a := h) ?_ hbar
      simpa only [mul_one] using hplus
  refine ⟨B,hB,hB₀,hφ,?_,?_⟩
  · intro s hs
    by_contra hn
    have H : (fun y : Fin d → ℝ => f (B (h*s,y))) = fun _ => 0 := funext (hStrip s hn)
    apply Function.mem_support.mp hs
    rw [H,integral_zero,smul_zero]
  · intro t
    have H := hLine t
    have hLeft : compareShapeVariation_manuscriptLiteralFourier f ((t/h) • e) =
        ∫ x, f x * Complex.exp ((-(inner ℝ x ((t / h) • e)) : ℝ) * Complex.I) := by
      rw [compareShapeVariation_manuscriptLiteralFourier]
      apply integral_congr_ae
      exact ae_of_all _ fun x => mul_comm _ _
    rw [hLeft, H]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      change φ s * Complex.exp ((-(t*s) : ℝ) * Complex.I) =
        φ s * Complex.exp ((-(s*t) : ℝ) * Complex.I)
      rw [mul_comm t s]

end TuranConvex
