module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_indicator_profile_unit_probability
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real K)
    (e : EuclideanSpace ℝ (Fin d))
    (hh : 0 < sSup ((fun x => inner ℝ e x) '' K)) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let h := sSup ((fun x => inner ℝ e x) '' K)
    let g := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
    let Ψ := fun t => compareShapeVariation_manuscriptLiteralFourier g ((t/h) • e)
    let P := fun x : E => inner ℝ e x / h
    let ν := (((μ K)⁻¹) • μ.restrict K).map P
    ν univ = 1 ∧ (∀ᵐ s ∂ν, |s| ≤ 1) ∧
      ∀ t : ℝ, Ψ t = ∫ s, Complex.exp ((-(s*t) : ℝ)*Complex.I) ∂ν := by
  intro E μ h g Ψ P ν
  let m : Measure E := (μ K)⁻¹ • μ.restrict K
  have hKmeas := hK.isClosed.measurableSet
  have hKtop : μ K ≠ ∞ := hK.measure_lt_top.ne
  have hK0 : μ K ≠ 0 := by
    intro H
    have z : μ.real K = 0 := by rw [measureReal_def,H,ENNReal.toReal_zero]
    exact (ne_of_gt hb) z
  have hPc : Continuous P := (continuous_const.inner continuous_id).div_const h
  have hPMeas := hPc.measurable
  have hν : ν = m.map P := rfl
  refine ⟨?_,?_,?_⟩
  · rw [hν,Measure.map_apply hPMeas MeasurableSet.univ,preimage_univ]
    change ((μ K)⁻¹ • μ.restrict K) univ = 1
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hK0 hKtop
  · have Hm : ∀ᵐ x ∂m, x ∈ K :=
      Measure.ae_smul_measure (μ := μ.restrict K) (ae_restrict_mem hKmeas) _
    have hh' : 0 < h := hh
    have hbound : BddAbove ((fun x => inner ℝ e x) '' K) :=
      (hK.image (continuous_const.inner continuous_id)).bddAbove
    have upper (x : E) (hx : x ∈ K) : inner ℝ e x ≤ h :=
      le_csSup hbound ⟨x,hx,rfl⟩
    have hMeas : MeasurableSet {s : ℝ | |s| ≤ 1} :=
      measurableSet_le continuous_abs.measurable measurable_const
    rw [hν]
    apply (ae_map_iff hPMeas.aemeasurable hMeas).2
    filter_upwards [Hm] with x hx
    change |inner ℝ e x / h| ≤ 1
    rw [abs_div,abs_of_pos hh']
    refine (div_le_iff₀ hh').mpr ?_
    rw [one_mul]
    have hneg : -(inner ℝ e x) ≤ h := by
      rw [← inner_neg_right]
      exact upper (-x) (hSym x hx)
    exact abs_le.mpr ⟨by linarith only [hneg],upper x hx⟩
  · intro t
    let Q (s : ℝ) := Complex.exp ((-(s*t) : ℝ)*Complex.I)
    have hQc : Continuous Q := by unfold Q; fun_prop
    have hQx (x : E) :
        Complex.exp ((-(inner ℝ x ((t/h) • e)) : ℝ)*Complex.I) = Q (P x) := by
      have hphase : inner ℝ x ((t/h) • e) = P x * t := by
        unfold P
        rw [real_inner_smul_right,real_inner_comm x e]
        simp only [div_eq_mul_inv]
        ring
      change Complex.exp ((-(inner ℝ x ((t/h) • e)) : ℝ)*Complex.I) =
        Complex.exp ((-(P x*t) : ℝ)*Complex.I)
      rw [hphase]
    have hI : (fun x : E => Complex.exp ((-(inner ℝ x ((t/h) • e)) : ℝ)*Complex.I)*g x) =
        K.indicator (fun x => (↑((μ.real K)⁻¹) : ℂ) * Q (P x)) := by
      funext x
      change Complex.exp ((-(inner ℝ x ((t/h) • e)) : ℝ)*Complex.I)*
        (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)) x) =
          K.indicator (fun x => (↑((μ.real K)⁻¹) : ℂ) * Q (P x)) x
      rw [hQx]
      by_cases hx : x ∈ K
      · simp only [indicator_of_mem hx]
        exact mul_comm _ _
      · simp only [indicator_of_notMem hx,mul_zero]
    calc
      Ψ t = ∫ x : E, Complex.exp ((-(inner ℝ x ((t/h) • e)) : ℝ)*Complex.I)*g x ∂μ := rfl
      _ = (↑((μ.real K)⁻¹) : ℂ) * (∫ x in K, Q (P x) ∂μ) := by
        rw [hI,integral_indicator hKmeas,integral_const_mul]
      _ = ∫ x, Q (P x) ∂m := by
        unfold m
        rw [integral_smul_measure,ENNReal.toReal_inv,← measureReal_def,Complex.real_smul]
      _ = ∫ x, Q x ∂ν :=
        (integral_map hPMeas.aemeasurable hQc.aestronglyMeasurable).symm

end TuranConvex
