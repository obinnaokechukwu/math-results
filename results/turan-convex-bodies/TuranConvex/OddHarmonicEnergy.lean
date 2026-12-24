module

public import TuranConvex.Interface
import Mathlib.MeasureTheory.Function.L2Space

public section

open MeasureTheory

namespace TuranConvex

/-- The literal first-harmonic angular field of a square-integrable radial
profile lies in L², and its squared Haar mass is the radial mass divided by
the dimension. The quotient is totalized at the origin. -/
theorem memLp_oddHarmonic_and_integral_sq {d : ℕ} (hd : 0 < d)
    (c : ℝ → ℂ) (hc : Continuous c) (i : Fin d)
    (h2 : MemLp (fun ξ : Ambient d ↦ c ‖ξ‖) 2 volume) :
    let G := fun ξ : Ambient d ↦ (ξ i : ℂ) * c ‖ξ‖ / (‖ξ‖ : ℂ)
    MemLp G 2 volume ∧
    (∫ ξ : Ambient d, ‖G ξ‖ ^ 2) =
      (d : ℝ)⁻¹ * (∫ ξ : Ambient d, ‖(c ‖ξ‖)‖ ^ 2) := by
  classical
  let G (j : Fin d) (x : Ambient d) : ℂ := (x j : ℂ) * c ‖x‖ / (‖x‖ : ℂ)
  let A (x : Ambient d) : ℝ := ‖(c ‖x‖)‖ ^ 2
  let E (j : Fin d) (x : Ambient d) : ℝ := ‖G j x‖ ^ 2
  change MemLp (G i) 2 volume ∧ (∫ x, E i x) = (d : ℝ)⁻¹ * (∫ x, A x)
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  let _ : Nontrivial (Ambient d) := Module.finrank_pos_iff.mp
    (by simpa [Ambient] using hd : 0 < Module.finrank ℝ (Ambient d))
  have hgMeas (j : Fin d) : Measurable (G j) := by
    have hcoord : Continuous (fun x : Ambient d ↦ (x j : ℂ)) :=
      Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)
    exact (hcoord.measurable.mul (hc.comp continuous_norm).measurable).div
      (Complex.continuous_ofReal.comp continuous_norm).measurable
  have hGle (j : Fin d) (x : Ambient d) : ‖G j x‖ ≤ ‖(c ‖x‖)‖ := by
    by_cases hx : x = 0
    · subst x
      simp [G]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hcj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      simpa only [G, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg x)] using
        (div_le_iff₀ hn).2 (by
          rw [mul_comm ‖(c ‖x‖)‖ ‖x‖]
          exact mul_le_mul_of_nonneg_right hcj (norm_nonneg _))
  have hA : Integrable A volume := by
    exact (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  have hE (j : Fin d) : Integrable (E j) volume := by
    refine hA.mono' (((hgMeas j).norm.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall ?_)
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg ‖G j x‖)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hGle j x)
  refine ⟨(memLp_two_iff_integrable_sq_norm (hgMeas i).aestronglyMeasurable).2 (hE i), ?_⟩
  have hcoordEnergy (j : Fin d) (x : Ambient d) :
      E j x = (x j)^2 * A x / ‖x‖^2 := by
    simp [E, G, A, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, sq_abs]
  have hsum : (fun x ↦ ∑ j : Fin d, E j x) =ᵐ[(volume : Measure (Ambient d))] A := by
    filter_upwards [(volume : Measure (Ambient d)).ae_ne (0 : Ambient d)] with x hx
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    change (∑ j : Fin d, E j x) = A x
    simp_rw [hcoordEnergy]
    rw [← Finset.sum_div, ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
    exact (div_eq_iff (pow_ne_zero _ hn)).2 (mul_comm _ _)
  have hequal (j : Fin d) : (∫ x, E j x) = ∫ x, E i x := by
    let Q : Ambient d ≃ₗᵢ[ℝ] Ambient d :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have hqi (x : Ambient d) : (Q x) i = x j := by
      change x ((Equiv.swap i j).symm i) = x j
      simp
    have hQ (x : Ambient d) : E i (Q x) = E j x := by
      rw [hcoordEnergy, hcoordEnergy, hqi, Q.norm_map]
      simp [A, Q.norm_map]
    simpa only [hQ] using
      Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding (E i)
  have hsplit : (d : ℝ) * (∫ x, E i x) = ∫ x, A x := by
    calc
      _ = ∑ _j : Fin d, ∫ x, E i x := by simp [nsmul_eq_mul]
      _ = ∑ j : Fin d, ∫ x, E j x := Finset.sum_congr rfl fun j _ ↦ (hequal j).symm
      _ = ∫ x, ∑ j : Fin d, E j x := (integral_finsetSum _ (fun j _ ↦ hE j)).symm
      _ = ∫ x, A x := integral_congr_ae hsum
  calc
    (∫ x, E i x) = ((d : ℝ)⁻¹ * (d : ℝ)) * (∫ x, E i x) := by
      rw [inv_mul_cancel₀ hD, one_mul]
    _ = (d : ℝ)⁻¹ * (∫ x, A x) := by rw [mul_assoc, hsplit]

end TuranConvex
