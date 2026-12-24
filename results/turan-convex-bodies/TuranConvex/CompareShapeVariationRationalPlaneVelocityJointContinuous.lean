module
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

public section
namespace TuranConvex

/-- Joint continuity of the literal all-time rational plane velocity.
This is the compact-orbit continuity input, with no measure or smoothness
assumption on any rotated profile. -/
theorem compareShapeVariation_rationalPlaneVelocity_jointContinuous
    (d : ℕ) (i j : Fin d) :
    let E := EuclideanSpace ℝ (Fin d)
    let D (t : ℝ) := 4 + t ^ 2
    let a (t : ℝ) := (((-(2 * t)) * D t - (4 - t ^ 2) * (2 * t)) / (D t) ^ 2)
    let b (t : ℝ) := ((4 * D t - (t * 4) * (2 * t)) / (D t) ^ 2)
    Continuous (fun p : ℝ × E =>
      (WithLp.toLp 2 (fun k : Fin d =>
        if k = i then a p.1 * p.2 i + b p.1 * p.2 j else
          if k = j then a p.1 * p.2 j - b p.1 * p.2 i else 0) : E)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let D (t : ℝ) := 4 + t ^ 2
  let a (t : ℝ) := (((-(2 * t)) * D t - (4 - t ^ 2) * (2 * t)) / (D t) ^ 2)
  let b (t : ℝ) := ((4 * D t - (t * 4) * (2 * t)) / (D t) ^ 2)
  change Continuous (fun p : ℝ × E =>
    (WithLp.toLp 2 (fun k : Fin d =>
      if k = i then a p.1 * p.2 i + b p.1 * p.2 j else
        if k = j then a p.1 * p.2 j - b p.1 * p.2 i else 0) : E))
  have hD (t : ℝ) : 0 < D t :=
    add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 4) (sq_nonneg t)
  have hden (t : ℝ) : (D t) ^ 2 ≠ 0 := pow_ne_zero _ (hD t).ne'
  have ha : Continuous a := by
    unfold a
    apply Continuous.div
    · unfold D
      fun_prop
    · unfold D
      fun_prop
    · exact hden
  have hb : Continuous b := by
    unfold b
    apply Continuous.div
    · unfold D
      fun_prop
    · unfold D
      fun_prop
    · exact hden
  have hx (k : Fin d) : Continuous (fun p : ℝ × E => p.2 k) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) k).comp continuous_snd
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro k
  by_cases hki : k = i
  · have heq :
        ((a ∘ Prod.fst) * (fun p : ℝ × E => p.2 i) +
          (b ∘ Prod.fst) * (fun p : ℝ × E => p.2 j)) =
          (fun p : ℝ × E => a p.1 * p.2 i + b p.1 * p.2 j) := by
      funext p
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    simpa only [ite_eq_left hki, heq] using
      ((ha.comp continuous_fst).mul (hx i)).add ((hb.comp continuous_fst).mul (hx j))
  · by_cases hkj : k = j
    · have heq :
          ((a ∘ Prod.fst) * (fun p : ℝ × E => p.2 j) -
            (b ∘ Prod.fst) * (fun p : ℝ × E => p.2 i)) =
            (fun p : ℝ × E => a p.1 * p.2 j - b p.1 * p.2 i) := by
        funext p
        simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
      simpa only [ite_eq_right hki, ite_eq_left hkj, heq] using
        ((ha.comp continuous_fst).mul (hx j)).sub ((hb.comp continuous_fst).mul (hx i))
    · simpa only [ite_eq_right hki, ite_eq_right hkj] using
        (continuous_const : Continuous (fun _ : ℝ × E => (0 : ℝ)))

end TuranConvex
