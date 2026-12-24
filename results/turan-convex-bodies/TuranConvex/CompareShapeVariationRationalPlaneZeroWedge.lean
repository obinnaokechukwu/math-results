module
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
namespace TuranConvex

/-- The exact initial velocity of the rational plane flow pairs with an
ambient gradient as the signed coordinate wedge. -/
theorem compareShapeVariation_rationalPlaneVelocity_zeroInner
    (d : ℕ) (i j : Fin d) (hij : i ≠ j)
    (x g : EuclideanSpace ℝ (Fin d)) :
    let t : ℝ := 0
    let D := 4 + t ^ 2
    let a := (((-(2 * t)) * D - (4 - t ^ 2) * (2 * t)) / D ^ 2)
    let b := ((4 * D - (t * 4) * (2 * t)) / D ^ 2)
    let V (k : Fin d) :=
      if k = i then a * x i + b * x j else
        if k = j then a * x j - b * x i else 0
    inner ℝ g (WithLp.toLp 2 V : EuclideanSpace ℝ (Fin d)) =
      x j * g i - x i * g j := by
  let V (k : Fin d) := if k = i then x j else if k = j then -x i else 0
  have ha : (((-(2 * (0:ℝ))) * (4 + (0:ℝ)^2) -
      (4 - (0:ℝ)^2) * (2 * (0:ℝ))) / (4 + (0:ℝ)^2)^2) = 0 := by norm_num
  have hb : ((4 * (4 + (0:ℝ)^2) - ((0:ℝ) * 4) * (2 * (0:ℝ))) /
      (4 + (0:ℝ)^2)^2) = 1 := by norm_num
  dsimp only
  rw [ha,hb]
  simp only [zero_mul, one_mul, zero_add, zero_sub]
  have heq :
      (WithLp.toLp 2 V : EuclideanSpace ℝ (Fin d)) =
        EuclideanSpace.single i (x j) + EuclideanSpace.single j (-x i) := by
    apply PiLp.ext
    intro k
    change V k = (EuclideanSpace.single i (x j)) k + (EuclideanSpace.single j (-x i)) k
    by_cases hki : k = i
    · have hkj : k ≠ j := fun h => hij (hki.symm.trans h)
      simp only [V, PiLp.single_apply, ite_eq_left hki, ite_eq_right hkj, add_zero]
    · by_cases hkj : k = j
      · simp only [V, PiLp.single_apply, ite_eq_right hki, ite_eq_left hkj, zero_add]
      · simp only [V, PiLp.single_apply, ite_eq_right hki, ite_eq_right hkj, add_zero]
  change inner ℝ g (WithLp.toLp 2 V : EuclideanSpace ℝ (Fin d)) = _
  rw [heq, inner_add_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real, neg_mul, sub_eq_add_neg]

/-- Any isometry with the literal time-zero action coordinates is the
identity on every ambient vector. -/
theorem compareShapeVariation_rationalPlaneAction_zero
    (d : ℕ) (i j : Fin d)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hQ : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d),
      let t : ℝ := 0
      let a := (4 - t ^ 2) / (4 + t ^ 2)
      let b := (t * 4) / (4 + t ^ 2)
      Q x k = if k = i then a * x i + b * x j else
        if k = j then a * x j - b * x i else x k) :
    ∀ x, Q x = x := by
  intro x
  apply PiLp.ext
  intro k
  have h := hQ x k
  dsimp only at h
  have ha : (4 - (0:ℝ)^2) / (4 + (0:ℝ)^2) = 1 := by norm_num
  have hb : ((0:ℝ) * 4) / (4 + (0:ℝ)^2) = 0 := by norm_num
  rw [ha,hb] at h
  by_cases hki : k = i
  · calc
      (Q x) k = x i := by simpa only [ite_eq_left hki, one_mul, zero_mul, add_zero] using h
      _ = x k := congrArg (fun l => x l) hki.symm
  · by_cases hkj : k = j
    · calc
        (Q x) k = x j := by
          simpa only [ite_eq_right hki, ite_eq_left hkj, one_mul, zero_mul, sub_zero] using h
        _ = x k := congrArg (fun l => x l) hkj.symm
    · simpa only [ite_eq_right hki, ite_eq_right hkj] using h

end TuranConvex
