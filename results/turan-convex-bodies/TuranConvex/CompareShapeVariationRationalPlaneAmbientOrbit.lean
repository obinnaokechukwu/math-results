module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TuranConvex.CompareShapeVariationRationalPlaneCoefficients

public section

namespace TuranConvex

/-- The actual ambient rational orbit is differentiable at every real time;
the value and derivative retain exactly the two moving coordinates. -/
theorem compareShapeVariation_rationalPlaneAmbientOrbit
    (d : ℕ) (i j : Fin d) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    let D (s : ℝ) := 4 + s ^ 2
    let A (s : ℝ) := (4 - s ^ 2) / D s
    let B (s : ℝ) := (s * 4) / D s
    let a := (((-(2 * t)) * D t - (4 - t ^ 2) * (2 * t)) / (D t) ^ 2)
    let b := ((4 * D t - (t * 4) * (2 * t)) / (D t) ^ 2)
    let R (s : ℝ) (k : Fin d) :=
      if k = i then A s * x i + B s * x j else
        if k = j then A s * x j - B s * x i else x k
    let V (k : Fin d) :=
      if k = i then a * x i + b * x j else
        if k = j then a * x j - b * x i else 0
    HasDerivAt (fun s => (WithLp.toLp 2 (R s) : E)) (WithLp.toLp 2 V) t := by
  let E := EuclideanSpace ℝ (Fin d)
  let D (s : ℝ) := 4 + s ^ 2
  let A (s : ℝ) := (4 - s ^ 2) / D s
  let B (s : ℝ) := (s * 4) / D s
  let a := (((-(2 * t)) * D t - (4 - t ^ 2) * (2 * t)) / (D t) ^ 2)
  let b := ((4 * D t - (t * 4) * (2 * t)) / (D t) ^ 2)
  let R (s : ℝ) (k : Fin d) :=
    if k = i then A s * x i + B s * x j else
      if k = j then A s * x j - B s * x i else x k
  let V (k : Fin d) :=
    if k = i then a * x i + b * x j else
      if k = j then a * x j - b * x i else 0
  have hA : HasDerivAt A a t := (compareShapeVariation_rationalPlaneCoefficients t).2.1
  have hB : HasDerivAt B b t := (compareShapeVariation_rationalPlaneCoefficients t).2.2.1
  have hcoord (k : Fin d) : HasDerivAt (fun s => R s k) (V k) t := by
    by_cases hki : k = i
    · simpa only [R, V, ite_eq_left hki] using
        HasDerivAt.fun_add (hA.mul_const (x i)) (hB.mul_const (x j))
    · by_cases hkj : k = j
      · simpa only [R, V, ite_eq_right hki, ite_eq_left hkj] using
          HasDerivAt.fun_sub (hA.mul_const (x j)) (hB.mul_const (x i))
      · simpa only [R, V, ite_eq_right hki, ite_eq_right hkj] using
          hasDerivAt_const t (x k)
  have hCLM : (ContinuousLinearMap.pi fun k =>
      ContinuousLinearMap.toSpanSingleton ℝ (V k)) =
        ContinuousLinearMap.toSpanSingleton ℝ V := by
    apply ContinuousLinearMap.ext
    intro s
    funext k
    rfl
  have hPi : HasDerivAt R V t := by
    have hF := hasFDerivAt_pi.mpr (fun k => (hcoord k).hasFDerivAt)
    rw [hCLM] at hF
    exact hF
  let L : (Fin d → ℝ) →L[ℝ] E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have hL : HasFDerivAt L L (R t) := L.hasFDerivAt
  have hComp : HasDerivAt (fun s => L (R s)) (L V) t :=
    HasFDerivAt.comp_hasDerivAt t hL hPi
  exact hComp

end TuranConvex
