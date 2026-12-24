module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptActualUnitBallAxisSlice
import TuranConvex.ManuscriptTransverseShiftedRadialMomentPos
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Set Metric MeasureTheory
open scoped BigOperators

namespace TuranConvex

/-- The true physical finite radial ball polynomial with the prescribed
shifted latitude transform. The coefficients divide by actual strictly
positive transverse Haar moments. We unshift by composition with 1-X
to return precisely the manuscript's unshifted radial polynomial ABI. -/
public theorem manuscript_actual_radial_ball_polynomial_shifted_latitude_fourier
    (d N : ℕ) (R : Polynomial ℝ) (hRN : R.natDegree ≤ N)
    (θ : EuclideanSpace ℝ (Fin d)) (hθ : ‖θ‖ = 1) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let n := Module.finrank ℝ W
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    ∃ q : Fin (N+1) → ℝ,
      (∀ j : Fin (N+1), q j =
        ((∑ i : Fin (N+1), Polynomial.C (R.coeff i.val /
          (∫ v in closedBall (0:W) 1, (1-‖v‖^2)^i.val)) *
          (Polynomial.X : Polynomial ℝ)^i.val).comp (1-Polynomial.X)).coeff j.val) ∧
      ∀ t : ℝ,
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity d N q) (t • θ) =
        ∫ y in Ioo (-1:ℝ) 1, (↑(k y ^ n * R.eval (1-y^2)):ℂ) *
          Complex.exp (Complex.I*(↑(-(t*y)):ℂ)) := by
  classical
  intro W n k
  let E := EuclideanSpace ℝ (Fin d)
  let j₀ := N
  let B := closedBall (0:E) 1
  let C := closedBall (0:W) 1
  let c := fun j : Fin (j₀+1) => ∫ v in C, (1-‖v‖^2)^j.val
  have hc (j : Fin (j₀+1)) : IntegrableOn (fun v : W => (1-‖v‖^2)^j.val) C ∧ 0 < c j :=
    manuscript_transverse_shifted_radial_moment_pos j.val
  let a := fun j : Fin (j₀+1) => R.coeff j.val / c j
  let T := ∑ j : Fin (j₀+1), Polynomial.C (a j) * (Polynomial.X : Polynomial ℝ)^j.val
  let Q := T.comp (1-Polynomial.X)
  let q := fun j : Fin (j₀+1) => Q.coeff j.val
  refine ⟨q,fun _ => rfl,?_⟩
  intro t
  let φ := fun y : ℝ => Complex.exp (Complex.I*(↑(-(t*y)):ℂ))
  let f := fun x : E =>
    Complex.exp ((↑(-inner ℝ x (t • θ)):ℂ)*Complex.I) * (↑(Q.eval (‖x‖^2)):ℂ)
  have hDet : T.natDegree ≤ j₀ :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      (Polynomial.natDegree_C_mul_X_pow_le (a j) j.val).trans (Nat.le_of_lt_succ j.isLt))
  have hDegree : Q.natDegree ≤ j₀ := by
    have hX : (1-(Polynomial.X : Polynomial ℝ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le_of_le (by simp) Polynomial.natDegree_X.le).trans_eq (max_self _)
    exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul hDet hX)).trans_eq (Nat.mul_one _)
  have hQ (x : E) : manuscriptBallPolynomial q x = Q.eval (‖x‖^2) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hDegree),← Fin.sum_univ_eq_sum_range]
    change (∑ j : Fin (j₀+1), Q.coeff j.val * ‖x‖^(2*j.val)) =
      ∑ j : Fin (j₀+1), Q.coeff j.val * (‖x‖^2)^j.val
    simp only [pow_mul]
  have hf : Continuous f := by
    have hPhase : Continuous (fun x : E => (↑(-inner ℝ x (t • θ)):ℂ)*Complex.I) :=
      (Complex.continuous_ofReal.comp ((continuous_id.inner continuous_const).neg)).mul continuous_const
    have hQp : Continuous (fun x : E => Q.eval (‖x‖^2)) := by
      rw [show (fun x : E => Q.eval (‖x‖^2)) = manuscriptBallPolynomial q from
        funext (fun x => (hQ x).symm)]
      change Continuous (fun x : E => ∑ j : Fin (j₀+1), q j * ‖x‖^(2*j.val))
      exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_norm.pow _))
    exact (Complex.continuous_exp.comp hPhase).mul (Complex.continuous_ofReal.comp hQp)
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hFourier :
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity d N q) (t • θ) =
      ∫ x in B, f x := by
    have hI (x : E) :
        Complex.exp ((↑(-inner ℝ x (t • θ)):ℂ)*Complex.I) *
          manuscriptBallPolynomialDensity d N q x = B.indicator f x := by
      change _ * B.indicator (fun z => (↑(manuscriptBallPolynomial q z):ℂ)) x = _
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx,indicator_of_mem hx,hQ x]
      · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
    change (∫ x, Complex.exp ((↑(-inner ℝ x (t • θ)):ℂ)*Complex.I) *
      manuscriptBallPolynomialDensity d N q x) = _
    calc
      _ = ∫ x, B.indicator f x := integral_congr_ae (Filter.Eventually.of_forall hI)
      _ = _ := integral_indicator hB
  have hRow (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 1) :
      (∫ v in C, f (y • θ + k y • (v:E))) =
        (↑(R.eval (1-y^2)):ℂ) * φ y := by
    let z := 1-y^2
    let A := fun v : W => y • θ + k y • (v:E)
    have hz : 0 ≤ z := by
      have hh : 0 < (1-y)*(1+y) := mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1])
      dsimp [z]
      nlinarith only [hh]
    have hk₂ : (k y)^2 = z := Real.sq_sqrt hz
    have hNorm (v : W) : 1-‖A v‖^2 = z*(1-‖v‖^2) := by
      have hOrth : inner ℝ (y • θ) (k y • (v:E)) = 0 := by
        have hO : inner ℝ θ (v:E) = 0 := v.property
        rw [real_inner_smul_left,real_inner_smul_right,hO,mul_zero,mul_zero]
      have hSq : ‖A v‖^2 = ‖y • θ‖^2+‖k y • (v:E)‖^2 := by
        simpa only [A,pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hOrth
      rw [hSq,norm_smul,norm_smul,hθ,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,mul_pow,
        sq_abs,hk₂]
      change 1-(y^2+z*‖v‖^2) = _
      dsimp [z]
      ring
    have hInner (v : W) : inner ℝ (A v) (t • θ) = t*y := by
      have hO : inner ℝ (v:E) θ = 0 := (real_inner_comm _ _).trans v.property
      change inner ℝ (y • θ + k y • (v:E)) (t • θ) = _
      rw [real_inner_smul_right,inner_add_left,real_inner_smul_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq,hθ,one_pow,hO,mul_zero,add_zero,mul_one]
    let g := fun v : W => ∑ j : Fin (j₀+1), (a j * z^j.val) * (1-‖v‖^2)^j.val
    have hT (v : W) : Q.eval (‖A v‖^2) = g v := by
      rw [show Q.eval (‖A v‖^2) = T.eval (1-‖A v‖^2) by
        simp only [Q,Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X],
        hNorm,show T.eval (z*(1-‖v‖^2)) = ∑ j : Fin (j₀+1),
          (Polynomial.C (a j) * (Polynomial.X : Polynomial ℝ)^j.val).eval (z*(1-‖v‖^2)) from
          Polynomial.eval_finsetSum _ _ _]
      simp only [g,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
        mul_pow,mul_assoc]
    have hIg : (∫ v in C, g v) = R.eval z := by
      change (∫ v in C, ∑ j : Fin (j₀+1), (a j*z^j.val)*(1-‖v‖^2)^j.val) = _
      rw [integral_finsetSum _ (fun j _ => Integrable.const_mul (hc j).1 _),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hRN),← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul]
      change (a j*z^j.val)*c j = _
      calc
        _ = ((R.coeff j.val/c j)*c j)*z^j.val := by dsimp [a]; ring
        _ = _ := by rw [div_mul_cancel₀ _ (hc j).2.ne']
    calc
      _ = ∫ v in C, (↑(g v):ℂ)*φ y := by
        apply setIntegral_congr_fun isClosed_closedBall.measurableSet
        intro v _
        change f (A v) = _
        dsimp only [f,φ]
        rw [hInner,hT,mul_comm (Complex.I),mul_comm (Complex.exp _)]
      _ = (↑(∫ v in C, g v):ℂ)*φ y := by rw [integral_mul_const,integral_complex_ofReal]
      _ = _ := by rw [hIg]
  calc
    _ = ∫ x in B, f x := hFourier
    _ = ∫ y in Ioo (-1:ℝ) 1, k y ^ n •
        (∫ v in C, f (y • θ+k y • (v:E))) := manuscript_actual_unit_ball_axis_slice θ hθ f hf
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      change k y ^ n • (∫ v in C, f (y • θ+k y • (v:E))) =
        Complex.ofReal (k y ^ n * R.eval (1-y^2)) * φ y
      rw [hRow y hy,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul]

end TuranConvex
