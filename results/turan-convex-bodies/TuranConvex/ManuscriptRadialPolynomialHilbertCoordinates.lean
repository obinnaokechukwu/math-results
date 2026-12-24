module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

open MeasureTheory Metric Set Polynomial
open scoped ENNReal BigOperators

namespace TuranConvex

/-- Physical polynomial `q(|x|²)`, restricted through its measure rather
than multiplying by the unit-ball indicator. -/
@[expose] public noncomputable def manuscriptRadialPolynomial {d r : ℕ}
    (a : EuclideanSpace ℝ (Fin (r+1))) (x : EuclideanSpace ℝ (Fin (d+1))) : ℝ :=
  ∑ j : Fin (r+1), a.ofLp j * (‖x‖^2)^j.val

private theorem manuscriptRadialPolynomial_continuous {d r : ℕ}
    (a : EuclideanSpace ℝ (Fin (r+1))) :
    Continuous (manuscriptRadialPolynomial (d := d) a) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_norm.pow 2).pow j.val)

private theorem manuscriptRadialPolynomial_memLp {d r : ℕ}
    (a : EuclideanSpace ℝ (Fin (r+1))) :
    MemLp (manuscriptRadialPolynomial (d := d) a) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).restrict (closedBall 0 1)) := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ := (volume : Measure E).restrict (closedBall 0 1)
  have hCompact : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall (0 : E) 1
  have hFinite : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (hCompact.measure_lt_top (μ := volume)))
  let B : ℝ := ∑ j, ‖a.ofLp j‖
  have hBall : ∀ᵐ x : E ∂μ, x ∈ closedBall (0 : E) 1 :=
    ae_restrict_mem measurableSet_closedBall
  have hBound : ∀ᵐ x : E ∂μ, ‖manuscriptRadialPolynomial a x‖ ≤ B := by
    filter_upwards [hBall] with x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hx
    have hpow (j : Fin (r+1)) : (‖x‖^2)^j.val ≤ 1 :=
      pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hx1)
    unfold manuscriptRadialPolynomial
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (pow_nonneg (norm_nonneg _) _) _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hpow j)
  exact @MemLp.of_bound E ℝ inferInstance 2 μ inferInstance hFinite _ (manuscriptRadialPolynomial_continuous a).aestronglyMeasurable B hBound

/-- Actual L² class on physical unit-ball volume; no abstract profile choice. -/
public noncomputable def manuscriptRadialPolynomialL2 {d r : ℕ}
    (a : EuclideanSpace ℝ (Fin (r+1))) :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).restrict (closedBall 0 1)) :=
  (manuscriptRadialPolynomial_memLp a).toLp (manuscriptRadialPolynomial a)

public theorem manuscript_radial_polynomial_L2_ae {d r : ℕ}
    (a : EuclideanSpace ℝ (Fin (r+1))) :
    manuscriptRadialPolynomialL2 (d := d) a =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).restrict (closedBall 0 1)]
      manuscriptRadialPolynomial a :=
  (manuscriptRadialPolynomial_memLp (d := d) a).coeFn_toLp

private theorem manuscriptRadialPolynomial_injective_on_ball {d r : ℕ}
    (a b : EuclideanSpace ℝ (Fin (r+1)))
    (h : EqOn (manuscriptRadialPolynomial (d := d) a)
      (manuscriptRadialPolynomial (d := d) b) (ball 0 1)) : a = b := by
  classical
  let E := EuclideanSpace ℝ (Fin (d+1))
  let u : E := EuclideanSpace.basisFun (Fin (d+1)) ℝ 0
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0
  let q : ℝ[X] := ∑ i : Fin (r+1), Polynomial.C (a.ofLp i-b.ofLp i)*Polynomial.X^i.val
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ioo_infinite (show (0 : ℝ) < 1 from zero_lt_one)).mono ?_
    intro t ht
    have hroot : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
    have hsq : (Real.sqrt t)^2 = t := Real.sq_sqrt ht.1.le
    have ht1 : Real.sqrt t < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt ht.1.le ht.2
    let x : E := Real.sqrt t • u
    have hx : ‖x‖^2 = t := by
      rw [show x = Real.sqrt t • u from rfl, norm_smul, Real.norm_of_nonneg hroot, hu, mul_one, hsq]
    have hxm : x ∈ ball 0 1 := by
      rw [mem_ball, dist_zero_right, show x = Real.sqrt t • u from rfl, norm_smul,
        Real.norm_of_nonneg hroot, hu, mul_one]
      exact ht1
    have he := h hxm
    change (∑ i : Fin (r+1), a.ofLp i * (‖x‖^2)^i.val) =
      ∑ i : Fin (r+1), b.ofLp i * (‖x‖^2)^i.val at he
    rw [hx] at he
    change q.eval t = 0
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  apply WithLp.ofLp_injective 2
  funext i
  have H : q.coeff i.val = 0 := by simp [hq]
  have hs :
      q.coeff i.val = a.ofLp i - b.ofLp i := by
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left (Eq.refl _), mul_one]
    · intro j _ hne
      have hne' : i.val ≠ j.val := fun E => hne (Fin.ext E.symm)
      rw [ite_eq_right hne', mul_zero]
    · intro hni
      exact (hni (Finset.mem_univ i)).elim
  exact sub_eq_zero.mp (hs.symm.trans H)

/-- Radial-polynomial coordinate recovery in the original physical L²
space, using polynomial roots only on the real squared-radius interval.
It is independent of structures describing how the bodies deform. -/
public theorem manuscript_radial_polynomial_coordinates_le_physical_L2 (d r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : EuclideanSpace ℝ (Fin (r+1))) (j : Fin (r+1)),
      |a.ofLp j| ≤ C * ‖manuscriptRadialPolynomialL2 (d := d) a‖ := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ := (volume : Measure E).restrict (closedBall 0 1)
  let A : EuclideanSpace ℝ (Fin (r+1)) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := manuscriptRadialPolynomialL2 (d := d)
      map_add' := by
        intro a b
        have hF : manuscriptRadialPolynomial (d := d) (a+b) =
            manuscriptRadialPolynomial a + manuscriptRadialPolynomial b := by
          funext x
          change (∑ j, (a.ofLp j+b.ofLp j)*(‖x‖^2)^((j : Fin (r+1)).val)) =
            (∑ j, a.ofLp j*(‖x‖^2)^j.val) + (∑ j, b.ofLp j*(‖x‖^2)^j.val)
          simp only [add_mul, Finset.sum_add_distrib]
        exact ((manuscriptRadialPolynomial_memLp (d := d) (a+b)).toLp_congr
          ((manuscriptRadialPolynomial_memLp a).add (manuscriptRadialPolynomial_memLp b))
          (Filter.Eventually.of_forall fun x => congrFun hF x)).trans
          ((manuscriptRadialPolynomial_memLp a).toLp_add (manuscriptRadialPolynomial_memLp b))
      map_smul' := by
        intro s a
        have hF : manuscriptRadialPolynomial (d := d) (s • a) =
            s • manuscriptRadialPolynomial a := by
          funext x
          change (∑ j, (s * a.ofLp j)*(‖x‖^2)^((j : Fin (r+1)).val)) =
            s * (∑ j, a.ofLp j*(‖x‖^2)^j.val)
          rw [Finset.mul_sum]
          simp only [mul_assoc]
        exact ((manuscriptRadialPolynomial_memLp (d := d) (s • a)).toLp_congr
          ((manuscriptRadialPolynomial_memLp a).const_smul s)
          (Filter.Eventually.of_forall fun x => congrFun hF x)).trans
          ((manuscriptRadialPolynomial_memLp a).toLp_const_smul s) }
  have hAi : Function.Injective A := by
    intro a b hab
    have hAE := (MemLp.toLp_eq_toLp_iff (manuscriptRadialPolynomial_memLp (d := d) a)
      (manuscriptRadialPolynomial_memLp b)).mp hab
    have hInner :
        manuscriptRadialPolynomial (d := d) a =ᵐ[(volume : Measure E).restrict (ball 0 1)]
          manuscriptRadialPolynomial b :=
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hAE
    apply manuscriptRadialPolynomial_injective_on_ball (d := d)
    exact Measure.eqOn_open_of_ae_eq hInner isOpen_ball
      (manuscriptRadialPolynomial_continuous a).continuousOn
      (manuscriptRadialPolynomial_continuous b).continuousOn
  obtain ⟨C,hC,hAnti⟩ := A.injective_iff_antilipschitz.mp hAi
  refine ⟨(C : ℝ),hC,fun a j => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le a j).trans (ZeroHomClass.bound_of_antilipschitz A hAnti a)

end TuranConvex
