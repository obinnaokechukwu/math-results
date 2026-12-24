module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualFinitePolynomialSignedStarVolumePolynomial
import TuranConvex.ManuscriptActualPolynomialSupportFamily
import TuranConvex.ManuscriptCompactBodyRealMassPos
import TuranConvex.ManuscriptPositiveSmoothFloor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Linarith

open Set Metric MeasureTheory
open scoped BigOperators ContDiff
namespace TuranConvex

/-- A globally smooth reciprocal extension of the true physical
volume of the same finite polynomial body; it is exact on one
common signed interval. Positivity comes from the actual half-ball
contained in each body, not from an assumption on a polynomial. -/
public theorem manuscript_actual_finite_polynomial_volume_inverse_smooth
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    ∃ v : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n v) ∧
      ∃ δ>0, ∀ s : ℝ, |s|<δ → v s=(μ.real (K s))⁻¹ := by
  intro E S μ h K
  have hHalf : 0<(1/2:ℝ) := div_pos zero_lt_one zero_lt_two
  let B := closedBall (0:E) (1/2)
  let b := μ.real B
  have hb : 0<b := manuscript_compact_body_real_mass_pos μ B
    (isCompact_closedBall _ _) ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hHalf)⟩
  have hb2 : 0<b/2 := div_pos hb zero_lt_two
  obtain ⟨hfPos,hfEq,hfSmooth⟩ := manuscript_positive_smooth_floor_data (b/2) hb2
  obtain ⟨V,c,hc,hV⟩ := manuscript_actual_finite_polynomial_signed_star_volume_polynomial d m P he
  obtain ⟨a,ha,hK⟩ := manuscript_actual_polynomial_support_family (d+1) m P he
  let v := fun s : ℝ => 1/manuscriptPositiveSmoothFloor (b/2) (V.eval s)
  have hPoly (T : Polynomial ℝ) (n : ℕ) : ContDiff ℝ n (fun s : ℝ => T.eval s) := by
    induction T using Polynomial.induction_on' with
    | add Q T hQ hT =>
      have hEq : (fun s : ℝ => (Q+T).eval s) =
          (fun s : ℝ => Q.eval s) + (fun s : ℝ => T.eval s) := by
        funext s
        change (Q+T).eval s = Q.eval s + T.eval s
        rw [Polynomial.eval_add]
      rw [hEq]
      exact hQ.add hT
    | monomial j c =>
      have hEq : (fun s : ℝ => (Polynomial.monomial j c).eval s) =
          (fun _ : ℝ => c) * (fun s : ℝ => s^j) := by
        funext s
        change (Polynomial.monomial j c).eval s=c*s^j
        rw [Polynomial.eval_monomial]
      rw [hEq]
      exact (contDiff_const : ContDiff ℝ n (fun _ : ℝ => c)).mul (contDiff_id.pow j)
  have hEval (n : ℕ) := hPoly V n
  refine ⟨v,fun n => contDiff_const.div ((hfSmooth n).comp (hEval n))
    (fun s => (hfPos (V.eval s)).ne'),min a c,lt_min ha hc,?_⟩
  intro s hs
  obtain ⟨hC,_,_,_,hSub,_,_,_,_⟩ := hK s (hs.trans_le (min_le_left _ _))
  have hB : b≤μ.real (K s) := measureReal_mono hSub hC.measure_lt_top.ne
  have heval : V.eval s=μ.real (K s) := hV s (hs.trans_le (min_le_right _ _))
  have hlo : 2*(b/2)≤V.eval s := by
    rw [heval]
    linarith only [hB]
  rw [show v s=1/manuscriptPositiveSmoothFloor (b/2) (V.eval s) from rfl,
    hfEq _ hlo,heval,one_div]

end TuranConvex
