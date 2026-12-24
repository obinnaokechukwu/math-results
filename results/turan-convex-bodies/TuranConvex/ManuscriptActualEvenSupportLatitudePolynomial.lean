module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualTransverseSphereAntipodal
import TuranConvex.ManuscriptEvenTransverseWordLatitudePolynomial
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set Metric MeasureTheory
open scoped BigOperators

namespace TuranConvex

/-- A genuine finite coordinate word for each exponent array, retaining
the exact total degree and literal product. No fiber cardinality or
multinomial coefficient is assumed. -/
private theorem internalLatitudeCoordinateWord
    {ι : Type*} [Fintype ι] (α : ι →₀ ℕ) :
    ∃ w : Fin (α.sum (fun _ e => e)) → ι,
      ∀ {M : Type*} [CommMonoid M] (x : ι → M),
        (∏ j, x (w j)) = ∏ i, x i ^ α i := by
  classical
  let Y := Σ i : ι, Fin (α i)
  have hCount : Fintype.card Y = α.sum (fun _ e => e) := by
    change Fintype.card (Σ i : ι, Fin (α i)) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)).symm
  let w₀ : Y ≃ Fin (α.sum (fun _ e => e)) := Fintype.equivFinOfCardEq hCount
  refine ⟨fun j => (w₀.symm j).1,?_⟩
  intro M _ x
  calc
    _ = ∏ z : Y, x z.1 := w₀.symm.prod_comp (fun z : Y => x z.1)
    _ = ∏ i : ι, ∏ _ : Fin (α i), x i := Fintype.prod_sigma _
    _ = _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Exact even projection of the literal original multivariate polynomial.
Only its actual finite support is used: the monomials of odd total degree
cancel by sign reversal, without assuming a sparse representation. -/
private theorem internalEvenSupportProjection
    {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ)
    (he : ∀ x : ι → ℝ, MvPolynomial.eval (fun i => -x i) P = MvPolynomial.eval x P)
    (x : ι → ℝ) :
    MvPolynomial.eval x P = ∑ α ∈ P.support,
      if (α.sum (fun _ e => e)) % 2 = 0 then P.coeff α * ∏ i, x i ^ α i else 0 := by
  classical
  have hProd (α : ι →₀ ℕ) :
      (∏ i, (-x i) ^ α i) = (-1:ℝ)^(α.sum (fun _ e => e)) * ∏ i, x i ^ α i := by
    calc
      _ = ∏ i, (-1:ℝ)^α i * x i ^ α i := by
        apply Finset.prod_congr rfl
        intro i _
        rw [← mul_pow,neg_one_mul]
      _ = (∏ i, (-1:ℝ)^α i) * ∏ i, x i ^ α i := Finset.prod_mul_distrib
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum,Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)]
  calc
    _ = (1/2:ℝ) * (MvPolynomial.eval x P + MvPolynomial.eval (fun i => -x i) P) := by
      rw [he x]
      ring
    _ = (1/2:ℝ) * (∑ α ∈ P.support,
        (P.coeff α * (∏ i, x i ^ α i) + P.coeff α * (∏ i, (-x i) ^ α i))) := by
      rw [MvPolynomial.eval_eq' x P,MvPolynomial.eval_eq' (fun i => -x i) P,
        Finset.sum_add_distrib]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α _
      rw [hProd α]
      by_cases h : (α.sum (fun _ e => e)) % 2 = 0
      · have hE : Even (α.sum (fun _ e => e)) := Nat.not_odd_iff_even.mp (Nat.not_odd_iff.mpr h)
        rw [hE.neg_one_pow,ite_eq_left h]
        ring
      · have hO : Odd (α.sum (fun _ e => e)) := Nat.odd_iff.mpr (by omega)
        rw [hO.neg_one_pow,ite_eq_right h]
        ring

/-- The true transverse spherical average of the original even support
polynomial is an actual polynomial in squared latitude. Every term comes
from its literal exponent support and measured transverse moments, not
from an arbitrary angle polynomial. Its value at either pole is the
actual support polynomial value times the transverse sphere mass. -/
public theorem manuscript_actual_even_support_latitude_polynomial
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ x : Fin d → ℝ, MvPolynomial.eval (fun i => -x i) P = MvPolynomial.eval x P)
    (θ : EuclideanSpace ℝ (Fin d)) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ P.totalDegree/2 ∧
      (∀ y : ℝ, 0 ≤ 1-y^2 →
        Q.eval (y^2) = MeasureTheory.integral ((volume : Measure W).toSphere)
          (fun w : S => MvPolynomial.eval (y • θ + Real.sqrt (1-y^2) • (w.val : EuclideanSpace ℝ (Fin d))).ofLp P)) ∧
      Q.eval 1 = ((volume : Measure W).toSphere).real univ * MvPolynomial.eval θ.ofLp P := by
  classical
  intro W S
  let E := EuclideanSpace ℝ (Fin d)
  let ν : Measure S := (volume : Measure W).toSphere
  let u : ℝ → S → E := fun y w => y • θ + Real.sqrt (1-y^2) • (w.val:E)
  let N := fun ω : S => (⟨-(ω:W), by
    rw [mem_sphere_zero_iff_norm,norm_neg]
    exact mem_sphere_zero_iff_norm.mp ω.property⟩ : S)
  have hN : MeasurePreserving N ν ν :=
    manuscript_actual_transverse_sphere_antipodal (E := W)
  let D := fun α : Fin d →₀ ℕ => α.sum (fun _ e => e)
  let F := fun (α : Fin d →₀ ℕ) (y : ℝ) (ω : S) =>
    if D α % 2 = 0 then P.coeff α * ∏ i, (u y ω).ofLp i ^ α i else 0
  have hInc : Continuous (fun ω : S => (ω.val:E)) :=
    (continuous_subtypeVal : Continuous (fun x : W => (x:E))).comp continuous_subtypeVal
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:W) 1)
  have hCoord (i : Fin d) : Continuous (fun z : E => z.ofLp i) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i
  have hFI (α : Fin d →₀ ℕ) (y : ℝ) : Integrable (F α y) ν := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (isClosed_tsupport _).isCompact
    by_cases h : D α % 2 = 0
    · simp only [F,ite_eq_left h]
      have hU : Continuous (u y) := by
        change Continuous (fun w : S => y • θ + Real.sqrt (1-y^2) • (w.val:E))
        exact (continuous_const : Continuous (fun _ : S => y • θ)).add
          ((continuous_const : Continuous (fun _ : S => Real.sqrt (1-y^2))).smul hInc)
      exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
        ((hCoord i).comp hU).pow (α i))
    · simp only [F,ite_eq_right h]
      exact continuous_const
  have hEach (α : Fin d →₀ ℕ) :
      ∃ Q : Polynomial ℝ, Q.natDegree ≤ D α/2 ∧
        ∀ y : ℝ, 0 ≤ 1-y^2 → Q.eval (y^2) = ∫ ω : S, F α y ω ∂ν := by
    by_cases h : D α % 2 = 0
    · let m := D α/2
      have hLen : 2*m = D α := by dsimp [m]; omega
      obtain ⟨w,hw⟩ := internalLatitudeCoordinateWord α
      let e : Fin (2*m) ≃ Fin (D α) := finCongr hLen
      let w' : Fin (2*m) → Fin d := fun i => w (e i)
      have hWord (x : Fin d → ℝ) : (∏ i, x (w' i)) = ∏ i, x i ^ α i :=
        (e.prod_comp (fun i => x (w i))).trans (hw x)
      let U := fun i => θ.ofLp (w' i)
      let V := fun i (ω : S) => (ω.val:E).ofLp (w' i)
      have hV (i : Fin (2*m)) : Continuous (V i) :=
        (hCoord (w' i)).comp hInc
      have hOdd (i : Fin (2*m)) (ω : S) : V i (N ω) = -V i ω := rfl
      obtain ⟨Q,hQ,hQeval⟩ := manuscript_even_transverse_word_latitude_polynomial ν N hN m U V hV hOdd
      refine ⟨Polynomial.C (P.coeff α) * Q,?_ ,?_⟩
      · exact (Polynomial.natDegree_mul_le_of_le (by simp only [Polynomial.natDegree_C,le_refl])
          hQ).trans_eq (zero_add _)
      · intro y hy
        rw [Polynomial.eval_mul,Polynomial.eval_C,hQeval y hy]
        let g := fun ω : S => ∏ i : Fin (2*m), (y*U i+Real.sqrt (1-y^2)*V i ω)
        change P.coeff α * (∫ ω, g ω ∂ν) = _
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun ω => ?_
        have hProd : g ω = ∏ i, (u y ω).ofLp i ^ α i := hWord (u y ω).ofLp
        simp only [F,ite_eq_left h,hProd]
    · exact ⟨0,by simp,fun y _ => by simp only [Polynomial.eval_zero,F,ite_eq_right h,integral_zero]⟩
  choose Q hDeg hEval using hEach
  let Q₀ := ∑ α ∈ P.support, Q α
  refine ⟨Q₀,?_ ,?_ ,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro α hα
    apply (hDeg α).trans
    have hRaw := MvPolynomial.le_totalDegree hα
    change (α.sum (fun _ e => e))/2 ≤ P.totalDegree/2
    omega
  · intro y hy
    calc
      _ = ∑ α ∈ P.support, (Q α).eval (y^2) := Polynomial.eval_finsetSum _ _ _
      _ = ∑ α ∈ P.support, ∫ ω : S, F α y ω ∂ν :=
        Finset.sum_congr rfl (fun α _ => hEval α y hy)
      _ = ∫ ω : S, ∑ α ∈ P.support, F α y ω ∂ν :=
        (integral_finsetSum _ (fun α _ => hFI α y)).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        (internalEvenSupportProjection P he (u y ω).ofLp).symm)
  · have h1 : 0 ≤ (1:ℝ) - 1^2 := by simp
    calc
      _ = Q₀.eval ((1:ℝ)^2) := by rw [one_pow]
      _ = ∑ α ∈ P.support, (Q α).eval ((1:ℝ)^2) := Polynomial.eval_finsetSum _ _ _
      _ = ∑ α ∈ P.support, ∫ ω : S, F α 1 ω ∂ν :=
        Finset.sum_congr rfl (fun α _ => hEval α 1 h1)
      _ = ∫ ω : S, ∑ α ∈ P.support, F α 1 ω ∂ν :=
        (integral_finsetSum _ (fun α _ => hFI α 1)).symm
      _ = ∫ ω : S, MvPolynomial.eval (u 1 ω).ofLp P ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω =>
          (internalEvenSupportProjection P he (u 1 ω).ofLp).symm)
      _ = _ := by
        change (∫ w : S, MvPolynomial.eval (u 1 w).ofLp P ∂ν) =
          ν.real univ * MvPolynomial.eval θ.ofLp P
        simp only [u,one_pow,sub_self,Real.sqrt_zero,zero_smul,one_smul,add_zero,
          integral_const,smul_eq_mul]

end TuranConvex
