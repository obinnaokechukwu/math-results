module

public import TuranConvex.CreasedGlobalOffTip
public import TuranConvex.CreasedTipGraphs
public import TuranConvex.ActualLocalAsymptoticCriterion
import TuranConvex.RealCorrection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import all TuranConvex.CreasedSections
import all TuranConvex.Interface

/-! # Physical cutoffs for the six creased tips and the off-tip remainder -/

public section
open Filter MeasureTheory
open scoped BigOperators ContDiff Pointwise RealInnerProductSpace Topology

namespace TuranConvex

/-- Physical upper tips, in the fixed manuscript order (axis, positive
shoulder, negative shoulder). Lower cutoffs always use their negatives. -/
noncomputable def creaseUpperTip {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d)
    (a : ℝ) (zUpper : Fin 3 → ℝ) (i : Fin 3) : Ambient d :=
  creaseSectionPoint b v h a i (zUpper i)

/-- A physical smooth partition with the lower cutoffs exactly reflected from
the upper ones, and with an honest compact remainder avoiding all six tips. -/
theorem exists_creased_tip_cutoffs {d : ℕ} {Φ : Ambient d → ℝ}
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections Φ b v h κ a K zLower zUpper)
    (U : Fin 3 → Set (Ambient d)) (hU : ∀ i, IsOpen (U i))
    (hUi : ∀ i, creaseUpperTip b v h a zUpper i ∈ U i) :
    let p := creaseUpperTip b v h a zUpper
    ∃ (χ : Fin 3 → Ambient d → ℝ) (χoff : Ambient d → ℝ),
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
        tsupport (χ i) ⊆ U i ∧ ∀ᶠ x in 𝓝 (p i), χ i x = 1) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ i j, Disjoint (tsupport (χ i)) (tsupport (fun x ↦ χ j (-x)))) ∧
      ContDiff ℝ ∞ χoff ∧ HasCompactSupport χoff ∧
      (∀ i, creaseSectionPoint b v h a i (zLower i) ∉ tsupport χoff ∧
        p i ∉ tsupport χoff) ∧
      (∀ x ∈ (K.1 : Set (Ambient d)), χoff x + (∑ i, (χ i x + χ i (-x))) = 1) := by
  classical
  let p := creaseUpperTip b v h a zUpper
  let I := Fin 3 × Bool
  let P : I → Ambient d := fun s ↦ if s.2 then p s.1 else -p s.1
  have hcoord (i : Fin 3) : inner ℝ (b v) (p i) = zUpper i := by
    change inner ℝ (b v) (creaseSectionPoint b v h a i (zUpper i)) = _
    rw [creaseSectionPoint,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      b.orthonormal.inner_eq_zero hs.horizontal_ne.symm,real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one]
    ring
  have hpInj : Function.Injective p := by
    intro i j hij
    by_contra hn
    exact (hs.upper_separated i j hn).1 hij
  have hcross (i j : Fin 3) : p i ≠ -p j := by
    by_cases hEq : i = j
    · subst j
      intro hpi
      have hzi : zUpper i = -zUpper i := by
        simpa only [inner_neg_right,hcoord] using congrArg (inner ℝ (b v)) hpi
      linarith only [hzi, hs.upper_positive i]
    · exact (hs.upper_separated i j hEq).2
  have hPinj : Function.Injective P := by
    rintro ⟨i,si⟩ ⟨j,sj⟩ hij
    cases si <;> cases sj
    · have hpi : p i = p j := by simpa [P] using hij
      exact congrArg (fun q ↦ (q,false)) (hpInj hpi)
    · exfalso
      apply hcross j i
      simpa [P] using hij.symm
    · exfalso
      apply hcross i j
      simpa [P] using hij
    · have hpi : p i = p j := by simpa [P] using hij
      exact congrArg (fun q ↦ (q,true)) (hpInj hpi)
  have hlower (i : Fin 3) :
      creaseSectionPoint b v h a i (zLower i) = P (creaseOppositeSection i,false) := by
    change creaseSectionPoint b v h a i (zLower i) =
      -creaseSectionPoint b v h a (creaseOppositeSection i) (zUpper (creaseOppositeSection i))
    have he : creaseTipOffset a i = -creaseTipOffset a (creaseOppositeSection i) := by
      fin_cases i <;> simp [creaseTipOffset,creaseOppositeSection]
    rw [hs.reflected_height i,creaseSectionPoint,creaseSectionPoint,he,neg_smul,neg_smul,neg_add]
  have rad (i : Fin 3) : ∃ r : ℝ, 0 < r ∧ Metric.ball (p i) r ⊆ U i :=
    Metric.mem_nhds_iff.mp ((hU i).mem_nhds (hUi i))
  choose r hr hrU using rad
  let f : Fin 3 ⊕ (I × I) → ℝ := Sum.elim r fun q ↦
    if q.1 = q.2 then 1 else dist (P q.1) (P q.2)
  have hf (j : Fin 3 ⊕ (I × I)) : 0 < f j := by
    rcases j with i | q
    · exact hr i
    · change 0 < (if q.1 = q.2 then (1 : ℝ) else dist (P q.1) (P q.2))
      split_ifs with he
      · exact zero_lt_one
      · exact dist_pos.mpr (fun hz ↦ he (hPinj hz))
  let M : Finset ℝ := Finset.univ.image f
  have hM : M.Nonempty := ⟨f (.inl 0),Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  let μ := M.min' hM
  have hm : 0 < μ := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.min'_mem M hM)
    change f j = μ at hj
    rw [← hj]
    exact hf j
  have hmin (j : Fin 3 ⊕ (I × I)) : μ ≤ f j :=
    Finset.min'_le M (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))
  let ρ := μ / 4
  have hρ : 0 < ρ := div_pos hm (by norm_num)
  have hsm (i) : ρ < r i := by
    have hi : μ ≤ r i := hmin (.inl i)
    change μ / 4 < r i
    linarith
  have hdis (s t : I) (hst : s ≠ t) :
      Disjoint (Metric.closedBall (P s) ρ) (Metric.closedBall (P t) ρ) := by
    have hst' : μ ≤ dist (P s) (P t) := by
      have he := hmin (.inr (s,t))
      change μ ≤ (if s = t then (1 : ℝ) else dist (P s) (P t)) at he
      simpa only [ite_eq_right hst] using he
    apply Metric.closedBall_disjoint_closedBall
    change μ/4 + μ/4 < _
    linarith
  let B (i : Fin 3) : ContDiffBump (p i) :=
    { rIn := ρ/2
      rOut := ρ
      rIn_pos := div_pos hρ (by norm_num)
      rIn_lt_rOut := half_lt_self hρ }
  let χ : Fin 3 → Ambient d → ℝ := fun i ↦ B i
  let ψ : I → Ambient d → ℝ := fun s x ↦ if s.2 then χ s.1 x else χ s.1 (-x)
  have hSupp (s : I) : tsupport (ψ s) ⊆ Metric.closedBall (P s) ρ := by
    rcases s with ⟨i,si⟩
    cases si
    · apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      change χ i (-x) ≠ 0 at hx
      have hn : -x ∈ Function.support (χ i) := Function.mem_support.mpr hx
      rw [(B i).support_eq] at hn
      have hd : dist (-x) (p i) < ρ := Metric.mem_ball.mp hn
      change dist x (-p i) ≤ ρ
      rw [← dist_neg_neg x (-p i),neg_neg]
      exact hd.le
    · change tsupport (B i : Ambient d → ℝ) ⊆ Metric.closedBall (p i) ρ
      rw [(B i).tsupport_eq]
  have hOne (s : I) : ∀ᶠ x in 𝓝 (P s), ψ s x = 1 := by
    apply Filter.mem_of_superset
      (Metric.ball_mem_nhds (P s) (div_pos hρ (by norm_num : (0 : ℝ) < 2)))
    intro x hx
    rcases s with ⟨i,si⟩
    cases si
    · apply (B i).one_of_mem_closedBall
      apply Metric.mem_closedBall.mpr
      have hd : dist x (-p i) < ρ/2 := Metric.mem_ball.mp hx
      change dist (-x) (p i) ≤ ρ/2
      calc
        dist (-x) (p i) = dist x (-p i) := by
          simpa only [neg_neg] using dist_neg_neg x (-p i)
        _ ≤ _ := hd.le
    · exact (B i).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hNear (s : I) : ∀ᶠ x in 𝓝 (P s), ∑ i, (χ i x + χ i (-x)) = 1 := by
    have heach (t : I) : ∀ᶠ x in 𝓝 (P s), ψ t x = if t = s then 1 else 0 := by
      by_cases he : t = s
      · subst t
        filter_upwards [hOne s] with x hx
        simpa only [ite_true] using hx
      · have hn : P s ∉ tsupport (ψ t) := by
          intro hbad
          exact Set.disjoint_left.mp (hdis s t (fun hst ↦ he hst.symm))
            (Metric.mem_closedBall_self hρ.le) (hSupp t hbad)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with x hx
        change ψ t x = 0 at hx
        simpa only [ite_eq_right he] using hx
    filter_upwards [Filter.eventually_all.mpr heach] with x hx
    have hsum : ∑ t : I, ψ t x = 1 := by
      simp only [hx,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [Fintype.sum_prod_type] at hsum
    simpa [Fintype.sum_bool,ψ] using hsum
  obtain ⟨R,hR,hKR⟩ :=
    K.1.isCompact.isBounded.subset_ball_lt 0 (0 : Ambient d)
  let B0 : ContDiffBump (0 : Ambient d) :=
    { rIn := R
      rOut := R+1
      rIn_pos := hR
      rIn_lt_rOut := lt_add_of_pos_right _ zero_lt_one }
  let χoff : Ambient d → ℝ := fun x ↦ B0 x * (1 - ∑ i, (χ i x + χ i (-x)))
  have hoff (s : I) : P s ∉ tsupport χoff := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hNear s] with x hx
    simp [χoff,hx]
  refine ⟨χ,χoff,?_,?_,?_,?_,B0.hasCompactSupport.mul_right,?_,?_⟩
  · intro i
    refine ⟨(B i).contDiff,(B i).hasCompactSupport,?_,hOne (i,true)⟩
    intro x hx
    apply hrU i
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hSupp (i,true) hx)).trans_lt (hsm i))
  · intro i j hij
    exact (hdis (i,true) (j,true) (fun e ↦ hij (congrArg Prod.fst e))).mono
      (hSupp (i,true)) (hSupp (j,true))
  · intro i j
    have hne : ((i,true) : I) ≠ (j,false) := by
      intro e
      exact Bool.noConfusion (congrArg Prod.snd e)
    exact (hdis (i,true) (j,false) hne).mono (hSupp (i,true)) (hSupp (j,false))
  · exact B0.contDiff.mul (contDiff_const.sub
      (ContDiff.sum (s := Finset.univ) (fun i _ ↦
        (B i).contDiff.add ((B i).contDiff.comp contDiff_neg))))
  · intro i
    constructor
    · rw [hlower i]
      exact hoff (creaseOppositeSection i,false)
    · exact hoff (i,true)
  · intro x hx
    have hB0 : B0 x = 1 := B0.one_of_mem_closedBall (Metric.ball_subset_closedBall (hKR hx))
    change B0 x * (1 - ∑ i, (χ i x + χ i (-x))) + (∑ i, (χ i x + χ i (-x))) = 1
    rw [hB0]
    ring

end TuranConvex
