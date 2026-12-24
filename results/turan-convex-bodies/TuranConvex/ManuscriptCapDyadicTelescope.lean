module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Set
open scoped BigOperators Topology ContDiff
namespace TuranConvex

/-- Broad cutoff equal to one for w≤1 and zero for w≥9/8. The outer
physical scale 2/3 then keeps every active cap annulus within 3/4. -/
@[expose] public noncomputable def manuscriptCapDyadicBaseCutoff (w : ℝ) : ℝ :=
  1-Real.smoothTransition (8*(w-1))

/-- Fixed annular amplitude of the literal dyadic telescoping partition. -/
@[expose] public noncomputable def manuscriptCapDyadicAnnularCutoff (w : ℝ) : ℝ :=
  manuscriptCapDyadicBaseCutoff w-manuscriptCapDyadicBaseCutoff (2*w)

public theorem manuscript_cap_dyadic_cutoff_data :
    (∀ w, 0≤manuscriptCapDyadicBaseCutoff w ∧ manuscriptCapDyadicBaseCutoff w≤1) ∧
    (∀ w≤1, manuscriptCapDyadicBaseCutoff w=1) ∧
    (∀ w≥9/8, manuscriptCapDyadicBaseCutoff w=0) ∧
    Antitone manuscriptCapDyadicBaseCutoff ∧
    (∀ n : ℕ, ContDiff ℝ n manuscriptCapDyadicAnnularCutoff) ∧
    tsupport manuscriptCapDyadicAnnularCutoff⊆Icc (1/2) (9/8) := by
  let χ := manuscriptCapDyadicBaseCutoff
  let a := manuscriptCapDyadicAnnularCutoff
  have hBound (w : ℝ) : 0≤χ w ∧ χ w≤1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
     sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hLeft (w : ℝ) (hw : w≤1) : χ w=1 := by
    unfold χ manuscriptCapDyadicBaseCutoff
    rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hw]),sub_zero]
  have hRight (w : ℝ) (hw : 9/8≤w) : χ w=0 := by
    unfold χ manuscriptCapDyadicBaseCutoff
    rw [Real.smoothTransition.one_of_one_le (by linarith only [hw]),sub_self]
  have hAnti : Antitone χ := by
    intro x y hxy
    apply sub_le_sub_left
    exact Real.smoothTransition.monotone (by linarith only [hxy])
  have hSmooth (n : ℕ) : ContDiff ℝ n χ :=
    contDiff_const.sub ((Real.smoothTransition.contDiff (n := (n:ℕ∞))).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  refine ⟨hBound,hLeft,hRight,hAnti,fun n => (hSmooth n).sub
    ((hSmooth n).comp (contDiff_const.mul contDiff_id)),?_⟩
  apply closure_minimal _ isClosed_Icc
  intro w hw
  by_contra h
  apply hw
  change χ w-χ (2*w)=0
  by_cases h₁ : w<1/2
  · rw [hLeft w (by linarith only [h₁]),hLeft _ (by linarith only [h₁]),sub_self]
  · have h₂ : 9/8<w := lt_of_not_ge (fun ht => h ⟨le_of_not_gt h₁,ht⟩)
    rw [hRight w h₂.le,hRight _ (by linarith only [h₂]),sub_self]

/-- Physical telescope on every positive transverse radius. The finite
partial cutoffs are nonnegative and bounded by one, and converge to
the broad cutoff. This is the gate needed for the true measured
dominated-convergence passage rather than a formal infinite sum. -/
public theorem manuscript_cap_dyadic_telescope
    (ρ : ℝ) (hρ : 0<ρ) :
    let R := fun j : ℕ => (2/3:ℝ)*(1/2:ℝ)^j
    let T := fun N : ℕ => ∑ j ∈ Finset.range N, manuscriptCapDyadicAnnularCutoff (ρ/R j)
    (∀ N, T N=manuscriptCapDyadicBaseCutoff (ρ/R 0)-manuscriptCapDyadicBaseCutoff (ρ/R N)) ∧
    (∀ N, 0≤T N ∧ T N≤1) ∧
    Tendsto T atTop (𝓝 (manuscriptCapDyadicBaseCutoff (ρ/R 0))) := by
  intro R T
  obtain ⟨hBound,_,hRight,hAnti,_,_⟩ := manuscript_cap_dyadic_cutoff_data
  let χ := manuscriptCapDyadicBaseCutoff
  have hR (j : ℕ) : 0<R j := mul_pos (by norm_num) (pow_pos (by norm_num) _)
  have hStep (j : ℕ) : ρ/R (j+1)=2*(ρ/R j) := by
    have hEq : R (j+1)=R j/2 := by
      change (2/3:ℝ)*(1/2:ℝ)^(j+1)=((2/3:ℝ)*(1/2:ℝ)^j)/2
      rw [pow_succ]
      ring
    rw [hEq]
    field_simp [(hR j).ne']
  have hT (N : ℕ) : T N=χ (ρ/R 0)-χ (ρ/R N) := by
    induction N with
    | zero => simp only [T,Finset.range_zero,Finset.sum_empty,sub_self]
    | succ N ih =>
      change (∑ j ∈ Finset.range (N+1), manuscriptCapDyadicAnnularCutoff (ρ/R j))=_
      rw [Finset.sum_range_succ,show (∑ j ∈ Finset.range N,
        manuscriptCapDyadicAnnularCutoff (ρ/R j))=T N from rfl,ih]
      change χ (ρ/R 0)-χ (ρ/R N)+(χ (ρ/R N)-χ (2*(ρ/R N)))=_
      rw [← hStep N]
      ring
  refine ⟨hT,?_,?_⟩
  · intro N
    have hNonneg : ∀ j, 0≤manuscriptCapDyadicAnnularCutoff (ρ/R j) := by
      intro j
      change 0≤χ (ρ/R j)-χ (2*(ρ/R j))
      exact sub_nonneg.mpr (hAnti (by linarith only [div_nonneg hρ.le (hR j).le]))
    have hS : 0≤T N := Finset.sum_nonneg (fun j _ => hNonneg j)
    have hT₁ : T N≤1 := by
      rw [hT]
      exact (sub_le_self _ (hBound _).1).trans (hBound _).2
    exact ⟨hS,hT₁⟩
  · have hRlim : Tendsto R atTop (𝓝 0) := by
      simpa only [R,mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num))
    have hRsmall : ∀ᶠ j in atTop, R j < (8/9:ℝ)*ρ :=
      hRlim.eventually (gt_mem_nhds (mul_pos (by norm_num) hρ))
    have hEventually : T=ᶠ[atTop] (fun _ => χ (ρ/R 0)) := by
      filter_upwards [hRsmall] with j hj
      have hχ : χ (ρ/R j)=0 :=
        hRight _ ((le_div_iff₀ (hR j)).mpr (by linarith only [hj]))
      rw [hT,hχ,sub_zero]
    exact tendsto_const_nhds.congr' hEventually.symm

end TuranConvex
