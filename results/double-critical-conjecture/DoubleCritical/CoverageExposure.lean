module

public import DoubleCritical.IndependentExposure
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coverage (12), before conditioning on the phase-wise sample counts.
The model is a full finite independent product of uniform draws, and the
uncovered event is an actual subset of each representative position's
sample type. The lower bound for the uncovered fraction is proved by
elementary products; no exponential estimate needs to be assumed. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
open Finset

noncomputable section
local instance coverageExposurePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- The elementary union bound in its complementary product form. -/
theorem one_sub_sum_le_prod {I : Type*} [DecidableEq I]
    (K : Finset I) (a : I→ℝ) (h : ∀ i∈K,0≤a i ∧ a i≤1) :
    1-(∑ i∈K,a i) ≤ ∏ i∈K,(1-a i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert i K hi ih =>
    have hii := h i (Finset.mem_insert_self _ _)
    have hk j hj := h j (Finset.mem_insert_of_mem hj)
    have hsum : 0≤∑ j∈K,a j := Finset.sum_nonneg (fun j hj => (hk j hj).1)
    have hnon : 0≤1-a i := by linarith
    have hmul := mul_le_mul_of_nonneg_left (ih hk) hnon
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    nlinarith [mul_nonneg hii.1 hsum]

/-- For x≤1/2, (1−x/3)^4≤1−x. This is a direct algebraic
replacement for the manuscript's calculus bound 1−x≥exp(−2x);
it gives a stronger lower estimate than needed for θ≥1/100. -/
theorem quarter_product_factor (x : ℝ) (hx : 0≤x) (hh : x≤1/2) :
    (1-x/3)^4≤1-x := by
  have h₁ : 0≤x*(1-2*x) := mul_nonneg hx (by linarith)
  have h₂ : 0≤x^3*(12-x) := mul_nonneg (pow_nonneg hx _) (by linarith)
  nlinarith

/-- Actual uncovered fraction θ in each position, a product across
phases. Conditions are exactly the numerical restrictions of §6.5:
sum a_pi/s≤10/9, each a_pi/s≤35/36. -/
theorem uncovered_theta {I : Type*} [DecidableEq I] (K : Finset I) (a : I→ℝ)
    (h : ∀ i∈K,0≤a i ∧ a i≤35/36)
    (hs : (∑ i∈K,a i)≤10/9) : (1:ℝ)/100 ≤ ∏ i∈K,(1-a i) := by
  by_cases small : ∀ i∈K,a i≤1/2
  · have hp := one_sub_sum_le_prod K (fun i => a i/3)
      (fun i hi => ⟨by linarith [(h i hi).1],by linarith [(h i hi).2]⟩)
    have hconst : (17:ℝ)/27 ≤ ∏ i∈K,(1-a i/3) := by
      have hsum : (∑ i∈K,a i/3) = (∑ i∈K,a i)/3 := by
        simp only [div_eq_mul_inv,Finset.sum_mul]
      rw [hsum] at hp
      linarith
    have hnon : ∀ i∈K,0≤(1-a i/3)^4 := fun i hi =>
      pow_nonneg (by linarith [(h i hi).2]) _
    have hprod : (∏ i∈K,(1-a i/3)^4)≤∏ i∈K,(1-a i) :=
      Finset.prod_le_prod₀ hnon (fun i hi => quarter_product_factor _ (h i hi).1 (small i hi))
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17/27) hconst 4
    rw [Finset.prod_pow] at hprod
    exact (by norm_num : (1:ℝ)/100≤(17/27)^4).trans (hpow.trans hprod)
  · push Not at small
    obtain ⟨i,hi,hl⟩ := small
    have hs' : ∑ j∈K.erase i,a j ≤ (10:ℝ)/9-1/2 := by
      rw [←Finset.sum_erase_add K a hi] at hs
      linarith
    have hp := one_sub_sum_le_prod (K.erase i) a (fun j hj =>
      ⟨(h j (Finset.mem_of_mem_erase hj)).1,
        by linarith [(h j (Finset.mem_of_mem_erase hj)).2]⟩)
    have hrest : (7:ℝ)/18≤∏ j∈K.erase i,(1-a j) := by linarith
    have hfirst : (1:ℝ)/36≤1-a i := by linarith [(h i hi).2]
    rw [← Finset.prod_erase_mul K (fun j => 1-a j) hi]
    calc
      _ ≤ ((7:ℝ)/18)*(1/36) := by norm_num
      _ ≤ _ := mul_le_mul hrest hfirst (by norm_num)
        (by linarith [hrest])

/-- Actual uncovered-position indicator, encoded as a real 0/1 number. -/
def exposedIndicator {Ω : Type*} (U : Finset Ω) (x : Ω) : ℝ :=
  if x∈U then 1 else 0

def uncoveredNumber {Ω : Type*} {N : ℕ} (U : Finset Ω) (w : Fin N→Ω) : ℝ :=
  ∑ i,exposedIndicator U (w i)

def coverageFailure {Ω : Type*} [Fintype Ω] {N : ℕ} (U : Finset Ω) (t : ℝ) :
    Finset (Fin N→Ω) :=
  Finset.univ.filter (fun w => uncoveredNumber U w≤t)

/-- Moment generating sum of the independent finite product, with exact
literal uncovered indicators. -/
theorem uncovered_mgf {Ω : Type*} [Fintype Ω] (U : Finset Ω) (N : ℕ) :
    (∑ w : Fin N→Ω, Real.exp (-uncoveredNumber U w)) =
      ((∑ x : Ω,Real.exp (-exposedIndicator U x)))^N := by
  have he (w : Fin N→Ω) : Real.exp (-uncoveredNumber U w)=
      ∏ i,Real.exp (-exposedIndicator U (w i)) := by
    rw [uncoveredNumber,←Finset.sum_neg_distrib,Real.exp_sum]
  simp_rw [he]
  exact (Fintype.sum_pow (fun x : Ω => Real.exp (-exposedIndicator U x)) N).symm

/-- Single-position transform; exp(-1)≤1/2. The cardinality membership
is exactly the uncovered event, so θ≥1/100 gives a quantitative bound
without an assumed independence of different global bad events. -/
theorem uncovered_one_mgf_bound {Ω : Type*} [Fintype Ω] (U : Finset Ω)
    (h : (Fintype.card Ω:ℝ)/100≤(U.card:ℝ)) :
    (∑ x : Ω,Real.exp (-exposedIndicator U x)) ≤
      (Fintype.card Ω:ℝ)*Real.exp (-1/200) := by
  have he : Real.exp (-1:ℝ)≤1/2 := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp (1:ℝ)])
  have hlo : (0:ℝ)≤Fintype.card Ω := by positivity
  have hall : ∀ x : Ω,Real.exp (-exposedIndicator U x) ≤
      if x∈U then (1:ℝ)/2 else 1 := by
    intro x
    by_cases hx : x∈U
    · simpa only [exposedIndicator,ite_eq_left hx] using he
    · simp [exposedIndicator,hx]
  have hs := Finset.sum_le_sum (s:= (Finset.univ : Finset Ω)) (fun x _ => hall x)
  have hc : (∑ x : Ω,if x∈U then (1:ℝ)/2 else 1) =
      (Fintype.card Ω:ℝ)-(U.card:ℝ)/2 := by
    have hf : (Finset.univ.filter (fun x : Ω => x∈U)) = U := by
      ext x
      simp
    have hpoint (x : Ω) : (if x∈U then (1:ℝ)/2 else 1) =
        1-(if x∈U then (1:ℝ)/2 else 0) := by
      by_cases hx : x∈U
      · simp only [ite_eq_left hx]
        norm_num
      · simp only [ite_eq_right hx,sub_zero]
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib,←Finset.sum_filter,hf]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    ring
  rw [hc] at hs
  calc
    _ ≤ _ := hs
    _ ≤ (Fintype.card Ω:ℝ)*(1-1/200) := by linarith
    _ ≤ _ := by
      simpa only [neg_div] using
        mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (x:=(1/200:ℝ))) hlo

/-- Exact finite count form of the exponential coverage bound before the
conditioning. For N=3pM and t=2000p this equals the exponential factor
in (12). The later conditioning on exact binomial counts is separate. -/
theorem coverage_tail_count {Ω : Type*} [Fintype Ω]
    (U : Finset Ω) (N : ℕ) (t : ℝ)
    (h : (Fintype.card Ω:ℝ)/100≤(U.card:ℝ)) :
    ((coverageFailure (N:=N) U t).card:ℝ) ≤
      (Fintype.card Ω:ℝ)^N * Real.exp (t-N/200) := by
  let B := coverageFailure (N:=N) U t
  have hl (w : Fin N→Ω) (hw : w∈B) : Real.exp (-t) ≤
      Real.exp (-uncoveredNumber U w) := Real.exp_le_exp.mpr (by
        have ht := (Finset.mem_filter.mp hw).2
        linarith)
  have hm := Finset.sum_le_sum hl
  have hn : (∑ w∈B,Real.exp (-uncoveredNumber U w)) ≤
      ∑ w : Fin N→Ω,Real.exp (-uncoveredNumber U w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
      (Real.exp_pos _).le)
  have hb : (B.card:ℝ)*Real.exp (-t)≤
      ((∑ x : Ω,Real.exp (-exposedIndicator U x)))^N := by
    rw [← uncovered_mgf]
    simpa using hm.trans hn
  have hpow := pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (uncovered_one_mgf_bound U h) N
  rw [mul_pow,←Real.exp_natCast_mul] at hpow
  apply (le_of_mul_le_mul_right (a:=Real.exp (-t)) ?_ (Real.exp_pos _))
  calc
    _ ≤ _ := hb.trans hpow
    _ = ((Fintype.card Ω:ℝ)^N*Real.exp (t-(N:ℝ)/200))*Real.exp (-t) := by
      rw [mul_assoc,←Real.exp_add]
      congr 2
      ring

end

end DoubleCritical.FiniteExposure
