module
public import Erdos1189.PackingNames
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
open scoped BigOperators
namespace Erdos1189

variable {α : Type*} [DecidableEq α]

/-- Weighted enumeration of every subset, by the actual product formula. -/
theorem weighted_powerset (S : Finset α) (x : ℝ) :
    ∑ A∈S.powerset,x^A.card=(1+x)^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha,Finset.card_insert_of_notMem ha,pow_succ]
    have he : (∑ A∈S.powerset,x^(insert a A).card)= (∑ A∈S.powerset,x^A.card)*x := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A hA
      rw [Finset.card_insert_of_notMem (fun h=>ha ((Finset.mem_powerset.mp hA) h)),pow_succ]
    rw [he,ih]
    ring

/-- With at most 4L/t available names, the at-most-L subsets have at most
(4e/t)^L possibilities. A weighted binomial argument avoids rounding. -/
theorem named_subset_count (S : Finset α) (L : ℕ) (t : ℝ)
    (ht : 0<t) (ht1 : t≤1) (hN : (S.card:ℝ)*t≤4*(L:ℝ)) :
    ((S.powerset.filter fun A=>A.card≤L).card:ℝ) ≤ (4*Real.exp 1/t)^L := by
  classical
  let x : ℝ := t/4
  have hx : 0<x := by dsimp [x]; positivity
  have hx1 : x≤1 := by dsimp [x]; linarith
  let F := S.powerset.filter fun A=>A.card≤L
  have hLo : (F.card:ℝ)*x^L ≤ ∑ A∈F,x^A.card := by
    simpa using (Finset.sum_le_sum (s:=F) (f:=fun _=>x^L) (g:=fun A=>x^A.card)
      fun A hA=>pow_le_pow_of_le_one hx.le hx1 (Finset.mem_filter.mp hA).2)
  have hUp : (∑ A∈F,x^A.card)≤∑ A∈S.powerset,x^A.card := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun A _ _=>by positivity)
  have hExp : (1+x)^S.card≤(Real.exp 1)^L := by
    calc
      (1+x)^S.card ≤ (Real.exp x)^S.card := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) _
      _ = Real.exp (x*(S.card:ℝ)) := (Real.exp_mul_natCast x _).symm
      _ ≤ Real.exp (L:ℝ) := Real.exp_le_exp.mpr (by dsimp [x]; linarith)
      _ = (Real.exp 1)^L := by rw [← Real.exp_mul_natCast,one_mul]
  have h : (F.card:ℝ) ≤ (Real.exp 1 / x)^L := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hx _)).mpr (hLo.trans (hUp.trans ((weighted_powerset S x).le.trans hExp)))
  have he : Real.exp 1/x=4*Real.exp 1/t := by
    dsimp [x]
    field_simp
  rw [he] at h
  exact h

end Erdos1189
