module

public import DoubleCritical.PrivateCover.GreedyArithmetic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Basic

/-!
# Deterministic greedy blocking, exact finite incidence argument

Source Lemma 3.1, greedy paragraph. For an actual finite family of
nonempty sets of density at least 1/8, use a point meeting at least 1/8
of the remaining sets, established by double counting, not an assumed
oracle. The iterative bound and final integral-zero conclusion are
separate from the later count of all affine flats.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover

open scoped BigOperators
variable {A V : Type*} [DecidableEq A] [DecidableEq V] [Fintype V] [Nonempty V]

omit [DecidableEq A] [Nonempty V] in
/-- Count family-point incidences in the two orders. -/
theorem sum_hits_eq (F : Finset A) (S : A→Finset V) :
    (∑ v : V, (F.filter (fun a => v∈S a)).card) =
      ∑ a∈F, (S a).card := by
  classical
  calc
    (∑ v : V, (F.filter (fun a => v∈S a)).card) =
      ∑ v : V, ∑ a∈F, if v∈S a then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ a∈F, ∑ v : V, if v∈S a then 1 else 0 := Finset.sum_comm
    _ = ∑ a∈F, (S a).card := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.card_eq_sum_ones]

omit [DecidableEq A] in
/-- If each family member has at least 1/8 of the universe, some point
meets at least 1/8 of the current family. -/
theorem exists_greedy_point (F : Finset A) (S : A→Finset V)
    (hS : ∀ a∈F, Fintype.card V ≤ 8*(S a).card) :
    ∃ v : V, F.card ≤ 8*(F.filter (fun a => v∈S a)).card := by
  classical
  by_contra h
  have hsmall (v : V) : 8*(F.filter (fun a => v∈S a)).card<F.card :=
    Nat.lt_of_not_ge (fun hle => h ⟨v,hle⟩)
  have hlt :
      (∑ v : V, 8*(F.filter (fun a => v∈S a)).card) <
        ∑ _v : V, F.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hsmall v)
  have hge :
      (∑ _a∈F,Fintype.card V) ≤ ∑ a∈F,8*(S a).card :=
    Finset.sum_le_sum hS
  rw [← Finset.mul_sum,sum_hits_eq] at hlt
  rw [← Finset.mul_sum] at hge
  have hconst₁ : (∑ _a∈F,Fintype.card V)=F.card*Fintype.card V :=
    Finset.sum_const_nat (fun _ _ => rfl)
  have hconst₂ : (∑ _v : V,F.card)=Fintype.card V*F.card := by
    rw [Finset.sum_const_nat (fun _ _ => rfl),Finset.card_univ]
  rw [hconst₁] at hge
  rw [hconst₂] at hlt
  exact (not_lt_of_ge (by simpa only [Nat.mul_comm (Fintype.card V) F.card] using hge)) hlt

/-- The residual family consists of precisely those sets with no selected
point in common. -/
def residualFamily (F : Finset A) (S : A→Finset V) (D : Finset V) :
    Finset A :=
  F.filter (fun a => Disjoint D (S a))

omit [DecidableEq A] [Fintype V] [Nonempty V] in
theorem residual_insert (F : Finset A) (S : A→Finset V) (v : V)
    (D : Finset V) :
    residualFamily F S (insert v D) =
      residualFamily (F.filter (fun a => v∉S a)) S D := by
  ext a
  constructor
  · intro ha
    obtain ⟨hF,hdis⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hF,?_⟩,?_⟩
    · exact Finset.disjoint_left.mp hdis (Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mpr (fun x hx =>
        Finset.disjoint_left.mp hdis (Finset.mem_insert_of_mem hx))
  · intro ha
    obtain ⟨ha',hD⟩ := Finset.mem_filter.mp ha
    obtain ⟨hF,hv⟩ := Finset.mem_filter.mp ha'
    refine Finset.mem_filter.mpr ⟨hF,Finset.disjoint_left.mpr ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv
    · exact Finset.disjoint_left.mp hD hx

omit [DecidableEq A] in
/-- Actual iterative greedy selection, exact scaled count after n steps.
A point already selected is not counted twice in D. No enumeration or
floating-point approximation of the recurrence is used. -/
theorem greedy_iterate (n : ℕ) (F : Finset A) (S : A→Finset V)
    (hS : ∀ a∈F,Fintype.card V ≤ 8*(S a).card) :
    ∃ D : Finset V, D.card≤n ∧
      8^n*(residualFamily F S D).card ≤ 7^n*F.card := by
  classical
  induction n generalizing F with
  | zero =>
    exact ⟨∅,by simp,by simp [residualFamily]⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := exists_greedy_point F S hS
    let F' := F.filter (fun a => v∉S a)
    have hF' : ∀ a∈F',Fintype.card V≤8*(S a).card :=
      fun a ha => hS a (Finset.mem_filter.mp ha).1
    obtain ⟨D,hD,hR⟩ := ih F' hF'
    have hpartition := Finset.card_filter_add_card_filter_not (s := F) (fun a => v∈S a)
    have hstep : 8*F'.card≤7*F.card := by
      change (F.filter (fun a => v∈S a)).card+F'.card=F.card at hpartition
      omega
    refine ⟨insert v D, (Finset.card_insert_le _ _).trans (by omega),?_⟩
    rw [residual_insert]
    change 8^(n+1)*(residualFamily F' S D).card ≤ 7^(n+1)*F.card
    calc
      8^(n+1)*(residualFamily F' S D).card =
          8*(8^n*(residualFamily F' S D).card) := by rw [pow_succ]; ac_rfl
      _ ≤ 8*(7^n*F'.card) := Nat.mul_le_mul_left _ hR
      _ = 7^n*(8*F'.card) := by ac_rfl
      _ ≤ 7^n*(7*F.card) := Nat.mul_le_mul_left _ hstep
      _ = 7^(n+1)*F.card := by rw [pow_succ]; ac_rfl

omit [DecidableEq A] in
/-- Exact conclusion applied to a family of ≤2^(6j+3) members:
there is a hitting set of at most 48j points. The affine family size
and density facts will instantiate the hypotheses without assumptions
in the completed Lemma 3.1. -/
theorem greedy_hit (j : ℕ) (hj : 3≤j) (F : Finset A) (S : A→Finset V)
    (hS : ∀ a∈F,Fintype.card V≤8*(S a).card)
    (hF : F.card≤2^(6*j+3)) :
    ∃ D : Finset V, D.card≤48*j ∧ ∀ a∈F,∃ v∈D,v∈S a := by
  obtain ⟨D,hD,hR⟩ := greedy_iterate (48*j) F S hS
  have hbound : (residualFamily F S D).card*8^(48*j) ≤
      2^(6*j+3)*7^(48*j) := by
    calc
      (residualFamily F S D).card*8^(48*j) =
          8^(48*j)*(residualFamily F S D).card := Nat.mul_comm _ _
      _ ≤ 7^(48*j)*F.card := hR
      _ ≤ 7^(48*j)*2^(6*j+3) := Nat.mul_le_mul_left _ hF
      _ = _ := Nat.mul_comm _ _
  have hz := greedy_residual_zero j _ hj hbound
  refine ⟨D,hD,?_⟩
  intro a ha
  apply Finset.not_disjoint_iff.mp
  intro hd
  have hmem : a∈residualFamily F S D := Finset.mem_filter.mpr ⟨ha,hd⟩
  have he : residualFamily F S D=∅ := Finset.card_eq_zero.mp hz
  rw [he] at hmem
  exact Finset.notMem_empty a hmem

end DoubleCritical.PrivateCover
