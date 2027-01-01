module

public import DoubleCritical.AppendixAConstants
public import DoubleCritical.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Revised §2.1 and §6 local and global numerical budgets.
There is only one cube dimension N. The local R is the number of free
directions, not a number of graph copies. -/

@[expose] public section
namespace DoubleCritical.V2

open ExplicitConstants

def directFreeWidth (b j : ℕ) : ℕ := 1+b*(6*j+2)

def directTargetBound (N n h : ℕ) : ℕ := N*n^2+2^h

/-- Exponential room for a finite target list whose size grows linearly
with the number of actual factors. Avoid evaluating graph-size powers. -/
theorem three_square_le_two_pow (u : ℕ) (hu : 8≤u) :
    3*u*u≤2^u := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hu
  induction a with
  | zero => decide
  | succ a ih =>
    simp only [Nat.add_succ,pow_succ]
    have hstep : 3*(8+a+1)*(8+a+1)≤(3*(8+a)*(8+a))*2 := by
      nlinarith
    exact hstep.trans (Nat.mul_le_mul_right 2 (ih (Nat.le_add_right 8 a)))

/-- The same local width works at two consecutive dimensions. This uses
Nn²+2^h, not the larger square of the whole old join. -/
theorem exists_direct_consecutive_dimensions (R n h : ℕ) :
    ∃ N : ℕ,3≤N ∧ 2*R≤N ∧
      directTargetBound N n h<2^(N-2*R) ∧
      directTargetBound (N+1) n h<2^(N+1-2*R) := by
  let u := 2*R+n^2+2^h+8
  let N := 2*R+u
  have hu : 8≤u := Nat.le_add_left 8 _
  have hn : n^2≤u :=
    (Nat.le_add_left (n^2) (2*R)).trans
      ((Nat.le_add_right _ (2^h)).trans (Nat.le_add_right _ 8))
  have hh : 2^h≤u :=
    (Nat.le_add_left (2^h) (2*R+n^2)).trans (Nat.le_add_right _ 8)
  have hR1 : 2*R+1≤u :=
    Nat.add_le_add ((Nat.le_add_right (2*R) (n^2)).trans
      (Nat.le_add_right _ (2^h))) (by decide)
  have hN : N+1≤2*u := by
    calc
      N+1 = (2*R+1)+u := by dsimp [N]; omega
      _ ≤ u+u := Nat.add_le_add_right hR1 u
      _ = 2*u := by omega
  have hR : 2*R≤N := by dsimp [N]; omega
  have hN3 : 3≤N := by dsimp [N]; omega
  have hL : directTargetBound (N+1) n h<3*u*u := by
    unfold directTargetBound
    have hm := Nat.mul_le_mul hN hn
    nlinarith only [hm,hh,hu]
  have he : N-2*R=u := by dsimp [N]; omega
  have he' : N+1-2*R=u+1 := by dsimp [N]; omega
  refine ⟨N,hN3,hR,?_,?_⟩
  · rw [he]
    exact lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ N)) _)
      (hL.trans_le (three_square_le_two_pow u hu))
  · rw [he']
    exact hL.trans_le ((three_square_le_two_pow u hu).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ u)))

/-- The manuscript's fixed numerical choice. j=300 is a valid uniform
upper width; the minimal per-target ceil-log choice can only be smaller. -/
def directN96 : ℕ := 2^100
def directB96 : ℕ := 4*P96+12
def directR96 : ℕ := directFreeWidth directB96 300

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
theorem direct96_numeric_budget :
    (n96+3)*(directB96+4)≤2^300 ∧
    directR96<2^90 ∧ 3≤directN96 ∧ 2*directR96≤directN96 ∧
    directN96*n96^2<2^530 ∧
    (directN96+1)*n96^2<2^531 ∧
    531≤directN96-2*directR96 := by decide

private theorem direct_pow_budget_from_bound (L A m e : ℕ)
    (hL : L ≤ A) (hA : A < 2^m) (he : m ≤ e) : L < 2^e :=
  lt_of_lt_of_le (lt_of_le_of_lt hL hA)
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he)

set_option exponentiation.threshold 1024 in
theorem direct96_target_budget
    (L : ℕ) (hL : L≤directN96*n96^2) :
    L<2^(directN96-2*directR96) := by
  obtain ⟨_,_,_,_,h₁,_,h₂⟩ := direct96_numeric_budget
  have hexp : 530 ≤ directN96-2*directR96 := (by decide : 530≤531).trans h₂
  exact direct_pow_budget_from_bound L (directN96*n96^2) 530
    (directN96-2*directR96) hL h₁ hexp

set_option exponentiation.threshold 1024 in
theorem direct96_next_target_budget
    (L : ℕ) (hL : L≤(directN96+1)*n96^2) :
    L<2^(directN96+1-2*directR96) := by
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := direct96_numeric_budget
  have hexp : 531 ≤ directN96+1-2*directR96 :=
    h₂.trans (Nat.sub_le_sub_right (Nat.le_succ directN96) (2*directR96))
  exact direct_pow_budget_from_bound L ((directN96+1)*n96^2) 531
    (directN96+1-2*directR96) hL h₁ hexp

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
theorem direct96_chromatic_constants :
    directN96*t96+1=kStar ∧ kStar<2^254 ∧
    (directN96+1)*t96+1<2^256 ∧
    (directN96*t96+1-1)*((directN96+1)*t96+1)<2^512 := by decide

end DoubleCritical.V2
