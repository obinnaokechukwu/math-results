module
public import SharpSparseBases.AlgorithmMachineGridScoreSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open scoped BigOperators
open GridScoreLoop
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

def jobBound (R N T d a:ℕ):ℕ:=R*(T*N)+R*(T*N)^2+ (R*R*d)*(T*T*N)^a

omit [DecidableEq X] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem job_card (a:ℕ):
    Fintype.card (Job X Y b a)=jobBound (Fintype.card X) (Fintype.card Y) (Fintype.card (GridIndex b)) d a := by
  simp [Job,RawIndex,WithinIndex,CrossJobIndex,jobBound,Fintype.card_sum,Fintype.card_prod]
  ring

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem touched_card (q:Job X Y b a):
    (touched q).card≤2*(a+1)*d:=by
  cases q with
  | inl q=>exact (tupleSlots_card q.2.1).trans (by nlinarith)
  | inr q=>
    cases q with
    | inl q=>exact (Finset.card_union_le _ _).trans (by
      have h₁:=tupleSlots_card q.2.1.1
      have h₂:=tupleSlots_card q.2.2.1
      nlinarith)
    | inr q=>exact (crossSlots_card q.2.2.2).trans (by nlinarith)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem den_bound (S:GridSupports Z b) (q:Job X Y b a) (U:ℕ) (hU:0<U)
    (hS:∀s,(S s).card≤U):
    den S q≤U^(2*(a+1)*d):=by
  unfold den
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _s:↥(touched q), U :=Finset.prod_le_prod fun s _=>by simpa using hS s.val
    _ = U^(touched q).card :=by simp
    _ ≤ _ :=Nat.pow_le_pow_right hU (touched_card q)

omit [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem num_le_den (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (q:Job X Y b a):num F S base q≤den S q := by
  unfold num den
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

omit [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem complement_bound (S:GridSupports Z b) (B RT:ℚ) (q:Job X Y b a) (L:ℕ)
    (he:∀q:Job X Y b a,effectiveDen S B RT q≤2^L):
    complement S B RT q≤2^(L*Fintype.card (Job X Y b a)) :=by
  classical
  unfold complement
  calc
    _ ≤ ∏ _j∈Finset.univ.erase q,2^L:=Finset.prod_le_prod fun j _=>he j
    _ = 2^(L*(Finset.univ.erase q).card):=by simp [pow_mul]
    _ ≤ _:=Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (Finset.card_le_univ _))

def scoreWidth (J L:ℕ):ℕ:=(J+1)*L+J+2

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem score_parts_fit (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a L:ℕ)
    (hn:∀q:Job X Y b a,num F S base q*(coefficient B RT q).num.natAbs≤2^L)
    (hd:∀q:Job X Y b a,effectiveDen S B RT q≤2^L):
    let J:=Fintype.card (Job X Y b a)
    let w:=scoreWidth J L
    positivePart F S base B RT a<2^w ∧ negativePart F S base B RT a<2^w := by
  let J:=Fintype.card (Job X Y b a)
  dsimp only
  have hmag (q:Job X Y b a):clearedMag F S base B RT q≤2^((J+1)*L):=by
    unfold clearedMag
    calc
      _ ≤ 2^L*2^(L*J):=Nat.mul_le_mul (hn q) (complement_bound S B RT q L hd)
      _ = _ := by rw [←pow_add]; congr 1; ring
  have hsum:J*2^((J+1)*L)<2^(scoreWidth J L):=by
    have hj:J≤2^J:=Nat.le_of_lt Nat.lt_two_pow_self
    calc
      _ ≤ 2^J*2^((J+1)*L):=Nat.mul_le_mul_right _ hj
      _ = 2^(J+(J+1)*L):=by rw [←pow_add]
      _ < _:=Nat.pow_lt_pow_right (by decide) (by unfold scoreWidth; omega)
  constructor
  · unfold positivePart
    calc
      _ ≤ ∑ _q:Job X Y b a,2^((J+1)*L):=Finset.sum_le_sum fun q _=>by split; exact hmag q; positivity
      _ = J*2^((J+1)*L):=by simp [J]
      _ < _:=hsum
  · unfold negativePart
    calc
      _ ≤ ∑ _q:Job X Y b a,2^((J+1)*L):=Finset.sum_le_sum fun q _=>by split; positivity; exact hmag q
      _ = J*2^((J+1)*L):=by simp [J]
      _ < _:=hsum

end SharpSparseBases.Algorithm.Binary.GridJobs
