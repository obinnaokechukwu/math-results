module
public import SharpSparseBases.AlgorithmMachineGridScoreBounds
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open scoped BigOperators
universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]
omit [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem term_bound_from_support (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (q:Job X Y b a) (p c:ℕ)
    (hS:∀s,(S s).card≤2^p)
    (hnum:(coefficient B RT q).num.natAbs≤2^c)
    (hden:(coefficient B RT q).den≤2^c):
    num F S base q*(coefficient B RT q).num.natAbs≤2^(p*(2*(a+1)*d)+c) ∧
      effectiveDen S B RT q≤2^(p*(2*(a+1)*d)+c) := by
  have hd:=den_bound S q (2^p) (by positivity) hS
  rw [←pow_mul] at hd
  constructor
  · calc
      _ ≤ 2^(p*(2*(a+1)*d))*2^c:=Nat.mul_le_mul ((num_le_den F S base q).trans hd) hnum
      _ = _ :=by rw [pow_add]
  · unfold effectiveDen
    calc
      _ ≤ 2^(p*(2*(a+1)*d))*2^c:=Nat.mul_le_mul hd hden
      _ = _:=by rw [pow_add]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem source_width_valid (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a p c:ℕ)
    (hS:∀s,(S s).card≤2^p)
    (hnum:∀q:Job X Y b a,(coefficient B RT q).num.natAbs≤2^c)
    (hden:∀q:Job X Y b a,(coefficient B RT q).den≤2^c):
    let J:=Fintype.card (Job X Y b a)
    let L:=p*(2*(a+1)*d)+c
    let w:=scoreWidth J L
    GridScoreLoop.valid w 0 0 (termList F S base B RT a) := by
  dsimp only
  let L:=p*(2*(a+1)*d)+c
  let J:=Fintype.card (Job X Y b a)
  have hn (q:Job X Y b a):num F S base q*(coefficient B RT q).num.natAbs≤2^L:=
    (term_bound_from_support F S base B RT q p c hS (hnum q) (hden q)).1
  have hd (q:Job X Y b a):effectiveDen S B RT q≤2^L:=
    (term_bound_from_support F S base B RT q p c hS (hnum q) (hden q)).2
  obtain ⟨hp,hm⟩:=score_parts_fit F S base B RT a L hn hd
  have hw:2^L<2^(scoreWidth J L):=Nat.pow_lt_pow_right (by decide) (by
    unfold scoreWidth
    have h:=Nat.le_mul_of_pos_left L (by omega : 0<J+1)
    omega)
  exact source_term_valid F S base B RT a (scoreWidth J L) (fun q=>(hn q).trans_lt hw)
    (fun q=>(hd q).trans_lt hw) hp hm

end SharpSparseBases.Algorithm.Binary.GridJobs
