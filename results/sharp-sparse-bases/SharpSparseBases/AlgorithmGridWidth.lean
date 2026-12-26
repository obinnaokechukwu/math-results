module
public import SharpSparseBases.AlgorithmScoreWidth
public import SharpSparseBases.AlgorithmGridEvaluate
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

theorem RationalFits_add {u v:ℕ} {x y:ℚ} (hx:RationalFits u x) (hy:RationalFits v y):
    RationalFits (u+v+1) (x+y) := by
  obtain ⟨f,hf,hfw⟩:=hx
  obtain ⟨g,hg,hgw⟩:=hy
  exact ⟨f.add g,by rw [Fraction.value_add,hf,hg],Fraction.add_fits hfw hgw⟩

theorem RationalFits_finset_sum {α:Type} (S:Finset α) (f:α→ℚ) (w:ℕ) (hf:∀a∈S,RationalFits w (f a)):
    RationalFits (S.card*(w+1)) (∑a∈S,f a) := by
  classical
  induction S using Finset.induction with
  | empty=>simpa using RationalFits_zero
  | @insert a s ha ih=>
    have hA:=hf a (Finset.mem_insert_self _ _)
    have hS:=ih (fun x hx=>hf x (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    have hh:=RationalFits_add hA hS
    simpa [Nat.add_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hh

theorem RationalFits_invNat (n:ℕ) : RationalFits n (1/(n:ℚ)) := by
  by_cases hn:n=0
  · simpa [hn] using RationalFits_zero
  · refine ⟨⟨1,n,by omega⟩,by simp [Fraction.value],?_⟩
    exact ⟨by simp;exact Nat.one_le_pow _ _ (by decide),
      (Nat.le_succ n).trans (pow_two_ge_succ n)⟩

theorem RationalFits_one_divNat_pow (n a:ℕ) : RationalFits (n*a) (1/((n:ℚ)^a)) := by
  induction a with
  | zero=>simpa [RationalFits,Fraction.Fits] using (show RationalFits 0 1 from ⟨⟨1,1,by decide⟩,by simp [Fraction.value],by simp [Fraction.Fits]⟩)
  | succ a ih=>
    have hh:=RationalFits_mul ih (RationalFits_invNat n)
    simpa [pow_succ,Nat.mul_add,one_div,mul_comm,mul_left_comm,mul_assoc,mul_inv] using hh

theorem localFiniteMean_indicator_width {I:Type} {α:I→Type} [Fintype I] [DecidableEq I]
    [∀i,DecidableEq (α i)] (F:∀i,Finset (α i)) (S:Finset I)
    (base:SupportAssignment F) (p:SupportAssignment F→Prop) [∀x,Decidable (p x)]
    (N D:ℕ) (hS:S.card≤D) (hF:∀i∈S,(F i).card≤N) :
    RationalFits (D*N) (localFiniteMean F S base fun x=>if p x then 1 else 0) := by
  let M:=Fintype.card (LocalAssignment F S)
  let num:ℕ:=∑ l:LocalAssignment F S,if p (localExtend F S base l) then 1 else 0
  let _ : Nonempty (LocalAssignment F S):=⟨fun i=>base i.val⟩
  have hM:0<M:=Fintype.card_pos
  have hnum:num≤M:=by
    unfold num M
    exact (Finset.sum_le_sum (g:=fun _=>1) fun i _=>by split <;> simp).trans_eq (by simp)
  have hpow:M≤2^(D*N):=by
    have hh:=localFinite_assignments_bound F S N hF
    have hn:N≤2^N:=(Nat.le_succ N).trans (pow_two_ge_succ N)
    refine hh.trans ((Nat.pow_le_pow_left hn _).trans ?_)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by rw [mul_comm D N]; exact Nat.mul_le_mul_left N hS)
  refine ⟨⟨(num:ℤ),M,hM⟩,?_ ,?_⟩
  · unfold Fraction.value localFiniteMean num M
    push_cast
    congr 1
  · exact ⟨by simpa using hnum.trans hpow,hpow⟩

section Grid
variable {d:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type} {X Y:Type}
 [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
 [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem rawEval_width (F:Finset (GridCell X Y Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (N:ℕ) (hN:∀s,(S s).card≤N) :
    RationalFits (Fintype.card X*(Fintype.card (GridIndex b × Y)*(d*N+1)+1))
      (rawEval F S base) := by
  unfold rawEval
  apply RationalFits_finset_sum Finset.univ
  intro x hx
  apply RationalFits_finset_sum Finset.univ
  intro p hp
  exact localFiniteMean_indicator_width S (tupleSlots p.1) base _ N d (tupleSlots_card p.1) (fun s _=>hN s)

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem withinEval_width (F:Finset (GridCell X Y Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (N:ℕ) (hN:∀s,(S s).card≤N) :
    RationalFits (Fintype.card X*(Fintype.card ((GridIndex b × Y) × (GridIndex b × Y))*(2*d*N+1)+1))
      (withinEval F S base) := by
  unfold withinEval
  apply RationalFits_finset_sum Finset.univ
  intro x hx
  apply RationalFits_finset_sum Finset.univ
  intro p hp
  have h := (Finset.card_union_le (tupleSlots p.1.1) (tupleSlots p.2.1)).trans
    (Nat.add_le_add (tupleSlots_card p.1.1) (tupleSlots_card p.2.1))
  exact localFiniteMean_indicator_width S _ base _ N (2*d) (by omega) (fun s _=>hN s)

omit [Fintype X] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem crossEval_width (F:Finset (GridCell X Y Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (N a:ℕ) (hN:∀s,(S s).card≤N) (x x':X) (i:Fin d) :
    RationalFits (Fintype.card (Fin a→CrossIndex b Y)*(2*a*d*N+1))
      (crossEval F S base x x' i a) := by
  unfold crossEval
  apply RationalFits_finset_sum Finset.univ
  intro p hp
  exact localFiniteMean_indicator_width S _ base _ N (2*a*d) (crossSlots_card p) (fun s _=>hN s)

def gridScoreWidth (d R L Y N a B RT:ℕ) : ℕ :=
  R*(L*Y*(d*N+1)+1)+R*(L*Y*(L*Y)*(2*d*N+1)+1)+1+
    (RT+R*(R*(d*((L*L*Y)^a*(2*a*d*N+1)+B*a+1)+1)+1))+1

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem gridEvaluate_width (F:Finset (GridCell X Y Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (N a B RT:ℕ) (hN:∀s,(S s).card≤N) :
    RationalFits (gridScoreWidth d (Fintype.card X) (Fintype.card (GridIndex b))
      (Fintype.card Y) N a B RT)
      (gridEvaluate F S base a ((B:ℚ)^a) (RT:ℚ)) := by
  let R:=Fintype.card X
  let L:=Fintype.card (GridIndex b)
  let Yc:=Fintype.card Y
  let cw:ℕ:=(L*L*Yc)^a*(2*a*d*N+1)+B*a
  have hc (x x':X) (i:Fin d):
      RationalFits cw (if x≠x' then crossEval F S base x x' i a/(B:ℚ)^a else 0) := by
    split
    · have hh:=crossEval_width F S base N a hN x x' i
      have hq:RationalFits ((L*L*Yc)^a*(2*a*d*N+1)) (crossEval F S base x x' i a):=by
        simpa [L,Yc,Fintype.card_fun,Fintype.card_prod,mul_assoc] using hh
      have h:=RationalFits_mul hq (RationalFits_one_divNat_pow B a)
      simpa [cw,div_eq_mul_inv] using h
    · exact RationalFits_mono (Nat.zero_le _) RationalFits_zero
  have hsum : RationalFits (R*(R*(d*(cw+1)+1)+1))
     (∑x:X,∑x':X,∑i:Fin d,if x≠x' then crossEval F S base x x' i a/(B:ℚ)^a else 0) := by
    simpa [R] using (RationalFits_finset_sum (Finset.univ:Finset X)
      (fun x=>∑x':X,∑i:Fin d,if x≠x' then crossEval F S base x x' i a/(B:ℚ)^a else 0)
      (R*(d*(cw+1)+1)) (fun x _=>by
        apply RationalFits_finset_sum
        intro x' hx'
        simpa using (RationalFits_finset_sum (Finset.univ:Finset (Fin d)) _ cw (fun i _=>hc x x' i))))
  have hpen:=RationalFits_mul (RationalFits_nat RT) hsum
  have hr:=rawEval_width F S base N hN
  have hw:=withinEval_width F S base N hN
  have hh:=RationalFits_add (RationalFits_add hr (RationalFits_neg hw)) (RationalFits_neg hpen)
  simpa [gridScoreWidth,gridEvaluate,R,L,Yc,cw,Fintype.card_prod,sub_eq_add_neg,mul_assoc] using hh

end Grid
end SharpSparseBases.Algorithm
