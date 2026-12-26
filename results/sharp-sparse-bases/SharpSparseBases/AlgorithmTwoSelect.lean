module
public import SharpSparseBases.AlgorithmTwoScore
public import SharpSparseBases.AlgorithmGreedy
import Mathlib.Tactic

/-! # Actual two-factor conditional score preservation.
For the proof only, the DP is viewed as an average over words; selection
queries the actual coefficient recurrences on the prefix multiplicities. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {N : ℕ}

def bumpCount (f : Fin N→ℕ) (j : Fin N) : Fin N→ℕ :=
  fun i=>f i+if i=j then 1 else 0

theorem occurrenceCount_cons {l : ℕ} (j : Fin N) (w : Fin l→Fin N) (i : Fin N) :
    occurrenceCount (Fin.cons j w) i = occurrenceCount w i + if i=j then 1 else 0 := by
  classical
  unfold occurrenceCount
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  split <;> simp_all [eq_comm,add_comm]

/-- Count-state recursion of the actual polynomial DP score. -/
def coeffCountScore (rows : List (Fin N→ColumnKind)) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind)))
    (weight : ℚ) (l k : ℕ) (f : Fin N→ℕ) : ℚ :=
  weight*(rows.map fun x=>firstMultiplicityDP l k N f x).sum -
    (pairs.map fun xy=>pairMultiplicityDP l k N f xy.1 xy.2).sum

def completedCountScore (rows : List (Fin N→ColumnKind)) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind)))
    (weight : ℚ) (k : ℕ) (f : Fin N→ℕ) : ℚ :=
  weight*(rows.map fun x=>(expansionCoeff (List.ofFn fun j=>multiplicityW (x j) (f j)) [k-1]:ℚ)).sum -
    (pairs.map fun xy=>(expansionCoeff (List.ofFn fun j=>multiplicityW (xy.1 j) (f j)) [k-1]:ℚ)*
      (expansionCoeff (List.ofFn fun j=>multiplicityW (xy.2 j) (f j)) [k-1]:ℚ)).sum

private theorem sum_list_interchange {A : Type} [Fintype A] {B : Type} (xs : List B) (g : A→B→ℚ) :
    (xs.map fun x=>∑ a,g a x).sum=∑ a,(xs.map (g a)).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,Finset.sum_add_distrib]

private theorem list_sum_div {A : Type} (xs : List A) (g : A→ℚ) (d : ℚ) :
    (xs.map fun x=>g x/d).sum=(xs.map g).sum/d := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,add_div]

theorem coeffCountScore_mean (hN : 0<N) (rows : List (Fin N→ColumnKind))
    (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight : ℚ) (l k : ℕ) (f : Fin N→ℕ) :
    coeffCountScore rows pairs weight l k f =
      (∑ w : Fin l→Fin N,completedCountScore rows pairs weight k (fun i=>f i+occurrenceCount w i))/(N:ℚ)^l := by
  unfold coeffCountScore
  simp_rw [firstMultiplicityDP_expectation hN,pairMultiplicityDP_expectation hN,list_sum_div,sum_list_interchange]
  unfold completedCountScore
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,sub_div]
  ring

theorem coeffCountScore_average (hN : 0<N) (rows : List (Fin N→ColumnKind))
    (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight : ℚ) (l k : ℕ) (f : Fin N→ℕ) :
    coeffCountScore rows pairs weight (l+1) k f =
      (∑ j : Fin N,coeffCountScore rows pairs weight l k (bumpCount f j))/(N:ℚ) := by
  simp_rw [coeffCountScore_mean hN]
  rw [←Finset.sum_div,pow_succ,div_div]
  congr 1
  symm
  calc
    _ = ∑ z : Fin N × (Fin l→Fin N), completedCountScore rows pairs weight k (fun i=>bumpCount f z.1 i+occurrenceCount z.2 i) := (Fintype.sum_prod_type _).symm
    _ = _ := ?_
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (l+1)=>Fin N))
  intro ⟨j,w⟩
  congr 1
  funext i
  change f i+(if i=j then 1 else 0)+occurrenceCount w i=f i+occurrenceCount (Fin.cons j w) i
  rw [occurrenceCount_cons]
  omega

/-- Finite first-maximizer on coefficient scores, with actual deterministic
row/pair score recurrences instead of future-word enumeration. -/
def chooseCountStep (rows : List (Fin N→ColumnKind))
    (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight : ℚ)
    (l k : ℕ) (f : Fin N→ℕ) : Option (Fin N) :=
  argmax (fun j=>coeffCountScore rows pairs weight l k (bumpCount f j)) (List.ofFn id)

theorem chooseCountStep_preserves (hN : 0<N) (rows : List (Fin N→ColumnKind))
    (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight : ℚ) (l k : ℕ) (f : Fin N→ℕ) :
    ∃ j,chooseCountStep rows pairs weight l k f=some j ∧
      coeffCountScore rows pairs weight (l+1) k f ≤ coeffCountScore rows pairs weight l k (bumpCount f j) := by
  have hn : (List.ofFn (id : Fin N→Fin N))≠[] := by
    intro h
    have he := congrArg List.length h
    simp at he
    omega
  obtain ⟨j,hj⟩:=argmax_some (fun j=>coeffCountScore rows pairs weight l k (bumpCount f j)) hn
  refine ⟨j,hj,?_⟩
  rw [coeffCountScore_average hN]
  have hm := (argmax_mem_max _ hj).2
  have hsum : (∑ i : Fin N,coeffCountScore rows pairs weight l k (bumpCount f i)) ≤
      ∑ _i : Fin N,coeffCountScore rows pairs weight l k (bumpCount f j) := by
    apply Finset.sum_le_sum
    intro i _
    apply hm
    simp
  apply (div_le_iff₀ (by exact_mod_cast hN : (0:ℚ)<N)).2
  simpa [mul_comm] using hsum

end SharpSparseBases.Algorithm
