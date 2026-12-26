module
public import SharpSparseBases.AlgorithmTwoSelect
import Mathlib.Tactic

/-! # Actual explicit row and row-pair lists for a finite indexed table. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {N R r p : ℕ} {Z : Fin 0→Type}

def columnKindOfRow (values : Fin r→Fin N) (a : Fin r) (j : Fin N) : ColumnKind :=
  if j=values a then .target
  else if (List.ofFn values).contains j then .other else .unused

theorem columnKindOfRow_eq (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (x : Fin R) (a : Fin r) (j : Fin N) :
    columnKindOfRow (fun a=>T.F x a emptyMiddle) a j=solvedColumnKind T x a j := by
  classical
  unfold columnKindOfRow solvedColumnKind
  have he : ((List.ofFn fun a=>T.F x a emptyMiddle).contains j = true) ↔ ∃ a,T.F x a emptyMiddle=j := by
    simp
  split <;> simp_all

def actualTwoRows (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) : List (Fin N→ColumnKind) :=
  (List.ofFn fun a : Fin r=>List.ofFn fun x : Fin R=>columnKindOfRow (fun c=>T.F x c emptyMiddle) a).flatten

def actualTwoPairs (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) :
    List ((Fin N→ColumnKind)×(Fin N→ColumnKind)) :=
  (List.ofFn fun a : Fin r=>(List.ofFn fun x : Fin R=>List.ofFn fun y : Fin R=>
    (columnKindOfRow (fun c=>T.F x c emptyMiddle) a,columnKindOfRow (fun c=>T.F y c emptyMiddle) a)).flatten).flatten

private theorem sum_map_flatten_rat {A B : Type} (xs : List (List A)) (f : A→B) [AddMonoid B] :
    (xs.flatten.map f).sum=(xs.map fun ys=>(ys.map f).sum).sum := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [List.sum_append,Function.comp_def]

theorem coeffCountScore_actual (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre : Fin p→Fin N)
    (weight : ℚ) (l k : ℕ) :
    coeffCountScore (actualTwoRows T) (actualTwoPairs T) weight l k (occurrenceCount pre)=twoScoreDP l k T pre weight := by
  unfold coeffCountScore twoScoreDP twoJDP twoKDP actualTwoRows actualTwoPairs
  simp only [sum_map_flatten_rat,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  have h (a : Fin r) (x : Fin R) : columnKindOfRow (fun c=>T.F x c emptyMiddle) a=solvedColumnKind T x a := by
    funext j
    exact columnKindOfRow_eq T x a j
  simp_rw [h]

end SharpSparseBases.Algorithm
