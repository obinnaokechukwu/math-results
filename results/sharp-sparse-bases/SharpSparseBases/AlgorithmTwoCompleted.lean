module
public import SharpSparseBases.AlgorithmTwoWitness
import Mathlib.Tactic

/-! # Completed-sample local-polynomial recurrence.
An explicit semantic subset enumeration (proof only) selects ordinary
target columns, multiplying their multiplicities and the marked column
multiplicity. The actual coefficient program never evaluates this exponential
semantic enumeration. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

abbrev CompletedColumn := ColumnKind × ℕ

def chosenWeight : List CompletedColumn→Nat→Nat
  | [],k=>if k=0 then 1 else 0
  | (.target,n)::xs,k=>n*chosenWeight xs k
  | (.unused,_)::xs,k=>chosenWeight xs k
  | (.other,n)::xs,k=>chosenWeight xs k+
      if k=0 then 0 else n*chosenWeight xs (k-1)

theorem multiplicityW_coeff (xs : List CompletedColumn) (k : ℕ) :
    expansionCoeff (xs.map fun x=>multiplicityW x.1 x.2) [k]=chosenWeight xs k := by
  induction xs generalizing k with
  | nil=>simp [expansionCoeff,chosenWeight]
  | cons x xs ih=>
    obtain ⟨kind,n⟩:=x
    cases kind with
    | target=>
      change expansionCoeff ([([0],n)]::xs.map (fun x=>multiplicityW x.1 x.2)) [k]=_
      simp [expansionCoeff,subtractDegree,chosenWeight,ih]
    | unused=>
      change expansionCoeff ([([0],1)]::xs.map (fun x=>multiplicityW x.1 x.2)) [k]=_
      simp [expansionCoeff,subtractDegree,chosenWeight,ih]
    | other=>
      change expansionCoeff ([([0],1),([1],n)]::xs.map (fun x=>multiplicityW x.1 x.2)) [k]=_
      cases k with
      | zero=>simp [expansionCoeff,subtractDegree,chosenWeight,ih]
      | succ k=>simp [expansionCoeff,subtractDegree,chosenWeight,ih]

/-- Product-weight enumeration of literal choices, independent of the
coefficient evaluator. Degree is retained only for chosen ordinary symbols. -/
def completedChoices : List CompletedColumn→List (Nat×Nat)
  | []=>[(0,1)]
  | (.target,n)::xs=>(completedChoices xs).map fun (d,c)=>(d,n*c)
  | (.unused,_)::xs=>completedChoices xs
  | (.other,n)::xs=>
    completedChoices xs ++ (completedChoices xs).map fun (d,c)=>(d+1,n*c)

def completedChoiceCount (xs : List CompletedColumn) (k : Nat) : Nat :=
  ((completedChoices xs).map fun p=>if p.1=k then p.2 else 0).sum

private theorem sum_scaled (xs : List (Nat×Nat)) (n k : Nat) :
    (xs.map fun p=>if p.1=k then n*p.2 else 0).sum =
      n*(xs.map fun p=>if p.1=k then p.2 else 0).sum := by
  induction xs with
  | nil=>simp
  | cons p ps ih=>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
    split <;> omega

theorem completedChoiceCount_exact (xs : List CompletedColumn) (k : Nat) :
    completedChoiceCount xs k=chosenWeight xs k := by
  induction xs generalizing k with
  | nil=>simp [completedChoiceCount,completedChoices,chosenWeight,eq_comm]
  | cons x xs ih=>
    obtain ⟨kind,n⟩:=x
    cases kind with
    | target=>
      simp only [completedChoiceCount,completedChoices,List.map_map,Function.comp_def,chosenWeight]
      rw [sum_scaled,←ih]
      rfl
    | unused=>exact ih k
    | other=>
      simp only [completedChoiceCount,completedChoices,List.map_append,List.sum_append,List.map_map,
        Function.comp_def,chosenWeight]
      change completedChoiceCount xs k + _ = _
      rw [ih]
      cases k with
      | zero=>simp
      | succ k=>
        simp only [Nat.add_one,Nat.succ.injEq,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
        rw [sum_scaled]
        change chosenWeight xs (k+1)+n*completedChoiceCount xs k = _
        rw [ih k]

end SharpSparseBases.Algorithm
