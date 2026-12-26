module
public import SharpSparseBases.AlgorithmSourceCounts
public import SharpSparseBases.AlgorithmGridWidth
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

/-- The number of actual score calls in the literal stable argmax,
accounting for duplicate evaluation when no caching is supplied. -/
def argmaxScoreCalls {α:Type} (score:α→ℚ) : List α→ℕ
  | []=>0
  | _x::xs=>argmaxScoreCalls score xs+(match argmax score xs with | none=>0 | some _=>2)

theorem argmaxScoreCalls_bound {α:Type} (score:α→ℚ) (xs:List α):
    argmaxScoreCalls score xs≤2*xs.length := by
  induction xs with
  | nil=>simp [argmaxScoreCalls]
  | cons x xs ih=>
    simp only [argmaxScoreCalls,List.length_cons,Nat.mul_add]
    cases h:argmax score xs with
    | none=>simp only [Nat.add_zero];omega
    | some y=>simp only;omega

section
variable {I:Type} {α:I→Type} [Fintype I] [DecidableEq I] [∀i,DecidableEq (α i)]

omit [Fintype I] [∀i,DecidableEq (α i)] in
theorem fixSupport_card_bound (F:∀i,Finset (α i)) (i j:I) (a:{a // a∈F i}) :
    (fixSupport F i a j).card≤(F j).card := by
  apply Finset.card_le_card
  intro x hx
  by_cases hj:j=i
  · subst j
    have he:x=a.val:=by simpa [fixSupport] using hx
    rw [he]
    exact a.property
  · simpa [fixSupport,hj] using hx

/-- Calls made by the exact chooseAll branch traversal, including early
failure; each call counts a real conditional evaluation of the source. -/
def chooseAll_scoreCalls (order:∀i,List (α i)) (eval:∀ F:∀i,Finset (α i),SupportAssignment F→ℚ) :
    (F:∀i,Finset (α i))→SupportAssignment F→List I→ℕ
  | _,_,[]=>0
  | F,base,i::xs=>
    argmaxScoreCalls (fun a=>eval (fixSupport F i a) (fixedBase F i a base)) (supportedList (F i) (order i))+
    (match chooseCoordinate order eval F i base with
    | none=>0
    | some a=>chooseAll_scoreCalls order eval (fixSupport F i a) (fixedBase F i a base) xs)

omit [Fintype I] in
theorem chooseAll_scoreCalls_bound (order:∀i,List (α i)) (eval:∀ F:∀i,Finset (α i),SupportAssignment F→ℚ)
    (F:∀i,Finset (α i)) (base:SupportAssignment F) (slots:List I) :
    chooseAll_scoreCalls order eval F base slots≤2*(slots.map fun i=>(order i).length).sum := by
  induction slots generalizing F with
  | nil=>simp [chooseAll_scoreCalls]
  | cons i xs ih=>
    have hm:argmaxScoreCalls (fun a=>eval (fixSupport F i a) (fixedBase F i a base))
        (supportedList (F i) (order i))≤2*(order i).length:=
      (argmaxScoreCalls_bound _ _).trans (Nat.mul_le_mul_left _ (List.length_filterMap_le _ _))
    simp only [chooseAll_scoreCalls,List.map_cons,List.sum_cons,Nat.mul_add]
    cases h:chooseCoordinate order eval F i base with
    | none=>simp only;omega
    | some a=>
      have hh:=ih (fixSupport F i a) (fixedBase F i a base)
      dsimp only
      omega

end
section Grid
variable {d:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type} {X Y:Type}
 [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
 [∀i,DecidableEq (Z i)]

theorem gridChoice_scoreCalls_bound (F:Finset (GridCell X Y Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (order:∀i,List (Z i)) (a s:ℕ) (B RT:ℚ)
    (ho:∀i,(order i).length≤s) :
    chooseAll_scoreCalls (fun x=>order x.1) (fun S base=>gridEvaluate F S base a B RT) S base (slotsOrder b)≤
      2*((∑i,b i)*s) := by
  refine (chooseAll_scoreCalls_bound _ _ _ _ _).trans ?_
  apply Nat.mul_le_mul_left
  have hs:((slotsOrder b).map fun x=>(order x.1).length).sum≤(slotsOrder b).length*s:=by
    induction slotsOrder b with
    | nil=>simp
    | cons x xs ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
      have :=ho x.1
      omega
  unfold slotsOrder at hs
  simp only [List.length_flatMap,List.map_ofFn,List.length_ofFn,List.sum_ofFn] at hs
  exact hs

/-- A single actual local grid score has this many indicator evaluations
in its explicit finite local assignment sums. No exponential global grid
enumeration occurs: each coordinate support is restricted to one of the
fixed ≤2ad local indices. -/
def gridIndicatorVisits (F:GridSupports Z b) (a:ℕ) : ℕ :=
  (∑ _x:X,∑ p:GridIndex b×Y,Fintype.card (LocalAssignment F (tupleSlots p.1)))+
  (∑ _x:X,∑ p:(GridIndex b×Y)×(GridIndex b×Y),Fintype.card (LocalAssignment F (tupleSlots p.1.1∪tupleSlots p.2.1)))+
  (∑ x:X,∑ x':X,∑ _i:Fin d,if x≠x' then ∑ p:Fin a→CrossIndex b Y,Fintype.card (LocalAssignment F (crossSlots p)) else 0)

omit [DecidableEq Y] [∀i,DecidableEq (Z i)] in
theorem gridIndicatorVisits_bound (F:GridSupports Z b) (a s:ℕ) (hs:1≤s) (hF:∀x,(F x).card≤s) :
    gridIndicatorVisits (X:=X) (Y:=Y) F a≤
      Fintype.card X*Fintype.card (GridIndex b×Y)*s^d+
      Fintype.card X*Fintype.card ((GridIndex b×Y)×(GridIndex b×Y))*s^(2*d)+
      Fintype.card X*Fintype.card X*d*Fintype.card (Fin a→CrossIndex b Y)*s^(2*a*d) := by
  have hlocal (D:Finset (GridSlot b)) (k:ℕ) (hk:D.card≤k):
      Fintype.card (LocalAssignment F D)≤s^k :=
    (localFinite_assignments_bound F D s (fun i _=>hF i)).trans (Nat.pow_le_pow_right hs hk)
  unfold gridIndicatorVisits
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · calc
        _ ≤ ∑ _x:X,∑ _p:GridIndex b×Y,s^d:=Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun p _=>hlocal _ _ (tupleSlots_card p.1)
        _ = _ := by simp [mul_assoc]
    · calc
        _ ≤ ∑ _x:X,∑ _p:(GridIndex b×Y)×(GridIndex b×Y),s^(2*d):=
          Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun p _=>hlocal _ _ (by
            have hh:=(Finset.card_union_le (tupleSlots p.1.1) (tupleSlots p.2.1)).trans
              (Nat.add_le_add (tupleSlots_card p.1.1) (tupleSlots_card p.2.1))
            omega)
        _ = _ := by simp [mul_assoc]
  · calc
      _ ≤ ∑ _x:X,∑ _x':X,∑ _i:Fin d,∑ _p:Fin a→CrossIndex b Y,s^(2*a*d) := by
        apply Finset.sum_le_sum;intro x _
        apply Finset.sum_le_sum;intro x' _
        apply Finset.sum_le_sum;intro i _
        split
        · exact Finset.sum_le_sum fun p _=>hlocal _ _ (crossSlots_card p)
        · exact Nat.zero_le _
      _ = _ := by simp [mul_assoc]
end Grid
end SharpSparseBases.Algorithm
