module
public import SharpSparseBases.AlgorithmTwoFactorialProduct
import Mathlib.Tactic

/-! Finite local programs for actual h2 W factors.
Each descriptor has the exponent(s) 0/1 and the number of copies of the
physical completed count n in its coefficient; at most two copies. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

def localPlan : ColumnKind→List (Bool×Bool)
  | .target=>[(false,true)]
  | .other=>[(false,false),(true,true)]
  | .unused=>[(false,false)]

def localPlanTerm (n : ℕ) (p : Bool×Bool) : Monomial :=
  ([p.1.toNat],n^p.2.toNat)

theorem localPlan_exact (c : ColumnKind) (n : ℕ) :
    (localPlan c).map (localPlanTerm n)=multiplicityW c n := by
  cases c <;> simp [localPlan,localPlanTerm,multiplicityW]

structure TwoPlan where
  first : Bool
  second : Option Bool
  power : Fin 3
deriving DecidableEq, Repr

def firstPlan (c : ColumnKind) : List TwoPlan :=
  (localPlan c).map fun p=>⟨p.1,none,⟨p.2.toNat,by cases p.2 <;> decide⟩⟩
def pairPlan (x y : ColumnKind) : List TwoPlan :=
  (localPlan x).flatMap fun p=>(localPlan y).map fun q=>
    ⟨p.1,some q.1,⟨p.2.toNat+q.2.toNat,by cases p.2 <;> cases q.2 <;> decide⟩⟩

def TwoPlan.eval (i n weight : ℕ) (p : TwoPlan) : Monomial :=
  (i::p.first.toNat::(p.second.toList.map Bool.toNat),weight*n^p.power.val)

theorem firstPlan_exact (l f i : ℕ) (c : ColumnKind) :
    (firstPlan c).map (TwoPlan.eval i (f+i) (factorialWeight l i))=
      (multiplicityW c (f+i)).map (fun m=>(i::m.1,factorialWeight l i*m.2)) := by
  cases c <;> simp [firstPlan,localPlan,TwoPlan.eval,multiplicityW]

theorem pairPlan_exact (l f i : ℕ) (x y : ColumnKind) :
    (pairPlan x y).map (TwoPlan.eval i (f+i) (factorialWeight l i))=
      (multiplicityW x (f+i)).flatMap (fun m=>(multiplicityW y (f+i)).map
        (fun n=>(i::(m.1++n.1),factorialWeight l i*m.2*n.2))) := by
  cases x <;> cases y <;> simp [pairPlan,localPlan,TwoPlan.eval,multiplicityW,pow_two] <;> ring

theorem firstMultiplicityFactor_plan (l f : ℕ) (c : ColumnKind) :
    firstMultiplicityFactor l f c=(List.range (l+1)).flatMap (fun i=>
      (firstPlan c).map (TwoPlan.eval i (f+i) (factorialWeight l i))) := by
  unfold firstMultiplicityFactor
  apply List.flatMap_congr
  intro i _
  exact (firstPlan_exact l f i c).symm

theorem pairMultiplicityFactor_plan (l f : ℕ) (x y : ColumnKind) :
    pairMultiplicityFactor l f x y=(List.range (l+1)).flatMap (fun i=>
      (pairPlan x y).map (TwoPlan.eval i (f+i) (factorialWeight l i))) := by
  unfold pairMultiplicityFactor
  apply List.flatMap_congr
  intro i _
  exact (pairPlan_exact l f i x y).symm

def kindCode : ColumnKind→Bool×Bool
  | .target=>(true,false)
  | .other=>(false,true)
  | .unused=>(false,false)
def decodeKind : Bool→Bool→ColumnKind
  | true,_=>.target
  | false,true=>.other
  | false,false=>.unused
theorem decodeKind_exact (c : ColumnKind) : decodeKind (kindCode c).1 (kindCode c).2=c := by cases c <;> rfl

end SharpSparseBases.Algorithm
