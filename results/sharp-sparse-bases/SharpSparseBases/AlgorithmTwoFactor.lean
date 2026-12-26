module
public import SharpSparseBases.AlgorithmDP
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! # Literal denominator-cleared multiplicity factors from section 7.2
Each column's type relative to a distinguished target is target, another
current request, or unused. For a completed multiplicity n the local
polynomial is n, 1+nt, or 1 respectively. The paired coefficient uses the
same n in both local polynomials before choosing a multiplicity. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

inductive ColumnKind | target | other | unused
deriving DecidableEq, Repr

def multiplicityW (kind : ColumnKind) (n : ℕ) : Factor :=
  match kind with
  | .target=>[([0],n)]
  | .other=>[([0],1),([1],n)]
  | .unused=>[([0],1)]

def factorialWeight (l i : ℕ) : ℕ := l.factorial / i.factorial

theorem factorialWeight_exact {l i : ℕ} (hi : i≤l) :
    factorialWeight l i*i.factorial=l.factorial := by
  unfold factorialWeight
  exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi)

theorem factorialWeight_cast {l i : ℕ} (hi : i≤l) :
    (factorialWeight l i:ℚ)=(l.factorial:ℚ)/(i.factorial:ℚ) := by
  apply (eq_div_iff (by positivity : (i.factorial:ℚ)≠0)).mpr
  exact_mod_cast factorialWeight_exact hi

def firstMultiplicityFactor (l f : ℕ) (kind : ColumnKind) : Factor :=
  (List.range (l+1)).flatMap fun i =>
    (multiplicityW kind (f+i)).map fun m=>(i::m.1,factorialWeight l i*m.2)

def pairMultiplicityFactor (l f : ℕ) (x y : ColumnKind) : Factor :=
  (List.range (l+1)).flatMap fun i =>
    (multiplicityW x (f+i)).flatMap fun m =>
      (multiplicityW y (f+i)).map fun n=>(i::(m.1++n.1),factorialWeight l i*m.2*n.2)

def firstMultiplicityDP (l k N : ℕ) (f : Fin N→ℕ)
    (kinds : Fin N→ColumnKind) : ℚ :=
  ((l.factorial:ℚ)*lookup
    (coefficientDP [l,k-1] (List.ofFn fun j=>firstMultiplicityFactor l (f j) (kinds j)))
    [l,k-1]) / ((N:ℚ)^l*(l.factorial:ℚ)^N)

def pairMultiplicityDP (l k N : ℕ) (f : Fin N→ℕ)
    (x y : Fin N→ColumnKind) : ℚ :=
  ((l.factorial:ℚ)*lookup
    (coefficientDP [l,k-1,k-1] (List.ofFn fun j=>pairMultiplicityFactor l (f j) (x j) (y j)))
    [l,k-1,k-1]) / ((N:ℚ)^l*(l.factorial:ℚ)^N)

theorem firstMultiplicityDP_coeff (l k N : ℕ) (f : Fin N→ℕ)
    (kinds : Fin N→ColumnKind) :
    firstMultiplicityDP l k N f kinds =
      ((l.factorial:ℚ)*expansionCoeff
        (List.ofFn fun j=>firstMultiplicityFactor l (f j) (kinds j)) [l,k-1]) /
        ((N:ℚ)^l*(l.factorial:ℚ)^N) := by
  rw [firstMultiplicityDP,coefficientDP_correct _ _ _ (by simp [BoundedDegree])]

theorem pairMultiplicityDP_coeff (l k N : ℕ) (f : Fin N→ℕ) (x y : Fin N→ColumnKind) :
    pairMultiplicityDP l k N f x y =
      ((l.factorial:ℚ)*expansionCoeff
        (List.ofFn fun j=>pairMultiplicityFactor l (f j) (x j) (y j)) [l,k-1,k-1]) /
        ((N:ℚ)^l*(l.factorial:ℚ)^N) := by
  rw [pairMultiplicityDP,coefficientDP_correct _ _ _ (by simp [BoundedDegree])]

end SharpSparseBases.Algorithm
