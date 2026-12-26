module
public import SharpSparseBases.AlgorithmGridCount
public import SharpSparseBases.AlgorithmTwoSourceSelect
public import SharpSparseBases.AlgorithmTwoAggregateWidth
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

def twoCountScoreCalls {N:ℕ} (rows:List (Fin N→ColumnKind))
    (pairs:List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight:ℚ) (k:ℕ) :
    ℕ→(Fin N→ℕ)→ℕ
  | 0,_=>0
  | l+1,f=>
    argmaxScoreCalls (fun j=>coeffCountScore rows pairs weight l k (bumpCount f j)) (List.ofFn id)+
      (match chooseCountStep rows pairs weight l k f with
      | none=>0
      | some j=>twoCountScoreCalls rows pairs weight k l (bumpCount f j))

theorem twoCountScoreCalls_bound {N:ℕ} (rows:List (Fin N→ColumnKind))
    (pairs:List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight:ℚ) (k l:ℕ) (f:Fin N→ℕ):
    twoCountScoreCalls rows pairs weight k l f≤2*l*N := by
  induction l generalizing f with
  | zero=>simp [twoCountScoreCalls]
  | succ l ih=>
    have h:=argmaxScoreCalls_bound (fun j=>coeffCountScore rows pairs weight l k (bumpCount f j)) (List.ofFn id)
    simp only [List.length_ofFn] at h
    simp only [twoCountScoreCalls]
    rw [show 2*(l+1)*N=2*l*N+2*N by ring]
    cases hj:chooseCountStep rows pairs weight l k f with
    | none=>simp only;omega
    | some j=>
        have hh:=ih (bumpCount f j)
        dsimp only
        omega

/-- The actual source h=2 DP selector calls at most this many row/pair
coefficient solves, including one initial J,K computation. -/
theorem selectedTwoSample_coefficient_calls_bound {R r N:ℕ} {Z:Fin 0→Type}
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (weight:ℚ) (k b:ℕ) :
    twoCountScoreCalls (actualTwoRows T) (actualTwoPairs T) weight k b (fun _=>0)*
      ((actualTwoRows T).length+(actualTwoPairs T).length)
      +(actualTwoRows T).length+(actualTwoPairs T).length≤(2*b*N+1)*(r*R+r*R*R) := by
  rw [actualTwoRows_length,actualTwoPairs_length]
  have hh:=Nat.mul_le_mul_right (r*R+r*R*R) (twoCountScoreCalls_bound (actualTwoRows T) (actualTwoPairs T)
    weight k b (fun _=>0))
  rw [Nat.add_mul,one_mul]
  omega

end SharpSparseBases.Algorithm
