module
public import SharpSparseBases.AlgorithmGridCount
public import SharpSparseBases.AlgorithmScoreWidth
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm

/-- Actual source greedy sample score-call trace, with the exact early
failure and last-prefix recursion of select. -/
def selectScoreCalls {α:Type} (evaluate:List α→List (List α)→ℚ) (pre:List α) : List (List α)→ℕ
  | []=>0
  | s::ss=>
    argmaxScoreCalls (fun x=>evaluate (pre++[x]) ss) s+
    (match argmax (fun x=>evaluate (pre++[x]) ss) s with
    | none=>0
    | some x=>selectScoreCalls evaluate (pre++[x]) ss)

theorem selectScoreCalls_bound {α:Type} (evaluate:List α→List (List α)→ℚ)
    (pre:List α) (supports:List (List α)):
    selectScoreCalls evaluate pre supports≤2*(supports.map List.length).sum := by
  induction supports generalizing pre with
  | nil=>simp [selectScoreCalls]
  | cons s ss ih=>
    have h:=argmaxScoreCalls_bound (fun x=>evaluate (pre++[x]) ss) s
    simp only [selectScoreCalls,List.map_cons,List.sum_cons,Nat.mul_add]
    cases ha:argmax (fun x=>evaluate (pre++[x]) ss) s with
    | none=>simp only;omega
    | some x=>have hh:=ih (pre++[x]);dsimp only;omega

theorem weightedChoice_scoreCalls_bound {R C N b:ℕ} (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) :
    selectScoreCalls (evalScore (signedTerms b g k I marks)) [] (columnSupports b N)≤2*b*N := by
  have hh:=selectScoreCalls_bound (evalScore (signedTerms b g k I marks)) [] (columnSupports b N)
  simp [columnSupports,List.map_ofFn,List.sum_ofFn,Finset.sum_const] at hh
  simpa [columnSupports,mul_comm,mul_left_comm,mul_assoc] using hh

/-- One call evaluates each literal coefficient term once. The initial J
and K mean computation is accounted once separately in the source schedule. -/
theorem weightedChoice_coefficient_calls_bound {R C N b:ℕ} (g k:ℕ)
    (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C)) :
    (selectScoreCalls (evalScore (signedTerms b g k I marks)) [] (columnSupports b N))*
       (signedTerms b g k I marks).length+(Jterms (b:=b) g k I marks).length+(Kterms (b:=b) k I marks).length≤
       (2*b*N+1)*(R*(1+b*b*N*N)+C*R*R) := by
  rw [signedTerms_length,Jterms_length,Kterms_length]
  have hh:=Nat.mul_le_mul_right (R*(1+b*b*N*N)+C*R*R) (weightedChoice_scoreCalls_bound (b:=b) g k I marks)
  rw [Nat.add_mul,one_mul]
  omega

end SharpSparseBases.Algorithm
