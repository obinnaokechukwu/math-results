module
public import SharpSparseBases.AlgorithmSourceProgram
public import SharpSparseBases.AlgorithmTrialBounds
public import SharpSparseBases.AlgorithmPivotCount
import Mathlib.Tactic

/-! Exact high-level candidate and iteration counts. These are not ordinary
machine step bounds; unsuccessful trial internals are accounted separately. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]

theorem singleTrials_length_bound (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (costMid:Fin d→ℚ) (costLast:ℚ) :
    (allSingleTrials order E remaining costMid costLast).length≤R*(∏i,(order i).length)*N := by
  unfold allSingleTrials
  apply (flatMap_length_bound _ _ ((∏i,(order i).length)*N) ?_).trans
  · simp;ring_nf;exact le_rfl
  · intro x hx
    apply (flatMap_length_bound _ _ N ?_).trans
    · rw [enumeratePi_length]
    · intro z hz
      exact (List.length_filterMap_le _ _).trans_eq List.length_ofFn

def sourceCandidateBound (d R N m middle:ℕ) : ℕ :=
  (m+1)*m^d*(2*m^4)+(m+1)*(middle*(R*(R-1)))+R*middle*N

theorem sourceCandidateBound_mono (d R N middle:ℕ) :
    Monotone (fun m=>sourceCandidateBound d R N m middle) := by
  intro a b hab
  unfold sourceCandidateBound
  dsimp only
  gcongr

variable [∀i,Fintype (Z i)]

theorem allSourceTrials_length_bound (order:∀i,List (Z i)) (horder:∀i z,z∈order i)
    (seed:∀i,Z i) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (globalN A:ℕ) (remaining:Finset (Fin C)) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) :
    (allSourceTrials order horder seed E globalN A hN costMid costLast remaining).length≤
      sourceCandidateBound d R N remaining.card (∏i,(order i).length) := by
  unfold allSourceTrials sourceCandidateBound
  simp only [List.length_map,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (allSampleTrials_length_bound order horder seed E globalN A remaining hN costMid costLast)
    (pivotTrials_length_bound order E remaining costMid costLast)) (singleTrials_length_bound order E remaining costMid costLast)

theorem sourceGenerator_length_bound (order:∀i,List (Z i)) (horder:∀i z,z∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (globalN:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ) (remaining:Finset (Fin C)) :
    (sourceGenerator order horder seed input globalN hN costMid costLast remaining).length≤
      sourceCandidateBound d R N C (∏i,(order i).length) :=
  (allSourceTrials_length_bound order horder seed (orderedThin input) globalN
     (actualA (sourceVolume (R:=R) (Z:=Z)) (orderedThin input)) remaining hN costMid costLast).trans
    (sourceCandidateBound_mono d R N _ (by simpa using Finset.card_le_univ remaining))

/-- Count the emitted candidate rows traversed by the actual outer loop,
including every returned candidate, not only minimum-ratio winners. -/
def trialVisits {A Box:Type} [DecidableEq A] (generate:Finset A→List (Trial A Box)) :
    ℕ→Finset A→ℕ
  | 0,_=>0
  | n+1,r=>if r=∅ then 0 else
      (generate r).length+(match bestTrial r (generate r) with
      | none=>0
      | some t=>trialVisits generate n (r\t.marks))

theorem trialVisits_le {A Box:Type} [DecidableEq A] (generate:Finset A→List (Trial A Box))
    (K:ℕ) (h:∀r,(generate r).length≤K) (n:ℕ) (r:Finset A) :
    trialVisits generate n r≤n*K := by
  induction n generalizing r with
  | zero=>simp [trialVisits]
  | succ n ih=>
    by_cases he:r=∅
    · simp [trialVisits,he]
    · simp only [trialVisits,ite_eq_right he]
      rw [Nat.succ_mul]
      have hgr:=h r
      cases ht:bestTrial r (generate r) with
      | none=>simp only;omega
      | some t=>
        have hh:=ih (r\t.marks)
        dsimp only
        omega

theorem sourceProgram_visit_bound (order:∀i,List (Z i)) (horder:∀i z,z∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (globalN:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ) :
    trialVisits (sourceGenerator order horder seed input globalN hN costMid costLast) C Finset.univ≤
      C*sourceCandidateBound d R N C (∏i,(order i).length) :=
  trialVisits_le _ _ (sourceGenerator_length_bound order horder seed input globalN hN costMid costLast) _ _

omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem sourceCandidateBound_polynomial (R N m:ℕ) (order:∀i:Fin d,List (Z i)) (s:ℕ)
    (hR:R≤s) (hN:N≤s) (hm:m≤s) (ho:∀i,(order i).length≤s) :
    sourceCandidateBound d R N m (∏i,(order i).length)≤4*(s+1)^(d+5) := by
  have hmid:(∏i,(order i).length)≤s^d:=by
    have hh:=Finset.prod_le_prod (s:=Finset.univ) (f:=fun i=>(order i).length)
      (g:=fun _=>s) (fun i _=>ho i)
    simpa using hh
  unfold sourceCandidateBound
  have h1:(m+1)*m^d*(2*m^4)≤2*(s+1)^(d+5):=by
    calc
      _ ≤ (s+1)*(s+1)^d*(2*(s+1)^4) := by gcongr <;> omega
      _ = _ := by rw [show d+5=d+1+4 by omega,pow_add,pow_add];ring
  have h2:(m+1)*((∏i,(order i).length)*(R*(R-1)))≤(s+1)^(d+5):=by
    calc
      _ ≤ (s+1)*((s+1)^d*((s+1)*(s+1))) := by
        have hmid' := hmid.trans (Nat.pow_le_pow_left (show s≤s+1 by omega) d)
        gcongr <;> omega
      _ = (s+1)^(d+3) := by rw [show d+3=d+1+1+1 by omega,pow_add,pow_add,pow_add];ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h3:R*(∏i,(order i).length)*N≤(s+1)^(d+5):=by
    calc
      _ ≤ (s+1)*(s+1)^d*(s+1) := by
        have hmid' := hmid.trans (Nat.pow_le_pow_left (show s≤s+1 by omega) d)
        gcongr <;> omega
      _ = (s+1)^(d+2) := by rw [show d+2=d+1+1 by omega,pow_add,pow_add];ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end SharpSparseBases.Algorithm
