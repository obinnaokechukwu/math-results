module
public import SharpSparseBases.AlgorithmMachineGridJobRearm
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobRearm
open Turing ConditionalTM2 GridDynamicOwners

theorem count_init_false {d J M:ℕ} (s:RouteBank d J M→List Bool) (z:List Bool):
    initCount s z (GridJobScoreJoin.countBank false)=z:=by simp [initCount,GridJobScoreJoin.countBank]
theorem count_init_true {d J M:ℕ} (s:RouteBank d J M→List Bool) (z:List Bool):
    initCount s z (GridJobScoreJoin.countBank true)=z:=by simp [initCount]
theorem init_other {d J M:ℕ} (s:RouteBank d J M→List Bool) (z:List Bool) (k:RouteBank d J M)
    (h0:k≠GridJobScoreJoin.countBank false) (h1:k≠GridJobScoreJoin.countBank true):
    initCount s z k=s k:=by simp [initCount,Function.update_of_ne h0,Function.update_of_ne h1]

set_option maxHeartbeats 1000000 in
theorem canonical_rearm {d J M:ℕ} (slots:Fin (L d J)→ℕ) (c:Fin (C d J)→ℕ)
    (state:LocalOdometer.State (L d J)) (rad:Fin (K d)→ℕ)
    (data:List Bool) (support:Fin d→List ℕ) (src:Fin M→ℕ) (w n den:ℕ):
    let a:=GridRankRouteJoin.owners (GridDynamicOwners.owners
      (GridOccurrenceBinary.owners (J:=J) state slots c rad data 0 0 w n den) support []) src
    initCount (cleared (GridJobScoreJoin.retireCount a)) (bits w 0)=
      GridRankRouteJoin.owners (combined (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) rad data w support []) src:=by
  dsimp only
  funext k
  by_cases h0:k=GridJobScoreJoin.countBank false
  · rw [h0,count_init_false];rfl
  · by_cases h1:k=GridJobScoreJoin.countBank true
    · rw [h1,count_init_true];rfl
    · rw [init_other _ _ _ h0 h1]
      unfold cleared
      rw [show GridJobScoreJoin.retireCount _ k=GridRankRouteJoin.owners (GridDynamicOwners.owners
        (GridOccurrenceBinary.owners (J:=J) state slots c rad data 0 0 w n den) support []) src k from by
        simp [GridJobScoreJoin.retireCount,Function.update_of_ne h0,Function.update_of_ne h1]]
      cases k with
      | inr k=>cases k with
        | inl i=>rfl
        | inr i=>cases i;rfl
      | inl k=>cases k with
        | inr k=>cases k <;> rfl
        | inl k=>cases k with
          | inr k=>cases k with
            | word i=>cases i
                      · exact False.elim (h0 rfl)
                      · exact False.elim (h1 rfl)
            | work=>rfl
          | inl k=>cases k with
            | inr i=>rfl
            | inl k=>cases k with
              | inr k=>cases k <;> rfl
              | inl k=>cases k with
                | inr k=>cases k <;> rfl
                | inl k=>cases k with
                  | dest i=>rfl
                  | work=>rfl
                  | source i=>
                    simp [keep,keepJob,GridRankRouteJoin.owners,combined,GridDynamicOwners.owners,
                      GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,
                      stateOf,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,
                      GridOccurrenceStep.vals,RowLookup.tokens,GridOccurrenceStep.tok]
                    clear h0 h1
                    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
                    · simp [GridOccurrenceLoop.digits,LocalUnaryAddress.tokens]
                    · simp [constants,LocalUnaryAddress.tokens];refine Fin.addCases (fun i=>?_) (fun i=>?_) j <;> simp

end SharpSparseBases.Algorithm.Binary.GridJobRearm
