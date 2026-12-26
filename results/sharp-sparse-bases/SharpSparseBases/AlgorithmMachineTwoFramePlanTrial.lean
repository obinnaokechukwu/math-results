module
public import SharpSparseBases.AlgorithmMachineTwoFramePlanRepeat
public import SharpSparseBases.AlgorithmMachineTwoSampleTrialMachine

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFramePlanTrial
open TwoFramePlanInitial TwoSampleRowSource
set_option synthInstance.maxSize 10000
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

inductive Key
  | sample (j:TwoFramePlanInitial.Key)
  | empty | zeroN | zeroR | zeroC | zeroT | dense (side:Bool) | tail
  deriving DecidableEq,Fintype

def value (N R C B k t:ℕ) (tab I M out:List Bool):Key→List Bool
  | .sample j=>denote N R C B k tab j
  | .empty=>[] | .zeroN=>List.replicate N false
  | .zeroR=>List.replicate R false | .zeroC=>List.replicate C false
  | .zeroT=>List.replicate t false | .dense false=>I | .dense true=>M
  | .tail=>out

def readPlan (b:Bool):DenseRowRead.Bank→Key
  | .table=>.dense b | .horner .radix=>.zeroN | _=>.empty

def rowPlan:GreedyRows.Bank→Key
  | .rows=>.zeroR | .targets=>.zeroC
  | .row (.site (.read b j))=>readPlan b j
  | .greedy (.scan .covered)=>.zeroC
  | .greedy .threshold=>.zeroT
  | _=>.empty

def rowJoinPlan:TwoSampleRowJoin.Bank→Key
  | .inl (.set .mask)=>.zeroN
  | .inr j=>rowPlan j
  | _=>.empty

def plan:TwoSampleTrialMachine.Bank→Key
  | .inl j=>.sample (TwoFramePlanRepeat.plan j)
  | .inr (.inl j)=>if j=TwoSampleTrialMachine.rowPrefix then .empty else rowJoinPlan j
  | .inr (.inr .out)=>.tail
  | _=>.empty

theorem row_exact (N R C B k t:ℕ) (tab I M out:List Bool) (j:GreedyRows.Bank):
    (GreedyRows.input R C N t I M []).stk j=value N R C B k t tab I M out (rowPlan j):=by
  cases j with
  | row j=>cases j with
    | site j=>cases j with
      | read b j=>cases b <;> cases j with
        | horner j=>cases j <;> rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl
  | greedy j=>cases j with
    | scan j=>cases j <;> rfl
    | _=>rfl
  | _=>rfl

theorem row_join_exact (N R C B k t:ℕ) (tab I M out:List Bool) (j:TwoSampleRowJoin.Bank)
    (hj:j≠TwoSampleTrialMachine.rowPrefix):
    TwoSampleTrialMachine.sourceRows R C N t I M j=value N R C B k t tab I M out (rowJoinPlan j):=by
  cases j with
  | inl j=>cases j with
    | prefixWire=>exact (hj rfl).elim
    | set j=>cases j <;> rfl
  | inr j=>
    by_cases e:j=TwoSampleRowJoin.selectedOwner
    · subst j;rfl
    · change (if j=TwoSampleRowJoin.selectedOwner then [] else (GreedyRows.input R C N t I M []).stk j)=_
      rw [ite_eq_right e]
      exact row_exact N R C B k t tab I M out j

variable {N R r:ℕ}
theorem exact_input (T:TwoTable R r N) (k B t:ℕ) (hR:0<R) (hr:0<r) (out:List Bool) (j:TwoSampleTrialMachine.Bank):
    (TwoSampleTrialMachine.input T k B t hR hr out).stk j=
      value N R r B k t (TwoTableRead.tableWire (TwoTableRead.sourceRows T))
        (DenseRowRead.dense (available T)) (DenseRowRead.markedDense (available T) (marks T)) out (plan j):=by
  cases j with
  | inl j=>exact TwoFramePlanRepeat.exact_input T k B hR hr j
  | inr j=>cases j with
    | inl j=>
      by_cases e:j=TwoSampleTrialMachine.rowPrefix
      · subst j;rfl
      · change (if j=TwoSampleTrialMachine.rowPrefix then [] else TwoSampleTrialMachine.sourceRows R r N t _ _ j)=_
        rw [ite_eq_right e]
        simp only [plan,e,ite_false]
        exact row_join_exact N R r B k t _ _ _ _ j e
    | inr j=>cases j <;> rfl
end SharpSparseBases.Algorithm.Binary.TwoFramePlanTrial
