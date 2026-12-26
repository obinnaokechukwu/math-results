module
public import SharpSparseBases.AlgorithmMachineWeightedTrialPrefixSource
public import SharpSparseBases.AlgorithmMachineGreedyBoxTape
public import SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGreedyRoute
open SharpSparseBases.Algorithm
inductive Source | empty | tableI | tableM | R | C | N | threshold | prefix | middle deriving DecidableEq,Repr,Fintype
def route:GreedyBox.Bank→Source
 | .pre=>.prefix | .middle=>.middle
 | .greedy .rows=>.R | .greedy .targets=>.C
 | .greedy (.row (.site (.read side .table)))=>if side then .tableM else .tableI
 | .greedy (.row (.site (.read _ (.horner .radix))))=>.N
 | .greedy (.row (.site .selected))=>.N
 | .greedy (.greedy (.scan .covered))=>.C
 | .greedy (.greedy .threshold)=>.threshold
 | _=>.empty
def source (R C N t:ℕ) (I marks preWire middle:List Bool):Source→List Bool
 | .empty=>[] | .tableI=>I | .tableM=>marks
 | .R=>List.replicate R false | .C=>List.replicate C false | .N=>List.replicate N false
 | .threshold=>List.replicate t false | .prefix=>preWire | .middle=>middle
theorem route_exact (R C N t:ℕ) (I marks:List Bool) (pre:List ℕ) (mid:List Bool) (b:GreedyBox.Bank):
    source R C N t I marks (PrefixRankAppend.wire pre) mid (route b)=(GreedyBox.input R C N t I marks pre mid).stk b:=by
  cases b with
  | greedy b=>
    cases b with
    | row b=>cases b with
      | site b=>cases b with
        | read side b=>
          cases side <;> cases b <;> first | rfl | (rename_i q;cases q <;> rfl)
        | _=>rfl
      | _=>rfl
    | greedy b=>cases b <;> first | rfl | (rename_i q;cases q <;> rfl)
    | _=>rfl
  | _=>rfl
theorem ranks_decode {B N:ℕ} (hN:0<N) (word:List (ColumnToken B N)) (h:word.length=B):
    GreedyBox.sampleRanks (decodeWord hN word)=PrefixSelect.ranks word:=by
  unfold GreedyBox.sampleRanks PrefixSelect.ranks decodeWord
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_ofFn]
    have hi:i<word.length:=by simpa using h2
    rw [List.getElem?_eq_getElem hi]
    rfl
theorem exact_threshold (mult k t:ℕ) (hm:0<mult) (hk:0<k):
    (1-(1-(t:ℚ)/(mult*k:ℚ)))*(mult:ℚ)*k=t:=by
  have hm':(mult:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hm)
  have hk':(k:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hk)
  field_simp
  ring
end SharpSparseBases.Algorithm.Binary.WeightedGreedyRoute
