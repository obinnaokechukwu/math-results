module
public import SharpSparseBases.AlgorithmMachineCandidateFamilyJoin
public import SharpSparseBases.AlgorithmSourceCounts
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CandidateFamilyJoin
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
theorem payload_length (xs:List (List Bool)) (K:ℕ) (h:∀x∈xs,x.length=K):
    (CandidateQueueAppend.payload xs).length=xs.length*(2*K+2):=by
  have H:=TrialList.queueWire_length xs K h
  rw [CandidateQueueAppend.queue_payload,List.length_append,List.length_singleton] at H
  omega
theorem price_bound (single pivot:List (List Bool)) (K count:ℕ)
    (hs:∀x∈single,x.length=K) (hp:∀x∈pivot,x.length=K) (hcount:single.length+pivot.length≤count):
    price single pivot≤2*count*(2*K+2)+11:=by
  unfold price
  rw [payload_length single K hs,payload_length pivot K hp]
  have H:=Nat.mul_le_mul_right (2*K+2) hcount
  rw [Nat.add_mul] at H
  rw [Nat.mul_assoc]
  omega
theorem finite_support:∃S,TM1.Supports (tr machine) S:=SingletonTape.finite_support _
def inputSize (single pivot weighted:List (List Bool)):ℕ:=
  (TrialList.queueWire single).length+(TrialList.queueWire pivot).length+(TrialList.queueWire weighted).length
theorem input_bound (single pivot weighted:List (List Bool)) (r:Register):
    Bounded (cfg (some (.append false .reverse)) r (TrialList.queueWire single) (TrialList.queueWire pivot)
      (TrialList.queueWire weighted)).stk (inputSize single pivot weighted):=by
  intro k;cases k <;> simp [cfg,owners,inputSize] <;> omega
theorem encoded_one_tape (single pivot weighted:List (List Bool)) (r:Register):
    ∃z:TapeCfg Alphabet Phase Register,∃n≤SingletonTape.ordinaryClock (inputSize single pivot weighted) (price single pivot) 2,
      TrCfg (cfg none none [] [] (TrialList.queueWire (single++pivot++weighted))) z ∧
      Ticks (TM1.step (tr machine)) n
        (packedTape (inputSize single pivot weighted)
          (cfg (some (.append false .reverse)) r (TrialList.queueWire single) (TrialList.queueWire pivot)
            (TrialList.queueWire weighted))) z:=by
  exact SingletonTape.translated machine _ _ _ _ _ 2 (input_bound single pivot weighted r) (by rfl)
    stack_calls (encoded single pivot weighted r)

open SharpSparseBases.Algorithm WeightedGreedy
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,Fintype (Z i)] in
theorem sourceBoxes_length (order:List (Recount.Label R N Z)) (ts:List (Trial (Fin C) (GridBox R N Z))):
    (TrialList.sourceBoxes order ts).length=ts.length:=by simp [TrialList.sourceBoxes]
omit [∀i,Fintype (Z i)] in
theorem box_length (order:List (Recount.Label R N Z)) (ts:List (Trial (Fin C) (GridBox R N Z))):
    ∀b∈TrialList.sourceBoxes order ts,b.length=order.length:=by
  intro b hb;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hb
  simp [Recount.sourceRow]
theorem source_price_bound (order:∀i,List (Z i)) (ho:∀i a,a∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) (remaining:Finset (Fin C)):
    let O:=GreedyBox.canonicalOrder order
    let single:=TrialList.sourceBoxes O (allSingleTrials order E remaining costMid costLast)
    let pivot:=TrialList.sourceBoxes O (allPivotTrials order E remaining costMid costLast)
    price single pivot≤2*sourceCandidateBound d R N C (∏i,(order i).length)*(2*O.length+2)+11:=by
  intro O single pivot
  have hL:=congrArg List.length (sourceBoxes_families order ho seed E globalN A hN costMid costLast remaining)
  simp only [List.length_append,sourceBoxes_length] at hL
  have hB:=(allSourceTrials_length_bound order ho seed E globalN A remaining hN costMid costLast).trans
    (sourceCandidateBound_mono d R N _ (by simpa using Finset.card_le_univ remaining))
  change (allSourceTrials order ho seed E globalN A hN costMid costLast remaining).length≤sourceCandidateBound d R N C (∏i,(order i).length) at hB
  have hcount:single.length+pivot.length≤sourceCandidateBound d R N C (∏i,(order i).length):=by
    simp only [single,pivot,sourceBoxes_length];omega
  exact price_bound _ _ O.length _ (box_length _ _) (box_length _ _) hcount
end SharpSparseBases.Algorithm.Binary.CandidateFamilyJoin
