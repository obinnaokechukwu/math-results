module
public import SharpSparseBases.AlgorithmMachineSingletonTape
public import SharpSparseBases.AlgorithmCandidateUnion
import Mathlib.Tactic
/-! Exact physical family queue combination. Weighted queues are already
in reverse source order; prepend pivot and then singleton queue by paid
sentinel joins. The three original queues are consumed, without a free
concatenation or reversal. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CandidateFamilyJoin
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | singleton | pivot | out | rev deriving DecidableEq,Repr,Fintype
inductive Phase | append (single:Bool) (p:CandidateQueueAppend.Phase) | done deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
def slot (single:Bool):CandidateQueueAppend.Bank→Bank
  | .front=>if single then .singleton else .pivot
  | .out=>.out | .rev=>.rev
def layout (single:Bool):Layout CandidateQueueAppend.Alphabet Alphabet:=
  ⟨⟨slot single,by intro a b e;cases single <;> cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def next (single:Bool) :Phase:=if single then .done else .append true .reverse
def machine:Phase→Stmt
  | .append single p=>relocate (layout single) (Phase.append single) (fun _=>next single) (CandidateQueueAppend.machine p)
  | .done=>.halt
def owners(single pivot out rev:List Bool):Bank→List Bool
  | .singleton=>single | .pivot=>pivot | .out=>out | .rev=>rev
def cfg (p:Option Phase) (v:Register) (single pivot out:List Bool):Cfg:=⟨p,v,owners single pivot out []⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | append b p=>rw [machine,relocate_calls];exact CandidateQueueAppend.stack_calls p
  | done=>decide
theorem appendPivot (single pivot weighted:List (List Bool)) (r:Register):
    Ticks (TM2.step machine) (2*(CandidateQueueAppend.payload pivot).length+5)
      (cfg (some (.append false .reverse)) r (TrialList.queueWire single) (TrialList.queueWire pivot) (TrialList.queueWire weighted))
      (cfg (some (.append true .reverse)) none (TrialList.queueWire single) [] (TrialList.queueWire (pivot++weighted))):=by
  obtain ⟨s,h,hp,hf⟩:=halt_to_next (layout false) (Phase.append false) (fun _=>next false)
    CandidateQueueAppend.machine machine (fun _=>rfl) (CandidateQueueAppend.encoded_queue pivot weighted r)
    (b:=cfg (some (.append false .reverse)) r (TrialList.queueWire single) (TrialList.queueWire pivot) (TrialList.queueWire weighted))
    ⟨rfl,rfl,by funext k;cases k <;> change List.map id _=_ <;> rw [List.map_id] <;> rfl⟩
  have he:s=owners (TrialList.queueWire single) [] (TrialList.queueWire (pivot++weighted)) []:=by
    funext k
    cases k with
    | singleton=>exact hf _ (by intro k e;cases k <;> cases e)
    | pivot=>have H:=congrFun hp .front;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | out=>have H:=congrFun hp .out;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | rev=>have H:=congrFun hp .rev;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  rw [he] at h
  exact h
theorem appendSingle (single out:List (List Bool)):
    Ticks (TM2.step machine) (2*(CandidateQueueAppend.payload single).length+5)
      (cfg (some (.append true .reverse)) none (TrialList.queueWire single) [] (TrialList.queueWire out))
      (cfg (some .done) none [] [] (TrialList.queueWire (single++out))):=by
  obtain ⟨s,h,hp,hf⟩:=halt_to_next (layout true) (Phase.append true) (fun _=>next true)
    CandidateQueueAppend.machine machine (fun _=>rfl) (CandidateQueueAppend.encoded_queue single out none)
    (b:=cfg (some (.append true .reverse)) none (TrialList.queueWire single) [] (TrialList.queueWire out))
    ⟨rfl,rfl,by funext k;cases k <;> change List.map id _=_ <;> rw [List.map_id] <;> rfl⟩
  have he:s=owners [] [] (TrialList.queueWire (single++out)) []:=by
    funext k
    cases k with
    | pivot=>exact hf _ (by intro k e;cases k <;> cases e)
    | singleton=>have H:=congrFun hp .front;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | out=>have H:=congrFun hp .out;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | rev=>have H:=congrFun hp .rev;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  rw [he] at h
  exact h
def price (single pivot:List (List Bool)):ℕ:=
  2*(CandidateQueueAppend.payload pivot).length+5+2*(CandidateQueueAppend.payload single).length+5+1
theorem encoded (single pivot weighted:List (List Bool)) (r:Register):
    Ticks (TM2.step machine) (price single pivot)
      (cfg (some (.append false .reverse)) r (TrialList.queueWire single) (TrialList.queueWire pivot) (TrialList.queueWire weighted))
      (cfg none none [] [] (TrialList.queueWire (single++pivot++weighted))):=by
  have h1:=appendPivot single pivot weighted r
  have h2:=appendSingle single (pivot++weighted)
  have h3:TM2.step machine (cfg (some .done) none [] [] (TrialList.queueWire (single++(pivot++weighted))))=
      some (cfg none none [] [] (TrialList.queueWire (single++(pivot++weighted)))):=rfl
  simpa [price,List.append_assoc,Nat.add_assoc] using ticks_join (ticks_join h1 h2) (ticks_one h3)
open SharpSparseBases.Algorithm WeightedGreedy
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,Fintype (Z i)] in
theorem sourceBoxes_append (order:List (Recount.Label R N Z)) (a b:List (Trial (Fin C) (GridBox R N Z))):
    TrialList.sourceBoxes order (a++b)=TrialList.sourceBoxes order b++TrialList.sourceBoxes order a:=by
  simp [TrialList.sourceBoxes,List.reverse_append,List.map_append]

theorem sourceBoxes_families (order:∀i,List (Z i)) (ho:∀i a,a∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) (remaining:Finset (Fin C)):
    let O:=GreedyBox.canonicalOrder order
    TrialList.sourceBoxes O (allSourceTrials order ho seed E globalN A hN costMid costLast remaining)=
      TrialList.sourceBoxes O (allSingleTrials order E remaining costMid costLast)++
      TrialList.sourceBoxes O (allPivotTrials order E remaining costMid costLast)++
      TrialList.sourceBoxes O (allSampleTrials order ho seed E globalN A remaining hN costMid costLast):=by
  intro O
  unfold allSourceTrials
  rw [SingletonGenerator.sourceBoxes_recount,sourceBoxes_append,sourceBoxes_append,List.append_assoc]

theorem encoded_source (order:∀i,List (Z i)) (ho:∀i a,a∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) (remaining:Finset (Fin C)) (r:Register):
    let O:=GreedyBox.canonicalOrder order
    let single:=TrialList.sourceBoxes O (allSingleTrials order E remaining costMid costLast)
    let pivot:=TrialList.sourceBoxes O (allPivotTrials order E remaining costMid costLast)
    let sample:=TrialList.sourceBoxes O (allSampleTrials order ho seed E globalN A remaining hN costMid costLast)
    Ticks (TM2.step machine) (price single pivot)
      (cfg (some (.append false .reverse)) r (TrialList.queueWire single) (TrialList.queueWire pivot) (TrialList.queueWire sample))
      (cfg none none [] [] (TrialList.queueWire (TrialList.sourceBoxes O (allSourceTrials order ho seed E globalN A hN costMid costLast remaining)))):=by
  intro O single pivot sample
  rw [sourceBoxes_families]
  exact encoded single pivot sample r
end SharpSparseBases.Algorithm.Binary.CandidateFamilyJoin
