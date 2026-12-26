module
public import SharpSparseBases.AlgorithmMachineTwoDirectFeedbackSource
public import SharpSparseBases.AlgorithmMachineReverseFieldQueue
public import SharpSparseBases.AlgorithmMachineCandidateQueueAppend

/-! The feedback evaluator consumes candidates in REVERSE manuscript
order because it prepends each scored record. The actual sample
generator is forward, pivot and singleton generators reversed. Pay a
physical record reversal of the sample and prepend the other two
queues in reverse family order, preserving the original tie policy. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectQueue
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
open TwoSampleRowSource
inductive Bank | rev (j:ReverseFieldQueue.Bank) | pivot | single | work deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | rev (p:ReverseFieldQueue.Phase) | append (single:Bool) (p:CandidateQueueAppend.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def outOwner:Bank:=.rev .out
def revLayout:Layout ReverseFieldQueue.Alphabet Alphabet:=
  ⟨⟨Bank.rev,fun _ _ h=>Bank.rev.inj h⟩,fun _=>Equiv.refl Bool⟩
def appendSlot (single:Bool):CandidateQueueAppend.Bank→Bank
  | .front=>if single then .single else .pivot
  | .rev=>.work
  | .out=>outOwner
def appendLayout (single:Bool):Layout CandidateQueueAppend.Alphabet Alphabet:=
  ⟨⟨appendSlot single,by cases single <;> intro a b h <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def afterAppend (single:Bool):Phase:=if single then .done else .append true .reverse
def machine:Phase→Stmt
  | .rev p=>relocate revLayout Phase.rev (fun _=>.append false .reverse) (ReverseFieldQueue.machine p)
  | .append s p=>relocate (appendLayout s) (Phase.append s) (fun _=>afterAppend s) (CandidateQueueAppend.machine p)
  | .done=>.halt
def owners (sample pivot single out:List Bool):Bank→List Bool
  | .rev j=>ReverseFieldQueue.owners sample [] out j | .pivot=>pivot | .single=>single | .work=>[]
def cfg (q:Option Phase) (r:Register) (sample pivot single out:List Bool):Cfg:=⟨q,r,owners sample pivot single out⟩
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | rev p=>rw [machine,relocate_calls];exact ReverseFieldQueue.stack_calls p
  | append s p=>rw [machine,relocate_calls];exact (CandidateQueueAppend.stack_calls p).trans (by decide)
  | _=>decide
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Register)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Register} {r:Register} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,r,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some next,r,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>next) child machine hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu
set_option linter.unusedSimpArgs false
theorem rev_run (sample pivot single:List (List Bool)):
    Ticks (TM2.step machine) ((sample.map (fun x=>7*x.length+11)).sum+2)
      (cfg (some (.rev .next)) none (TrialList.queueWire sample) (TrialList.queueWire pivot) (TrialList.queueWire single) [false])
      (cfg (some (.append false .reverse)) (some false) [] (TrialList.queueWire pivot) (TrialList.queueWire single)
        (TrialList.queueWire sample.reverse)):=by
  apply stage revLayout Phase.rev (.append false .reverse) ReverseFieldQueue.machine (fun _=>rfl)
    (ReverseFieldQueue.encoded_reverse sample)
  · refine ⟨rfl,rfl,?_⟩;funext j
    change (ReverseFieldQueue.owners (TrialList.queueWire sample) [] [false] j).map id=_
    rw [List.map_id];rfl
  · funext j
    change (ReverseFieldQueue.owners [] [] (TrialList.queueWire sample.reverse) j).map id=_
    rw [List.map_id]
  · intro j hj;cases j <;> first | rfl | exact (hj _ rfl).elim
theorem pivot_run (pivot single out:List (List Bool)):
    Ticks (TM2.step machine) (2*(CandidateQueueAppend.payload pivot).length+5)
      (cfg (some (.append false .reverse)) (some false) [] (TrialList.queueWire pivot) (TrialList.queueWire single) (TrialList.queueWire out))
      (cfg (some (.append true .reverse)) none [] [] (TrialList.queueWire single) (TrialList.queueWire (pivot++out))):=by
  apply stage (appendLayout false) (Phase.append false) (.append true .reverse) CandidateQueueAppend.machine (fun _=>rfl)
      (CandidateQueueAppend.encoded_queue pivot out (some false))
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,appendLayout,appendSlot,outOwner,cfg,owners,ReverseFieldQueue.owners,CandidateQueueAppend.cfg,CandidateQueueAppend.owners]
  · funext j;cases j <;> simp [project,appendLayout,appendSlot,outOwner,owners,ReverseFieldQueue.owners,CandidateQueueAppend.owners]
  · intro j hj;cases j with
    | rev j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | pivot=>exact (hj .front rfl).elim
    | _=>rfl
theorem singleton_run (single out:List (List Bool)):
    Ticks (TM2.step machine) (2*(CandidateQueueAppend.payload single).length+5)
      (cfg (some (.append true .reverse)) none [] [] (TrialList.queueWire single) (TrialList.queueWire out))
      (cfg (some .done) none [] [] [] (TrialList.queueWire (single++out))):=by
  apply stage (appendLayout true) (Phase.append true) .done CandidateQueueAppend.machine (fun _=>rfl)
      (CandidateQueueAppend.encoded_queue single out none)
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,appendLayout,appendSlot,outOwner,cfg,owners,ReverseFieldQueue.owners,CandidateQueueAppend.cfg,CandidateQueueAppend.owners]
  · funext j;cases j <;> simp [project,appendLayout,appendSlot,outOwner,owners,ReverseFieldQueue.owners,CandidateQueueAppend.owners]
  · intro j hj;cases j with
    | rev j=>cases j <;> first | rfl | exact (hj .out rfl).elim
    | single=>exact (hj .front rfl).elim
    | _=>rfl
def price (sample pivot single:List (List Bool)):ℕ:=
  (sample.map (fun x=>7*x.length+11)).sum+2+(2*(CandidateQueueAppend.payload pivot).length+5)+
  (2*(CandidateQueueAppend.payload single).length+5)+1
theorem encoded (sample pivot single:List (List Bool)):
    Ticks (TM2.step machine) (price sample pivot single)
      (cfg (some (.rev .next)) none (TrialList.queueWire sample) (TrialList.queueWire pivot) (TrialList.queueWire single) [false])
      (cfg none none [] [] [] (TrialList.queueWire (single++pivot++sample.reverse))):=by
  have h1:=rev_run sample pivot single
  have h2:=pivot_run pivot single sample.reverse
  have h3:=singleton_run single (pivot++sample.reverse)
  have h4:Ticks (TM2.step machine) 1
      (cfg (some .done) none [] [] [] (TrialList.queueWire (single++(pivot++sample.reverse))))
      (cfg none none [] [] [] (TrialList.queueWire (single++(pivot++sample.reverse)))):=ticks_one rfl
  simpa [price,List.append_assoc] using ticks_join (ticks_join (ticks_join h1 h2) h3) h4
end SharpSparseBases.Algorithm.Binary.TwoDirectQueue
