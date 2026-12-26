module
public import SharpSparseBases.AlgorithmMachineWeightedThresholdSource
public import SharpSparseBases.AlgorithmMachineReverseFieldQueue
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedThresholdMaster
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev TBank:=ThresholdTriples.Bank
abbrev CBank:=WeightedAttemptCycle.Bank
inductive Bank | triples (b:TBank) | cycle (b:CBank) | reverseTemp (b:ReverseFieldQueue.Bank) | out deriving DecidableEq
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | triples (p:ThresholdTriples.Phase) | convert (p:UnaryFalseMove.Phase) | cycle (p:WeightedAttemptCycle.Phase)
 | reverse (p:ReverseFieldQueue.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def triplesLayout:Layout ThresholdTriples.Alphabet Alphabet:=
  ⟨⟨Bank.triples,fun _ _ h=>Bank.triples.inj h⟩,fun _=>Equiv.refl Bool⟩
def stream:CBank:=.inr .stream
def gOwner:CBank:=.inl (.source 3)
def queueOwner:CBank:=.inl (.child .out)
def cycleSlot (b:CBank):Bank:=if b=stream then .triples .out else .cycle b
theorem cycleSlot_inj:Function.Injective cycleSlot:=by
  intro a b h
  by_cases ha:a=stream <;> by_cases hb:b=stream
  · exact ha.trans hb.symm
  · simp [cycleSlot,ha,hb] at h
  · simp [cycleSlot,ha,hb] at h
  · simpa [cycleSlot,ha,hb] using h
def cycleLayout:Layout WeightedAttemptCycle.Alphabet Alphabet:=
  ⟨⟨cycleSlot,cycleSlot_inj⟩,fun _=>Equiv.refl Bool⟩
def convertSlot:UnaryFalseMove.Bank→Bank | .source=>.triples .mult | .out=>.cycle gOwner
def convertLayout:Layout UnaryFalseMove.Alphabet Alphabet:=
  ⟨⟨convertSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def reverseSlot:ReverseFieldQueue.Bank→Bank
 | .input=>.cycle queueOwner | .out=>.out | b=>.reverseTemp b
def reverseLayout:Layout ReverseFieldQueue.Alphabet Alphabet:=
  ⟨⟨reverseSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
 | .triples p=>relocate triplesLayout Phase.triples (fun _=>.convert .next) (ThresholdTriples.machine p)
 | .convert p=>relocate convertLayout Phase.convert (fun _=>.cycle .next) (UnaryFalseMove.machine p)
 | .cycle p=>relocate cycleLayout Phase.cycle (fun _=>.reverse .next) (WeightedAttemptCycle.machine p)
 | .reverse p=>relocate reverseLayout Phase.reverse (fun _=>.done) (ReverseFieldQueue.machine p)
 | .done=>.load (fun _=>none) .halt
def owners (ts:TBank→List Bool) (cs:CBank→List Bool) (rev out:List Bool):Bank→List Bool
 | .triples b=>ts b | .cycle b=>cs b | .reverseTemp _=>rev | .out=>out
def cfg (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩
def tripleInput (r g:ℕ):ThresholdTriples.Cfg:=ThresholdTriples.cfg (some .lNext) none r 0 0 1 2 1 g 0 [] [false]
def tripleOutput (r g:ℕ):ThresholdTriples.Cfg:=
  ThresholdTriples.cfg none none 0 0 0 (r+1) 2 1 g 0 [] ((SharpSparseBases.Algorithm.thresholdAttempts r g).reverse.flatMap ThresholdTriples.tripleRecord++[false])
def cycleInput (R C N:ℕ) (I M Y mid:List Bool):CBank→List Bool:=
  WeightedAttemptCycle.owners (WeightedRawAttemptRearm.parked [false]) (WeightedAttemptCopy.raw R C N 0 I M Y mid) [] (fun _=>[])
def input (R C N r g:ℕ) (I M Y mid out:List Bool):Cfg:=
  cfg (some (.triples .lNext)) none (owners (tripleInput r g).stk (cycleInput R C N I M Y mid) [] out)
theorem triples_run (r g:ℕ) (cs:CBank→List Bool) (out:List Bool):
    ∃ n≤r*ThresholdTriples.lClock (r+1) g+2,Ticks (TM2.step machine) n
      (cfg (some (.triples .lNext)) none (owners (tripleInput r g).stk cs [] out))
      (cfg (some (.convert .next)) none (owners (tripleOutput r g).stk cs [] out)):=by
  obtain ⟨n,hn,h⟩:=ThresholdTriples.encoded_source_attempts r g
  have hr:Related triplesLayout Phase.triples (fun _=>.convert .next) (tripleInput r g)
      (cfg (some (.triples .lNext)) none (owners (tripleInput r g).stk cs [] out)):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change ((tripleInput r g).stk b).map id=(tripleInput r g).stk b;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next triplesLayout Phase.triples (fun _=>.convert .next)
    ThresholdTriples.machine machine (fun _=>rfl) h hr
  have he:u=owners (tripleOutput r g).stk cs [] out:=by
    funext b
    cases b with
    | triples b=>have e:=congrFun hp b;change (u (.triples b)).map id=_ at e;simpa [owners,tripleOutput,ThresholdTriples.cfg] using e
    | cycle b=>apply hf;intro q;change Bank.cycle b≠Bank.triples q;simp
    | reverseTemp b=>apply hf;intro q;change Bank.reverseTemp b≠Bank.triples q;simp
    | out=>apply hf;intro q;change Bank.out≠Bank.triples q;simp
  rw [he] at hu;exact ⟨n,hn,hu⟩
theorem convert_run (ts:TBank→List Bool) (cs:CBank→List Bool) (out:List Bool) (g:ℕ)
    (hG:ts .mult=List.replicate g true) (h0:cs gOwner=[]):
    Ticks (TM2.step machine) (g+2)
      (cfg (some (.convert .next)) none (owners ts cs [] out))
      (cfg (some (.cycle .next)) none
        (owners (Function.update ts .mult []) (Function.update cs gOwner (List.replicate g false)) [] out)):=by
  have hr:Related convertLayout Phase.convert (fun _=>.cycle .next)
      (UnaryFalseMove.cfg (some .next) none (List.replicate g true) [])
      (cfg (some (.convert .next)) none (owners ts cs [] out)):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    cases b with
    | source=>change (ts .mult).map id=List.replicate g true;simpa using hG
    | out=>change (cs gOwner).map id=[];simpa using h0
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next convertLayout Phase.convert (fun _=>.cycle .next)
    UnaryFalseMove.machine machine (fun _=>rfl) (UnaryFalseMove.encoded (List.replicate g true) [] none) hr
  simp only [List.length_replicate,List.append_nil] at hu hp
  have he:u=owners (Function.update ts .mult []) (Function.update cs gOwner (List.replicate g false)) [] out:=by
    funext b
    cases b with
    | triples b=>
      by_cases hb:b=.mult
      · subst b;have e:=congrFun hp UnaryFalseMove.Bank.source;change (u (.triples .mult)).map id=[] at e;simpa [owners] using e
      · change u (.triples b)=Function.update ts .mult [] b
        rw [Function.update_of_ne hb]
        apply hf;intro q;cases q <;> simp [convertLayout,convertSlot,hb]
    | cycle b=>
      by_cases hb:b=gOwner
      · subst b;have e:=congrFun hp UnaryFalseMove.Bank.out;change (u (.cycle gOwner)).map id=List.replicate g false at e;simpa [owners] using e
      · change u (.cycle b)=Function.update cs gOwner (List.replicate g false) b
        rw [Function.update_of_ne hb]
        apply hf;intro q;cases q <;> simp [convertLayout,convertSlot,hb]
    | reverseTemp b=>apply hf;intro q;cases q <;> simp [convertLayout,convertSlot]
    | out=>apply hf;intro q;cases q <;> simp [convertLayout,convertSlot]
  rw [he] at hu;exact hu
theorem cycle_view (ts:TBank→List Bool) (cs:CBank→List Bool) (out:List Bool):
    project cycleLayout (owners ts cs [] out)=Function.update cs stream (ts .out):=by
  funext b
  change (owners ts cs [] out (cycleSlot b)).map id=_
  rw [List.map_id]
  by_cases hb:b=stream
  · subst b;unfold cycleSlot;rw [ite_eq_left rfl,Function.update_self];rfl
  · unfold cycleSlot;rw [ite_eq_right hb,Function.update_of_ne hb];rfl
theorem cycle_run (ts:TBank→List Bool) (cs z:CBank→List Bool) (out:List Bool) (n:ℕ)
    (h:Ticks (TM2.step WeightedAttemptCycle.machine) n
      (WeightedAttemptCycle.cfg (some .next) none (Function.update cs stream (ts .out))) (WeightedAttemptCycle.cfg none none z)):
    ∃ s:Bank→List Bool,Ticks (TM2.step machine) n
      (cfg (some (.cycle .next)) none (owners ts cs [] out)) (cfg (some (.reverse .next)) none s) ∧
      project cycleLayout s=z ∧ (∀ b,s (.reverseTemp b)=[]) ∧ s .out=out:=by
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next cycleLayout Phase.cycle (fun _=>.reverse .next)
    WeightedAttemptCycle.machine machine (fun _=>rfl) h
    (b:=cfg (some (.cycle .next)) none (owners ts cs [] out)) ⟨rfl,rfl,cycle_view ts cs out⟩
  refine ⟨u,hu,hp,?_,?_⟩
  · intro q;apply hf;intro b;change Bank.reverseTemp q≠cycleSlot b
    by_cases hb:b=stream <;> simp [cycleSlot,hb]
  · apply hf;intro b;change Bank.out≠cycleSlot b
    by_cases hb:b=stream <;> simp [cycleSlot,hb]
theorem reverse_run (s:Bank→List Bool) (xs:List (List Bool)) (out:List Bool)
    (hQ:s (.cycle queueOwner)=TrialList.queueWire xs) (hRev:∀ b,s (.reverseTemp b)=[]) (hOut:s .out=out):
    ∃ t:Bank→List Bool,Ticks (TM2.step machine) ((xs.map (fun x=>7*x.length+11)).sum+3)
      (cfg (some (.reverse .next)) none s) (cfg none none t) ∧ t .out=ReverseFieldQueue.pushed xs out:=by
  have h1:=ReverseFieldQueue.allFields xs out none
  simp only [ite_self] at h1
  have h2:=ticks_one (ReverseFieldQueue.endStep (ReverseFieldQueue.pushed xs out) none)
  have h3:TM2.step ReverseFieldQueue.machine (ReverseFieldQueue.cfg (some .done) (some false) [] [] (ReverseFieldQueue.pushed xs out))=
    some (ReverseFieldQueue.cfg none (some false) [] [] (ReverseFieldQueue.pushed xs out)):=rfl
  have h:=ticks_join (ticks_join h1 h2) (ticks_one h3)
  have hr:Related reverseLayout Phase.reverse (fun _=>.done)
      (ReverseFieldQueue.cfg (some .next) none (TrialList.queueWire xs) [] out) (cfg (some (.reverse .next)) none s):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    cases b with
    | input=>change (s (.cycle queueOwner)).map id=TrialList.queueWire xs;simpa using hQ
    | word=>change (s (.reverseTemp .word)).map id=[];simpa using hRev .word
    | count=>change (s (.reverseTemp .count)).map id=[];simpa using hRev .count
    | rev=>change (s (.reverseTemp .rev)).map id=[];simpa using hRev .rev
    | emitCount=>change (s (.reverseTemp .emitCount)).map id=[];simpa using hRev .emitCount
    | emitRev=>change (s (.reverseTemp .emitRev)).map id=[];simpa using hRev .emitRev
    | out=>change (s .out).map id=out;simpa using hOut
  obtain ⟨u,hu,hp,_⟩:=halt_to_next reverseLayout Phase.reverse (fun _=>.done)
    ReverseFieldQueue.machine machine (fun _=>rfl) h hr
  have hlast:TM2.step machine (cfg (some .done) (some false) u)=some (cfg none none u):=rfl
  have e:=congrFun hp ReverseFieldQueue.Bank.out
  change (u .out).map id=ReverseFieldQueue.pushed xs out at e
  exact ⟨u,by simpa [Nat.add_assoc] using ticks_join hu (ticks_one hlast),by simpa using e⟩
end SharpSparseBases.Algorithm.Binary.WeightedThresholdMaster
