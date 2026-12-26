module
public import SharpSparseBases.AlgorithmMachineWeightedAttemptCopy
public import SharpSparseBases.AlgorithmMachineUnaryFalseMove
public import SharpSparseBases.AlgorithmMachineThresholdTriples
public import SharpSparseBases.AlgorithmMachineRawHeader
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedAttemptCycle
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Child:=WeightedRawAttempt.Bank
abbrev HBank:=RawHeader.Bank 3
abbrev CBank:=WeightedAttemptCopy.Bank
abbrev Bank:=CBank⊕HBank
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | next | parse (p:RawHeader.Phase 3) | normalize (i:Fin 3) (p:UnaryFalseMove.Phase)
 | copy (p:WeightedAttemptCopy.Phase) | attempt (p:WeightedRawAttemptRearm.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def parseLayout:Layout (RawHeader.Alphabet 3) Alphabet:=
  ⟨⟨Sum.inr,fun _ _ h=>Sum.inr.inj h⟩,fun _=>Equiv.refl Bool⟩
def numeric (i:Fin 3):Child:=![WeightedAttemptCopy.num 3,WeightedAttemptCopy.num 5,.threshold] i
theorem numeric_inj:Function.Injective numeric:=by decide
def normalizeSlot (i:Fin 3):UnaryFalseMove.Bank→Bank
 | .source=>.inr (.field i) | .out=>.inl (.child (numeric i))
def normalizeLayout (i:Fin 3):Layout UnaryFalseMove.Alphabet Alphabet:=
  ⟨⟨normalizeSlot i,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copyLayout:Layout WeightedAttemptCopy.Alphabet Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def attemptLayout:Layout WeightedRawAttemptRearm.Alphabet Alphabet:=
  ⟨⟨fun b=>.inl (.child b),fun _ _ h=>FiniteFanout.Bank.child.inj (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
def afterNormalize (i:Fin 3):Phase:=
  if h:i.val+1<3 then .normalize ⟨i.val+1,h⟩ .next else .copy WeightedAttemptCopy.start
noncomputable def machine:Phase→Stmt
 | .next=>.pop (.inr .stream) (fun _ x=>x) (.branch (fun r=>r=some true)
     (.load (fun _=>none) (.goto fun _=>.parse (RawHeader.phaseAt 3 0))) (.goto fun _=>.done))
 | .parse p=>relocate parseLayout Phase.parse (fun _=>.normalize 0 .next) (RawHeader.machine p)
 | .normalize i p=>relocate (normalizeLayout i) (Phase.normalize i) (fun _=>afterNormalize i) (UnaryFalseMove.machine p)
 | .copy p=>relocate copyLayout Phase.copy (fun _=>.attempt (.run (.inventory .seed))) (WeightedAttemptCopy.machine p)
 | .attempt p=>relocate attemptLayout Phase.attempt (fun _=>.next) (WeightedRawAttemptRearm.machine p)
 | .done=>.load (fun _=>none) .halt
def owners (child:Child→List Bool) (src:Fin 8→List Bool) (stream:List Bool) (fields:Fin 3→List Bool):Bank→List Bool
 | .inl b=>FiniteFanout.owners child src b
 | .inr b=>(RawHeader.output fields stream).stk b
def cfg (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩
def state (p:Option Phase) (r:Register) (child:Child→List Bool) (src:Fin 8→List Bool) (stream:List Bool) (fields:Fin 3→List Bool):Cfg:=
  cfg p r (owners child src stream fields)
def tripleFields (l k t:ℕ):Fin 3→List Bool:=![List.replicate l true,List.replicate k true,List.replicate t true]
theorem triple_wire (l k t:ℕ):ThresholdTriples.record l k t=
    true::RawHeader.wireFrom (tripleFields l k t) 0:=by
  simp [ThresholdTriples.record,ThresholdTriples.tok,RawHeader.wireFrom,RawHeader.pending,tripleFields,List.ofFn_succ,List.append_assoc]
theorem parse_run (child:Child→List Bool) (src:Fin 8→List Bool) (tail:List Bool) (l k t:ℕ):
    Ticks (TM2.step machine) (RawHeader.costFrom (tripleFields l k t) 0+2)
      (state (some .next) none child src (ThresholdTriples.record l k t++tail) (fun _=>[]))
      (state (some (.normalize 0 .next)) none child src tail (tripleFields l k t)):=by
  let fs:=tripleFields l k t
  have h0:TM2.step machine (state (some .next) none child src (ThresholdTriples.record l k t++tail) (fun _=>[]))=
    some (state (some (.parse (RawHeader.phaseAt 3 0))) none child src (RawHeader.wireFrom fs 0++tail) (fun _=>[])):=by
    rw [triple_wire]
    simp [machine,state,cfg,owners,RawHeader.output,RawHeader.clean,RawHeader.cfg,RawHeader.owners,TM2.step,TM2.stepAux,fs]
    funext b;cases b <;> first | rfl | (rename_i a;cases a <;> rfl)
  have hr:Related parseLayout Phase.parse (fun _=>.normalize 0 .next) (RawHeader.input fs tail)
      (state (some (.parse (RawHeader.phaseAt 3 0))) none child src (RawHeader.wireFrom fs 0++tail) (fun _=>[])):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    change ((RawHeader.output (fun _=>[]) (RawHeader.wireFrom fs 0++tail)).stk b).map id=(RawHeader.input fs tail).stk b
    rw [List.map_id];rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next parseLayout Phase.parse (fun _=>.normalize 0 .next)
    RawHeader.machine machine (fun _=>rfl) (RawHeader.encoded_header fs tail) hr
  have he:u=owners child src tail fs:=by
    funext b
    cases b with
    | inr b=>have e:=congrFun hp b;change (u (.inr b)).map id=_ at e;simpa [owners,RawHeader.output,RawHeader.clean,RawHeader.cfg] using e
    | inl b=>apply hf;intro q;change Sum.inl b≠Sum.inr q;simp
  rw [he] at hu
  have h:=ticks_join (ticks_one h0) hu
  change Ticks (TM2.step machine) (1+(RawHeader.costFrom (tripleFields l k t) 0+1)) _ _ at h
  convert h using 1 <;> first | rfl | omega
theorem normalize_run (i:Fin 3) (child:Child→List Bool) (src:Fin 8→List Bool) (tail:List Bool) (fields:Fin 3→List Bool)
    (hBlank:child (numeric i)=[]):
    Ticks (TM2.step machine) ((fields i).length+2)
      (state (some (.normalize i .next)) none child src tail fields)
      (state (some (afterNormalize i)) none (Function.update child (numeric i) (List.replicate (fields i).length false))
        src tail (Function.update fields i [])):=by
  have hr:Related (normalizeLayout i) (Phase.normalize i) (fun _=>afterNormalize i)
      (UnaryFalseMove.cfg (some .next) none (fields i) []) (state (some (.normalize i .next)) none child src tail fields):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    cases b with
    | source=>change (fields i).map id=fields i;simp
    | out=>change (child (numeric i)).map id=[];simp [hBlank]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (normalizeLayout i) (Phase.normalize i) (fun _=>afterNormalize i)
    UnaryFalseMove.machine machine (fun _=>rfl) (UnaryFalseMove.encoded (fields i) [] none) hr
  simp only [List.append_nil] at hp
  let z:=Function.update child (numeric i) (List.replicate (fields i).length false)
  let fs:=Function.update fields i []
  have he:u=owners z src tail fs:=by
    funext b
    cases b with
    | inl b=>
      cases b with
      | child b=>
        by_cases hb:b=numeric i
        · subst b;have e:=congrFun hp UnaryFalseMove.Bank.out
          change (u (.inl (.child (numeric i)))).map id=List.replicate (fields i).length false at e
          simpa [owners,FiniteFanout.owners,z] using e
        · change u (.inl (.child b))=z b
          unfold z;rw [Function.update_of_ne hb]
          apply hf;intro q;cases q <;> simp [normalizeLayout,normalizeSlot,hb]
      | source j=>apply hf;intro q;cases q <;> simp [normalizeLayout,normalizeSlot]
      | work=>apply hf;intro q;cases q <;> simp [normalizeLayout,normalizeSlot]
    | inr b=>
      cases b with
      | field j=>
        by_cases hj:j=i
        · subst j;have e:=congrFun hp UnaryFalseMove.Bank.source;change (u (.inr (.field i))).map id=[] at e
          simpa [owners,RawHeader.output,RawHeader.clean,RawHeader.cfg,RawHeader.owners,fs] using e
        · change u (.inr (.field j))=fs j
          unfold fs;rw [Function.update_of_ne hj]
          apply hf;intro q;cases q <;> simp [normalizeLayout,normalizeSlot,hj]
      | stream=>apply hf;intro q;cases q <;> simp [normalizeLayout,normalizeSlot]
      | count=>apply hf;intro q;cases q <;> simp [normalizeLayout,normalizeSlot]
      | rev=>apply hf;intro q;cases q <;> simp [normalizeLayout,normalizeSlot]
  rw [he] at hu;exact hu
theorem normalize_all (src:Fin 8→List Bool) (tail out:List Bool) (l k t:ℕ):
    Ticks (TM2.step machine) (l+k+t+6)
      (state (some (.normalize 0 .next)) none (WeightedRawAttemptRearm.parked out) src tail (tripleFields l k t))
      (state (some (.copy WeightedAttemptCopy.start)) none (WeightedAttemptCopy.partialWords l k t out) src tail (fun _=>[])):=by
  let s:=WeightedRawAttemptRearm.parked out
  let fs:=tripleFields l k t
  let s1:=Function.update s (numeric 0) (List.replicate l false)
  let f1:=Function.update fs 0 []
  let s2:=Function.update s1 (numeric 1) (List.replicate k false)
  let f2:=Function.update f1 1 []
  let s3:=Function.update s2 (numeric 2) (List.replicate t false)
  let f3:=Function.update f2 2 []
  have h1:=normalize_run 0 s src tail fs rfl
  have h2:=normalize_run 1 s1 src tail f1 rfl
  have h3:=normalize_run 2 s2 src tail f2 rfl
  have hS:s3=WeightedAttemptCopy.partialWords l k t out:=by
    funext b
    cases b with
    | inventory b=>cases b with
      | ar b=>cases b with
        | source i=>fin_cases i <;> rfl
        | _=>rfl
      | ctx b=>cases b <;> rfl
      | scalar b=>cases b <;> rfl
      | _=>rfl
    | _=>rfl
  have hF:f3=fun _=>[]:=by funext b;fin_cases b <;> rfl
  have hL:(fs 0).length=l:=by simp [fs,tripleFields]
  have hK:(f1 1).length=k:=by simp [f1,fs,tripleFields]
  have hT:(f2 2).length=t:=by simp [f2,f1,fs,tripleFields]
  rw [hL] at h1
  rw [hK] at h2
  rw [hT] at h3
  change Ticks (TM2.step machine) (l+2) (state (some (.normalize 0 .next)) none s src tail fs)
    (state (some (.normalize 1 .next)) none s1 src tail f1) at h1
  change Ticks (TM2.step machine) (k+2) (state (some (.normalize 1 .next)) none s1 src tail f1)
    (state (some (.normalize 2 .next)) none s2 src tail f2) at h2
  change Ticks (TM2.step machine) (t+2) (state (some (.normalize 2 .next)) none s2 src tail f2)
    (state (some (.copy WeightedAttemptCopy.start)) none s3 src tail f3) at h3
  rw [hS,hF] at h3
  have h:=ticks_join (ticks_join h1 h2) h3
  convert h using 1;omega
theorem copy_run (R C N B g k t:ℕ) (I M Y mid out tail:List Bool):
    let src:=WeightedAttemptCopy.raw R C N g I M Y mid
    Ticks (TM2.step machine) (LocalRouteCopy.priceFrom id 0 src+1)
      (state (some (.copy WeightedAttemptCopy.start)) none (WeightedAttemptCopy.partialWords B k t out) src tail (fun _=>[]))
      (state (some (.attempt (.run (.inventory .seed)))) none (WeightedRawAttempt.input R C N B g k t I M Y mid out).stk src tail (fun _=>[])):=by
  intro src
  let pre:=WeightedAttemptCopy.partialWords B k t out
  let z:=(WeightedRawAttempt.input R C N B g k t I M Y mid out).stk
  have hr:Related copyLayout Phase.copy (fun _=>.attempt (.run (.inventory .seed)))
      (WeightedAttemptCopy.cfg (some WeightedAttemptCopy.start) pre src)
      (state (some (.copy WeightedAttemptCopy.start)) none pre src tail (fun _=>[])):=by
    refine ⟨rfl,rfl,?_⟩;funext b
    change (FiniteFanout.owners pre src b).map id=FiniteFanout.owners pre src b;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.attempt (.run (.inventory .seed)))
    WeightedAttemptCopy.machine machine (fun _=>rfl) (WeightedAttemptCopy.encoded R C N B g k t I M Y mid out) hr
  have he:u=owners z src tail (fun _=>[]):=by
    funext b;cases b with
    | inl b=>have e:=congrFun hp b;change (u (.inl b)).map id=FiniteFanout.owners z src b at e;simpa [owners] using e
    | inr b=>apply hf;intro q;change Sum.inr b≠Sum.inl q;simp
  rw [he] at hu;exact hu
theorem attempt_run (s:Child→List Bool) (src:Fin 8→List Bool) (tail out:List Bool) (n:ℕ)
    (h:Ticks (TM2.step WeightedRawAttemptRearm.machine) n
      (WeightedRawAttemptRearm.cfg (some (.run (.inventory .seed))) none s)
      (WeightedRawAttemptRearm.cfg none none (WeightedRawAttemptRearm.parked out))):
    Ticks (TM2.step machine) n (state (some (.attempt (.run (.inventory .seed)))) none s src tail (fun _=>[]))
      (state (some .next) none (WeightedRawAttemptRearm.parked out) src tail (fun _=>[])):=by
  have hr:Related attemptLayout Phase.attempt (fun _=>.next)
    (WeightedRawAttemptRearm.cfg (some (.run (.inventory .seed))) none s)
    (state (some (.attempt (.run (.inventory .seed)))) none s src tail (fun _=>[])):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (s b).map id=s b;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next attemptLayout Phase.attempt (fun _=>.next)
    WeightedRawAttemptRearm.machine machine (fun _=>rfl) h hr
  have he:u=owners (WeightedRawAttemptRearm.parked out) src tail (fun _=>[]):=by
    funext b
    cases b with
    | inl b=>cases b with
      | child b=>have e:=congrFun hp b;change (u (.inl (.child b))).map id=WeightedRawAttemptRearm.parked out b at e;simpa [owners,FiniteFanout.owners] using e
      | source j=>apply hf;intro q;change Sum.inl (FiniteFanout.Bank.source j)≠Sum.inl (FiniteFanout.Bank.child q);simp
      | work=>apply hf;intro q;change Sum.inl FiniteFanout.Bank.work≠Sum.inl (FiniteFanout.Bank.child q);simp
    | inr b=>apply hf;intro q;change Sum.inr b≠Sum.inl (FiniteFanout.Bank.child q);simp
  rw [he] at hu;exact hu
end SharpSparseBases.Algorithm.Binary.WeightedAttemptCycle
