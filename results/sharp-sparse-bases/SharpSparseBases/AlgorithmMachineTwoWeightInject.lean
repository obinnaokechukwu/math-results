module
public import SharpSparseBases.AlgorithmMachineTwoJobSourceStream

/-! Actual shared-scale numerator injection. Raw source descriptors have
field 10 empty. The actual sign bit selects one of two retained physical
low-endian magnitude words, whose reverse copy is placed in field 10.
The descriptor is then emitted by the real fixed-field writer. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoWeightInject
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | field (j : Fin 12) | raw | out | weight (a : Bool) | saved | spare
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | next | sign | load (a : Bool) (p : FieldPacket.Phase)
  | copy (a : Bool) (p : CopyWord.Phase) | write (p : FieldPacketWriter.Phase) | done | error deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def readSlot : FieldPacket.Bank→Bank | none=>.raw | some j=>.field j
def readLayout : Layout FieldPacket.Alphabet Alphabet:=⟨⟨readSlot,by intro a b h;cases a <;> cases b <;> simp_all [readSlot]⟩,fun _=>Equiv.refl Bool⟩
def copySlot (a : Bool) : CopyWord.Bank→Bank
  | .source=>.weight a | .saved=>.saved | .reverseCopy=>.field 10 | .forwardCopy=>.spare
def copyLayout (a : Bool) : Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot a,by intro j k h;cases j <;> cases k <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def writeSlot : FieldPacketWriter.Bank→Bank | none=>.out | some j=>.field j
def writeLayout : Layout FieldPacketWriter.Alphabet Alphabet:=⟨⟨writeSlot,by intro a b h;cases a <;> cases b <;> simp_all [writeSlot]⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .next=>.pop .raw (fun _ x=>x) (.goto fun
      | some true=>.sign | some false=>.done | none=>.error)
  | .sign=>.pop .raw (fun _ x=>x) (.goto fun | some a=>.load a (.marker 0) | none=>.error)
  | .load a p=>relocate readLayout (Phase.load a) (fun _=>.copy a (.read true)) (FieldPacket.machine p)
  | .copy a p=>relocate (copyLayout a) (Phase.copy a) (fun _=>.write (.start a 11)) (CopyWord.machine p)
  | .write p=>relocate writeLayout Phase.write (fun _=>.next) (FieldPacketWriter.machine p)
  | .done | .error=>.halt
def owners (weights : Bool→List Bool) (fields : Fin 12→List Bool) (raw out : List Bool):Bank→List Bool
  | .field j=>fields j | .raw=>raw | .out=>out | .weight a=>weights a | _=>[]
def cfg (p : Phase) (r : Reg) (weights : Bool→List Bool) (fields : Fin 12→List Bool) (raw out : List Bool):Cfg:=
  ⟨some p,r,owners weights fields raw out⟩
def input (weights : Bool→List Bool) (raw out : List Bool):Cfg:=cfg .next none weights (fun _=>[]) raw out
def output (weights : Bool→List Bool) (raw out : List Bool):Cfg:=⟨none,some false,owners weights (fun _=>[]) raw out⟩
def blank (fields : Fin 12→List Bool):Fin 12→List Bool:=Function.update fields 10 []
def injected (weights : Bool→List Bool) (a : Bool) (fields : Fin 12→List Bool):Fin 12→List Bool:=
  Function.update fields 10 (weights a).reverse
def rawPacket (a : Bool) (fields : Fin 12→List Bool):List Bool:=true::a::FieldPacket.wire (blank fields)
def actualPacket (weights : Bool→List Bool) (a : Bool) (fields : Fin 12→List Bool):List Bool:=
  true::a::FieldPacket.wire (injected weights a fields)
theorem stack_calls (p : Phase):stackCalls (machine p)≤4 := by
  cases p with
  | load a p=>rw [machine,relocate_calls];exact (FieldPacket.stack_calls p).trans (by decide)
  | copy a p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | write p=>rw [machine,relocate_calls];have h:=FieldPacketWriter.stack_calls p;omega
  | _=>simp [machine,stackCalls]

set_option linter.unusedSimpArgs false in
theorem header_run (weights : Bool→List Bool) (a : Bool) (fields : Fin 12→List Bool) (raw out : List Bool) :
    Ticks (TM2.step machine) 2 (input weights (rawPacket a fields++raw) out)
      (cfg (.load a (.marker 0)) (some a) weights (fun _=>[]) (FieldPacket.wire (blank fields)++raw) out) := by
  let tail:=FieldPacket.wire (blank fields)++raw
  have h : TM2.step machine (input weights (true::a::tail) out)=
      some (cfg .sign (some true) weights (fun _=>[]) (a::tail) out) := by
    simp [machine,TM2.step,TM2.stepAux,input,cfg,owners,Function.update];funext j;cases j <;> rfl
  have h' : TM2.step machine (cfg .sign (some true) weights (fun _=>[]) (a::tail) out)=
      some (cfg (.load a (.marker 0)) (some a) weights (fun _=>[]) tail out) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext j;cases j <;> rfl
  exact .cons h (.cons h' (.nil _))

theorem load_run (weights : Bool→List Bool) (a : Bool) (fields : Fin 12→List Bool) (raw out : List Bool) :
    Ticks (TM2.step machine) ((FieldPacket.wire (blank fields)).length+1)
      (cfg (.load a (.marker 0)) (some a) weights (fun _=>[]) (FieldPacket.wire (blank fields)++raw) out)
      (cfg (.copy a (.read true)) (some false) weights (blank fields) raw out) := by
  have h:=FieldPacket.read_all (blank fields) raw (some a)
  have hr : Related readLayout (Phase.load a) (fun _=>.copy a (.read true))
      (FieldPacket.cfg (some (.marker 0)) (some a) (fun _=>[]) (FieldPacket.wire (blank fields)++raw))
      (cfg (.load a (.marker 0)) (some a) weights (fun _=>[]) (FieldPacket.wire (blank fields)++raw) out) := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((owners weights (fun _=>[]) (FieldPacket.wire (blank fields)++raw) out (readSlot j))).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next readLayout (Phase.load a) (fun _=>.copy a (.read true)) FieldPacket.machine machine (fun _=>rfl) h hr
  have hget (j : FieldPacket.Bank) : u (readSlot j)=owners weights (blank fields) raw out (readSlot j) := by
    have h:=congrFun huv j;change (u (readSlot j)).map id=_ at h;rw [List.map_id] at h;cases j <;> exact h
  have he : u=owners weights (blank fields) raw out := by
    funext j;cases j with
    | field j=>exact hget (some j)
    | raw=>exact hget none
    | _=>apply huf;intro k;cases k <;> intro h <;> cases h
  subst u
  exact hu

theorem copy_run (weights : Bool→List Bool) (a : Bool) (fields : Fin 12→List Bool) (raw out : List Bool) :
    Ticks (TM2.step machine) (2*(weights a).length+3)
      (cfg (.copy a (.read true)) (some false) weights (blank fields) raw out)
      (cfg (.write (.start a 11)) none weights (injected weights a fields) raw out) := by
  have h:=CopyWord.encoded_reverse_copy (weights a) (some false)
  have hr : Related (copyLayout a) (Phase.copy a) (fun _=>.write (.start a 11))
      (CopyWord.cfg (some (.read true)) (some false) (weights a) [] [] [])
      (cfg (.copy a (.read true)) (some false) weights (blank fields) raw out) := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((owners weights (blank fields) raw out (copySlot a j))).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (copyLayout a) (Phase.copy a) (fun _=>.write (.start a 11))
    CopyWord.machine machine (fun _=>rfl) h hr
  have hget (j : CopyWord.Bank) : u (copySlot a j)=owners weights (injected weights a fields) raw out (copySlot a j) := by
    have h:=congrFun huv j;change (u (copySlot a j)).map id=_ at h
    rw [List.map_id] at h;cases j <;> exact h
  have he : u=owners weights (injected weights a fields) raw out := by
    funext j;cases j with
    | saved=>exact hget .saved
    | spare=>exact hget .forwardCopy
    | weight b=>
      by_cases hb:b=a
      · subst b;exact hget .source
      · apply huf;intro k;cases k <;> simp [copyLayout,copySlot,hb]
    | field j=>
      by_cases hj:j=10
      · subst j;exact hget .reverseCopy
      · have hf:=huf (.field j) (by intro k;cases k <;> simp [copyLayout,copySlot,hj])
        simpa [cfg,owners,blank,injected,Function.update_of_ne hj] using hf
    | raw | out=>apply huf;intro k;cases k <;> simp [copyLayout,copySlot]
  subst u
  exact hu

theorem write_run (weights : Bool→List Bool) (a : Bool) (fields : Fin 12→List Bool) (raw out : List Bool) :
    Ticks (TM2.step machine) (FieldPacketWriter.size (injected weights a fields) 12+2)
      (cfg (.write (.start a 11)) none weights (injected weights a fields) raw out)
      (input weights raw (actualPacket weights a fields++out)) := by
  have h:=FieldPacketWriter.encoded_job a (injected weights a fields) out
  have hr : Related writeLayout Phase.write (fun _=>.next)
      (FieldPacketWriter.input a (injected weights a fields) out)
      (cfg (.write (.start a 11)) none weights (injected weights a fields) raw out) := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((owners weights (injected weights a fields) raw out (writeSlot j))).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next writeLayout Phase.write (fun _=>.next) FieldPacketWriter.machine machine (fun _=>rfl) h hr
  have hget (j : FieldPacketWriter.Bank) : u (writeSlot j)=(input weights raw (actualPacket weights a fields++out)).stk (writeSlot j) := by
    have h:=congrFun huv j;change (u (writeSlot j)).map id=_ at h
    rw [List.map_id] at h;cases j <;> exact h
  have he : u=(input weights raw (actualPacket weights a fields++out)).stk := by
    funext j;cases j with
    | field j=>exact hget (some j)
    | out=>exact hget none
    | _=>apply huf;intro k;cases k <;> intro h <;> cases h
  subst u
  exact hu

def price (weights : Bool→List Bool) (a : Bool) (fields : Fin 12→List Bool):ℕ:=
  2+((FieldPacket.wire (blank fields)).length+1)+(2*(weights a).length+3)+
    (FieldPacketWriter.size (injected weights a fields) 12+2)
theorem one_packet (weights : Bool→List Bool) (a : Bool) (fields : Fin 12→List Bool) (raw out : List Bool) :
    Ticks (TM2.step machine) (price weights a fields)
      (input weights (rawPacket a fields++raw) out)
      (input weights raw (actualPacket weights a fields++out)) := by
  exact ticks_join (ticks_join (ticks_join (header_run weights a fields raw out) (load_run weights a fields raw out))
    (copy_run weights a fields raw out)) (write_run weights a fields raw out)

set_option linter.unusedSimpArgs false in
theorem finish_run (weights : Bool→List Bool) (raw out : List Bool):
    Ticks (TM2.step machine) 2 (input weights (false::raw) out) (output weights raw out) := by
  have h : TM2.step machine (input weights (false::raw) out)=
      some (cfg .done (some false) weights (fun _=>[]) raw out) := by
    simp [machine,TM2.step,TM2.stepAux,input,cfg,owners,Function.update];funext j;cases j <;> rfl
  exact .cons h (.cons rfl (.nil _))

abbrev Packet := Bool×(Fin 12→List Bool)
def rawStream (ps : List Packet):List Bool:=ps.flatMap (fun p=>rawPacket p.1 p.2)++[false]
def actualStream (weights : Bool→List Bool) (ps : List Packet):List Bool:=
  ps.flatMap (fun p=>actualPacket weights p.1 p.2)++[false]
def streamPrice (weights : Bool→List Bool) (ps : List Packet):ℕ:=(ps.map fun p=>price weights p.1 p.2).sum+2
theorem encoded_from (weights : Bool→List Bool) (ps : List Packet) (tail out : List Bool) :
    Ticks (TM2.step machine) (streamPrice weights ps)
      (input weights (rawStream ps++tail) out)
      (output weights tail (ps.reverse.flatMap (fun p=>actualPacket weights p.1 p.2)++out)) := by
  induction ps generalizing out with
  | nil=>exact finish_run weights tail out
  | cons p ps ih=>
    have h:=one_packet weights p.1 p.2 (rawStream ps++tail) out
    have h':=ih (actualPacket weights p.1 p.2++out)
    have ht:=ticks_join h h'
    simpa [rawStream,streamPrice,List.reverse_cons,List.flatMap_append,List.append_assoc,Nat.add_assoc] using ht
theorem encoded_stream (weights : Bool→List Bool) (ps : List Packet) :
    Ticks (TM2.step machine) (streamPrice weights ps)
      (input weights (rawStream ps) [false]) (output weights [] (actualStream weights ps.reverse)) := by
  simpa [actualStream] using encoded_from weights ps [] [false]

end SharpSparseBases.Algorithm.Binary.TwoWeightInject
