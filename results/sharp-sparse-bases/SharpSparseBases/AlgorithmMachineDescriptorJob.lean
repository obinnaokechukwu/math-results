module
public import SharpSparseBases.AlgorithmMachineDescriptorFactorSource
public import SharpSparseBases.AlgorithmMachineFieldPacketWriter

/-! Actual source descriptor factor output feeds the raw job packet
writer by physical aliasing into field 4, which is absent initially.
Other ready scalar fields are supplied physically and consumed by writer.
This is not yet the source descriptor enumerator or scalar multiplier generator. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorJob
open Turing ConditionalTM2 CountedStackCompiler StackLinker
open SharpSparseBases.Algorithm
inductive Bank | core (k : DescriptorFactor.Bank) | writer (k : FieldPacketWriter.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | core (p : DescriptorFactor.Phase) | writer (p : FieldPacketWriter.Phase) | done
deriving DecidableEq
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def factorField : FieldPacket.Bank:=some 4
def factorBank : DescriptorFactor.Bank:=.factor .out
def coreLayout : Layout DescriptorFactor.Alphabet Alphabet:=⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def writerSlot (k : FieldPacketWriter.Bank) : Bank:=if k=factorField then .core factorBank else .writer k
def writerLayout : Layout FieldPacketWriter.Alphabet Alphabet:=
 ⟨⟨writerSlot,by
    intro k l h
    by_cases hk:k=factorField <;> by_cases hl:l=factorField
    · exact hk.trans hl.symm
    · simp [writerSlot,hk,hl] at h
    · simp [writerSlot,hk,hl] at h
    · simpa [writerSlot,hk,hl] using h⟩,fun _=>Equiv.refl Bool⟩
def machine (m : TokenTagStream.Mode) (sign : Bool) : Phase→Stmt
 | .core p=>relocate coreLayout Phase.core (fun _=>.writer (.start sign 11)) (DescriptorFactor.machine m p)
 | .writer p=>relocate writerLayout Phase.writer (fun _=>.done) (FieldPacketWriter.machine p)
 | .done=>.halt
def owners (core : DescriptorFactor.Bank→List Bool) (writer : FieldPacketWriter.Bank→List Bool) : Bank→List Bool
 | .core k=>core k | .writer k=>writer k
def ready (fields : Fin 12→List Bool) (out : List Bool) : FieldPacketWriter.Bank→List Bool:=FieldPacket.owners (Function.update fields 4 []) out

def input {R C N : ℕ} (m : TokenTagStream.Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j a d : ℕ) (pre : List ℕ) (l b w : ℕ)
    (fields : Fin 12→List Bool) (out : List Bool):Cfg:=
  ⟨some (.core (.raw .prefix)),none,owners (DescriptorFactor.input m I marks x y c i j a d pre l b w).stk (ready fields out)⟩

theorem stack_calls (m : TokenTagStream.Mode) (sign : Bool) (p : Phase):stackCalls (machine m sign p)≤6:=by
  cases p with
  | core p=>rw [machine,relocate_calls];exact DescriptorFactor.stack_calls m p
  | writer p=>rw [machine,relocate_calls];have h:=FieldPacketWriter.stack_calls p;omega
  | done=>simp [machine,stackCalls]

theorem encoded_source {R C N B : ℕ} (m : TokenTagStream.Mode) (sign : Bool) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j : Fin B) (a d : Fin N)
    (k : ℕ) (u : ℚ) (pre : List (ColumnToken B N)) (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (b w : ℕ) (hb:0<b) (hw:0<w)
    (fields : Fin 12→List Bool) (wire : List Bool):
    let ranks:=pre.map (fun t=>t.2.val)
    let l:=B-pre.length
    let descr:WeightedTagSource.Descr B N:=⟨TokenTagStream.descriptorKind m I marks x y c i j a d,k,u⟩
    let payload:=CompactFactor.factorsWire b w (aggregate (sampleOf (WeightedTagSource.term descr).factors pre ((columnSupports B N).drop pre.length))).reverse
    let actual:=Function.update fields 4 payload
    ∃ n≤DescriptorFactor.price m I marks x y c i.val j.val a.val d.val ranks l b w+FieldPacketWriter.size actual 12+3,∃ out:Cfg,
      Ticks (TM2.step (machine m sign)) n (input m I marks x y c i.val j.val a.val d.val ranks l b w fields wire) out ∧ out.l=none ∧ out.var=none ∧
      out.stk (.core (.raw .prefix))=RawTokenStream.prefixWire ranks ∧
      out.stk (.core (.desc .tableI))=DenseRowRead.dense I ∧ out.stk (.core (.desc .tableM))=DenseRowRead.markedDense I marks ∧
      out.stk (.writer none)=true::sign::FieldPacket.wire actual++wire ∧ out.stk (.core factorBank)=[] := by
  intro ranks l descr payload actual
  let X:=input m I marks x y c i.val j.val a.val d.val ranks l b w fields wire
  obtain ⟨n,hn,out,h,hl,hv,hpre,hI,hM,ho⟩:=DescriptorFactor.encoded_source m I marks x y c i j a d k u pre hp b w hb hw
  have hr : Related coreLayout Phase.core (fun _=>.writer (.start sign 11))
      (DescriptorFactor.input m I marks x y c i.val j.val a.val d.val ranks l b w) X:=by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((DescriptorFactor.input m I marks x y c i.val j.val a.val d.val ranks l b w).stk k).map id=_;rw [List.map_id]
  have hout:out=⟨none,none,out.stk⟩:=by cases out;simp_all
  rw [hout] at h
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next coreLayout Phase.core (fun _=>.writer (.start sign 11))
    (DescriptorFactor.machine m) (machine m sign) (fun _=>rfl) h hr
  have hcore (k : DescriptorFactor.Bank):s (.core k)=out.stk k:=by
    have hh:=congrFun hsv k;change (s (.core k)).map id=_ at hh;rw [List.map_id] at hh;exact hh
  have hwframe (k : FieldPacketWriter.Bank):s (.writer k)=ready fields wire k:=by
    apply hsf;intro z;cases z <;> simp [coreLayout]
  have hW:=FieldPacketWriter.encoded_job sign actual wire
  have hrel:Related writerLayout Phase.writer (fun _=>.done) (FieldPacketWriter.input sign actual wire)
      ⟨some (.writer (.start sign 11)),none,s⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s (writerSlot k)).map id=_;rw [List.map_id]
    by_cases hk:k=factorField
    · subst k;rw [writerSlot,ite_eq_left rfl,hcore]
      simpa [factorField,factorBank,FieldPacketWriter.input,FieldPacketWriter.cfg,FieldPacket.owners,actual] using ho
    · rw [writerSlot,ite_eq_right hk,hwframe]
      cases k with
      | none=>rfl
      | some i=>
        have hi:i≠4:=fun e=>hk (by rw [e];rfl)
        simp [ready,actual,FieldPacketWriter.input,FieldPacketWriter.cfg,FieldPacket.owners,Function.update_of_ne hi]
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next writerLayout Phase.writer (fun _=>.done)
    FieldPacketWriter.machine (machine m sign) (fun _=>rfl) hW hrel
  change ∀ j,(∀ k,j≠writerLayout.slot k)→t j=s j at htf
  have hwget (k : FieldPacketWriter.Bank):t (writerSlot k)=(FieldPacketWriter.output sign actual wire).stk k:=by
    have hh:=congrFun htv k;change (t (writerSlot k)).map id=_ at hh;rw [List.map_id] at hh;exact hh
  let fin:Cfg:=⟨none,none,t⟩
  have he:TM2.step (machine m sign) ⟨some .done,none,t⟩=some fin:=rfl
  refine ⟨n+(FieldPacketWriter.size actual 12+2)+1,by change n≤DescriptorFactor.price m I marks x y c i.val j.val a.val d.val ranks l b w at hn;omega,fin,ticks_join (ticks_join hs ht) (ticks_one he),rfl,rfl,?_,?_,?_,?_,?_⟩
  · change t (.core (.raw .prefix))=_
    rw [htf _ (by intro z;change _≠writerSlot z;unfold writerSlot;split <;> simp [factorBank]),hcore]
    exact hpre
  · change t (.core (.desc .tableI))=_
    rw [htf _ (by intro z;change _≠writerSlot z;unfold writerSlot;split <;> simp [factorBank]),hcore]
    exact hI
  · change t (.core (.desc .tableM))=_
    rw [htf _ (by intro z;change _≠writerSlot z;unfold writerSlot;split <;> simp [factorBank]),hcore]
    exact hM
  · exact hwget none
  · exact hwget factorField
end SharpSparseBases.Algorithm.Binary.DescriptorJob
