module
public import SharpSparseBases.AlgorithmMachineWeightedMaskFactorsClock
public import SharpSparseBases.AlgorithmMachineFieldPacketWriter

/-! The actual compact-factor output is aliased into field 4 of the
physical raw score packet writer; every other ready field is framed.
Membership masks remain physically preserved. No factor encoding is
supplied to the packet writer's aliased input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedJobPack
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank | core (k : WeightedMaskFactors.Bank) | writer (k : FieldPacketWriter.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | core (p : WeightedMaskFactors.Phase) | writer (p : FieldPacketWriter.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def factorField : FieldPacket.Bank:=some 4
def factorBank : WeightedMaskFactors.Bank:=.factor .out
def coreLayout : Layout WeightedMaskFactors.Alphabet Alphabet:=⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def writerSlot (k : FieldPacketWriter.Bank) : Bank:=
  if k=factorField then .core factorBank else .writer k
def writerLayout : Layout FieldPacketWriter.Alphabet Alphabet:=
  ⟨⟨writerSlot,by
    intro k l h
    by_cases hk:k=factorField <;> by_cases hl:l=factorField
    · exact hk.trans hl.symm
    · simp [writerSlot,hk,hl] at h
    · simp [writerSlot,hk,hl] at h
    · simpa [writerSlot,hk,hl] using h⟩,fun _=>Equiv.refl Bool⟩
def machine (a : Bool) : Phase→Stmt
 | .core p=>relocate coreLayout Phase.core (fun _=>.writer (.start a 11)) (WeightedMaskFactors.machine p)
 | .writer p=>relocate writerLayout Phase.writer (fun _=>.done) (FieldPacketWriter.machine p)
 | .done=>.halt
def owners (core : WeightedMaskFactors.Bank→List Bool) (writer : FieldPacketWriter.Bank→List Bool) : Bank→List Bool
 | .core k=>core k
 | .writer k=>writer k
def ready (fields : Fin 12→List Bool) (out : List Bool) : FieldPacketWriter.Bank→List Bool:=
  FieldPacket.owners (Function.update fields 4 []) out
def payload (b w : ℕ) (ts : List (List WeightedTag.Tag)) : List Bool:=
  CompactFactor.factorsWire b w ((ts.map WeightedFactor.supportFactor).reverse)
def actualFields (b w : ℕ) (ts : List (List WeightedTag.Tag)) (fields : Fin 12→List Bool) : Fin 12→List Bool :=
  Function.update fields 4 (payload b w ts)
def input (b w : ℕ) (mask : List Bool) (req : List Recount.Request) (fields : Fin 12→List Bool) (out : List Bool) : Cfg:=
  ⟨some (.core (.read .request)),none,owners (WeightedMaskFactors.input b w mask req).stk (ready fields out)⟩
def output (a : Bool) (b w : ℕ) (mask : List Bool) (ts : List (List WeightedTag.Tag)) (fields : Fin 12→List Bool) (out : List Bool) : Cfg:=
  ⟨none,none,owners (Function.update (WeightedMaskFactors.output b w mask ts).stk factorBank [])
    (FieldPacketWriter.output a (actualFields b w ts fields) out).stk⟩

theorem stack_calls (a : Bool) (p : Phase) : stackCalls (machine a p)≤4 := by
  cases p with
  | core p=>rw [machine,relocate_calls];exact WeightedMaskFactors.stack_calls p
  | writer p=>rw [machine,relocate_calls];have h:=FieldPacketWriter.stack_calls p;omega
  | done=>decide +revert

theorem encoded_job (a : Bool) (b w : ℕ) (mask : List Bool) (req : List Recount.Request)
    (ts : List (List WeightedTag.Tag)) (fields : Fin 12→List Bool) (out : List Bool)
    (hb : 0<b) (hw : 0<w) (hv : WeightedMask.valid mask req)
    (he : req.map (Recount.requestHit mask)=WeightedFactors.wire ts) :
    ∃ n≤Recount.clock req+WeightedFactors.loopPrice b w ts+2+
      FieldPacketWriter.size (actualFields b w ts fields) 12+3,
      Ticks (TM2.step (machine a)) n (input b w mask req fields out)
        (output a b w mask ts fields out) := by
  obtain ⟨n,hn,h⟩:=WeightedMaskFactors.encoded_raw_factors b w mask req ts hb hw hv he
  have hr : Related coreLayout Phase.core (fun _=>.writer (.start a 11))
      (WeightedMaskFactors.input b w mask req) (input b w mask req fields out) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((WeightedMaskFactors.input b w mask req).stk k).map id=_;rw [List.map_id]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next coreLayout Phase.core (fun _=>.writer (.start a 11))
    WeightedMaskFactors.machine (machine a) (fun _=>rfl) h hr
  have hcore : ∀ k,s (.core k)=(WeightedMaskFactors.output b w mask ts).stk k := by
    intro k;have hh:=congrFun hsv k;change (s (.core k)).map id=_ at hh;simpa [WeightedMaskFactors.output] using hh
  have hwriter : ∀ k,s (.writer k)=ready fields out k := by
    intro k;apply hsf;intro j;cases j <;> decide +revert
  have hW:=FieldPacketWriter.encoded_job a (actualFields b w ts fields) out
  have hrW : Related writerLayout Phase.writer (fun _=>.done)
      (FieldPacketWriter.input a (actualFields b w ts fields) out)
      ⟨some (.writer (.start a 11)),none,s⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s (writerSlot k)).map id=_
    rw [List.map_id]
    by_cases h:k=factorField
    · subst k;rw [writerSlot,ite_eq_left rfl,hcore]
      simp [factorField,factorBank,WeightedMaskFactors.output,WeightedMaskFactors.owners,WeightedFactor.owners,payload,
        FieldPacketWriter.input,FieldPacketWriter.cfg,FieldPacket.owners,actualFields]
    · rw [writerSlot,ite_eq_right h,hwriter]
      cases k with
      | none=>rfl
      | some i=>
        have hi : i≠4:=fun e=>h (by rw [e];rfl)
        simp [ready,actualFields,FieldPacketWriter.input,FieldPacketWriter.cfg,FieldPacket.owners,Function.update_of_ne hi]
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next writerLayout Phase.writer (fun _=>.done)
     FieldPacketWriter.machine (machine a) (fun _=>rfl) hW hrW
  have hget (k : FieldPacketWriter.Bank) : t (writerSlot k)=(FieldPacketWriter.output a (actualFields b w ts fields) out).stk k := by
    have hh:=congrFun htv k;change (t (writerSlot k)).map id=_ at hh;simpa [FieldPacketWriter.output] using hh
  have heq : t=(output a b w mask ts fields out).stk := by
    funext k
    cases k with
    | core k=>
      by_cases hk:k=factorBank
      · subst k
        have hh:=hget factorField
        rw [writerSlot,ite_eq_left rfl] at hh
        simpa [output,owners,Function.update_self,FieldPacketWriter.output,FieldPacket.owners,factorField,factorBank] using hh
      · have hh : t (.core k)=s (.core k) := by
          apply htf;intro j
          change Bank.core k ≠ writerSlot j
          unfold writerSlot;split
          · intro eq;exact hk (Bank.core.inj eq)
          · intro eq;cases eq
        rw [hh,hcore]
        simp [output,owners,Function.update_of_ne hk]
    | writer k=>
      by_cases hk:k=factorField
      · have hh : t (.writer k)=s (.writer k) := by
          apply htf;intro j
          change Bank.writer k ≠ writerSlot j
          unfold writerSlot;split
          · intro eq;cases eq
          · intro eq;have he:=Bank.writer.inj eq;subst j;contradiction
        rw [hh,hwriter]
        subst k
        simp [ready,factorField,FieldPacket.owners,output,owners,FieldPacketWriter.output]
      · have hh:=hget k
        rw [writerSlot,ite_eq_right hk] at hh
        exact hh
  subst t
  have hEnd : TM2.step (machine a) ⟨some .done,none,(output a b w mask ts fields out).stk⟩=
      some (output a b w mask ts fields out):=rfl
  refine ⟨n+(FieldPacketWriter.size (actualFields b w ts fields) 12+2)+1,by omega,?_⟩
  exact ticks_join (ticks_join hs ht) (ticks_one hEnd)

end SharpSparseBases.Algorithm.Binary.WeightedJobPack
