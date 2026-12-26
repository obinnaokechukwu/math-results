module
public import SharpSparseBases.AlgorithmMachineTwoFactorRowsTape
public import SharpSparseBases.AlgorithmMachineFieldPacketWriter

/-! The actual h2 factor stream is aliased into field 4 of the existing
raw score job writer. Other numeric fields are genuinely retained input;
the factor field starts empty and is not supplied by the caller. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoJobPack
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank | core (k : TwoFactorRows.Bank) | writer (k : FieldPacketWriter.Bank)
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | core (p : TwoFactorRows.Phase) | writer (p : FieldPacketWriter.Phase) | done deriving DecidableEq,Repr
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def factorField : FieldPacket.Bank:=some 4
def factorBank : TwoFactorRows.Bank:=.agg
def coreLayout : Layout TwoFactorRows.Alphabet Alphabet:=⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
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
 | .core p=>relocate coreLayout Phase.core (fun _=>.writer (.start a 11)) (TwoFactorRows.machine p)
 | .writer p=>relocate writerLayout Phase.writer (fun _=>.done) (FieldPacketWriter.machine p)
 | .done=>.halt
def owners (core : TwoFactorRows.Bank→List Bool) (writer : FieldPacketWriter.Bank→List Bool) : Bank→List Bool
 | .core k=>core k | .writer k=>writer k
def ready (fields : Fin 12→List Bool) (out : List Bool) : FieldPacketWriter.Bank→List Bool:=
  FieldPacket.owners (Function.update fields 4 []) out
def payload (w l : ℕ) (xs : List (TwoPlanList.Kind×ℕ)) : List Bool:=
  CompactFactor.factorsWire w w ((xs.map (TwoFactorRows.factor l)).reverse)
def actualFields (w l : ℕ) (xs : List (TwoPlanList.Kind×ℕ)) (fields : Fin 12→List Bool) : Fin 12→List Bool :=
  Function.update fields 4 (payload w l xs)
def input (w l : ℕ) (xs : List (TwoPlanList.Kind×ℕ)) (fields : Fin 12→List Bool) (out : List Bool) : Cfg:=
  ⟨some (.core (.read .next)),none,owners (TwoFactorRows.start w l (TwoFactorRows.rowsWire w xs) [false]).stk (ready fields out)⟩
def output (a : Bool) (w l : ℕ) (xs : List (TwoPlanList.Kind×ℕ)) (fields : Fin 12→List Bool) (out : List Bool) : Cfg:=
  ⟨none,none,owners (Function.update (TwoFactorRows.output w l [] (payload w l xs)).stk factorBank [])
    (FieldPacketWriter.output a (actualFields w l xs fields) out).stk⟩

theorem stack_calls (a : Bool) (p : Phase) : stackCalls (machine a p)≤4 := by
  cases p with
  | core p=>rw [machine,relocate_calls];exact TwoFactorRows.stack_calls p
  | writer p=>rw [machine,relocate_calls];have h:=FieldPacketWriter.stack_calls p;omega
  | done=>decide +revert

theorem encoded_job (a : Bool) (w l B : ℕ) (xs : List (TwoPlanList.Kind×ℕ))
    (fields : Fin 12→List Bool) (out : List Bool)
    (hw : B*B+2*B<w) (hf : ∀ x∈xs,x.2+l≤B) :
    ∃ n ≤ xs.length*TwoFactorRowsBounds.onePoly w l+5+FieldPacketWriter.size (actualFields w l xs fields) 12+3,
      Ticks (TM2.step (machine a)) n (input w l xs fields out) (output a w l xs fields out) := by
  have hfit : ∀ x∈xs, x.2+l<2^w ∧ ∀ j≤l, factorialWeight l j<2^w ∧
    factorialWeight l j*(x.2+j)<2^w ∧ factorialWeight l j*(x.2+j)*(x.2+j)<2^w :=
      fun x hx=>TwoFactorRowsBounds.fits w l x.2 B (hf x hx) hw
  obtain ⟨n,hn,h⟩:=TwoFactorRows.encoded_factor_stream w l xs (by omega) hfit
  have hbound:=TwoFactorRowsBounds.rows_le w l xs
  have hr : Related coreLayout Phase.core (fun _=>.writer (.start a 11))
      (TwoFactorRows.start w l (TwoFactorRows.rowsWire w xs) [false]) (input w l xs fields out) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((TwoFactorRows.start w l (TwoFactorRows.rowsWire w xs) [false]).stk k).map id=_;rw [List.map_id]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next coreLayout Phase.core (fun _=>.writer (.start a 11))
    TwoFactorRows.machine (machine a) (fun _=>rfl) h hr
  have hcore : ∀ k,s (.core k)=(TwoFactorRows.output w l [] (payload w l xs)).stk k := by
    intro k;have hh:=congrFun hsv k;change (s (.core k)).map id=_ at hh;simpa [TwoFactorRows.output,payload] using hh
  have hwriter : ∀ k,s (.writer k)=ready fields out k := by
    intro k;apply hsf;intro j h;cases h
  have hW:=FieldPacketWriter.encoded_job a (actualFields w l xs fields) out
  have hrW : Related writerLayout Phase.writer (fun _=>.done)
      (FieldPacketWriter.input a (actualFields w l xs fields) out)
      ⟨some (.writer (.start a 11)),none,s⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s (writerSlot k)).map id=_
    rw [List.map_id]
    by_cases h:k=factorField
    · subst k;rw [writerSlot,ite_eq_left rfl,hcore]
      simp [factorField,factorBank,TwoFactorRows.output,TwoFactorRows.owners,
        FieldPacketWriter.input,FieldPacketWriter.cfg,FieldPacket.owners,actualFields]
    · rw [writerSlot,ite_eq_right h,hwriter]
      cases k with
      | none=>rfl
      | some i=>
        have hi : i≠4:=fun e=>h (by rw [e];rfl)
        simp [ready,actualFields,FieldPacketWriter.input,FieldPacketWriter.cfg,FieldPacket.owners,Function.update_of_ne hi]
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next writerLayout Phase.writer (fun _=>.done)
     FieldPacketWriter.machine (machine a) (fun _=>rfl) hW hrW
  have hget (k : FieldPacketWriter.Bank) : t (writerSlot k)=(FieldPacketWriter.output a (actualFields w l xs fields) out).stk k := by
    have hh:=congrFun htv k;change (t (writerSlot k)).map id=_ at hh;simpa [FieldPacketWriter.output] using hh
  have heq : t=(output a w l xs fields out).stk := by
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
  have hEnd : TM2.step (machine a) ⟨some .done,none,(output a w l xs fields out).stk⟩=
      some (output a w l xs fields out):=rfl
  refine ⟨n+(FieldPacketWriter.size (actualFields w l xs fields) 12+2)+1,by omega,?_⟩
  exact ticks_join (ticks_join hs ht) (ticks_one hEnd)
end SharpSparseBases.Algorithm.Binary.TwoJobPack
