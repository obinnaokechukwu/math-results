module
public import SharpSparseBases.AlgorithmMachineTwoCountJobs

/-! Repeated raw h2 job production. Physical source packets carry the
eleven ready score fields and literal row-kind/prefix-count records in
place of the factor field. The parser installs them in real owners;
the actual factor producer and writer consume them. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoJobStream
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:=TwoJobPack.Bank ⊕ Unit
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | next | sign | load (a : Bool) (p : FieldPacket.Phase)
  | reset (a : Bool) | job (a : Bool) (p : TwoJobPack.Phase) | rearm | done | error deriving DecidableEq,Repr
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def slot : FieldPacket.Bank→Bank
  | none=>.inr ()
  | some j=>if j=4 then .inl (.core .raw) else .inl (.writer (some j))
def layout : Layout FieldPacket.Alphabet Alphabet:=
  ⟨⟨slot,by
    intro a b h
    cases a with
    | none=>cases b with
      | none=>rfl
      | some b=>by_cases hb:b=4 <;> simp [slot,hb] at h
    | some a=>cases b with
      | none=>by_cases ha:a=4 <;> simp [slot,ha] at h
      | some b=>
        by_cases ha:a=4 <;> by_cases hb:b=4
        · exact congrArg some (ha.trans hb.symm)
        · simp [slot,ha,hb] at h
        · simp [slot,ha,hb] at h
        · simpa [slot,ha,hb] using h⟩,fun _=>Equiv.refl Bool⟩
def jobLayout : Layout TwoJobPack.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .next=>.pop (.inr ()) (fun _ x=>x) (.goto fun
      | some true=>.sign | some false=>.done | none=>.error)
  | .sign=>.pop (.inr ()) (fun _ x=>x) (.goto fun | some a=>.load a (.marker 0) | none=>.error)
  | .load a p=>relocate layout (Phase.load a) (fun _=>.reset a) (FieldPacket.machine p)
  | .reset a=>.load (fun _=>none) (.goto fun _=>.job a (.core (.read .next)))
  | .job a p=>relocate jobLayout (Phase.job a) (fun _=>.rearm) (TwoJobPack.machine a p)
  | .rearm=>.push (.inl (.core .agg)) (fun _=>false) (.goto fun _=>.next)
  | .done | .error=>.halt
def owners (job : TwoJobPack.Bank→List Bool) (raw : List Bool):Bank→List Bool
  | .inl b=>job b | .inr _=>raw
def idle (w l : ℕ) (out : List Bool) : TwoJobPack.Bank→List Bool :=
  Function.update (TwoJobPack.input w l [] (fun _=>[]) out).stk (.core .raw) []
def input (w l : ℕ) (raw out : List Bool):Cfg:=⟨some .next,none,owners (idle w l out) raw⟩
def output (w l : ℕ) (raw out : List Bool):Cfg:=⟨none,some false,owners (idle w l out) raw⟩
structure Spec where
  sign : Bool
  rows : List (TwoPlanList.Kind×ℕ)
  fields : Fin 12→List Bool
def rawFields (w : ℕ) (s : Spec):Fin 12→List Bool:=Function.update s.fields 4 (TwoFactorRows.rowsWire w s.rows)
def rawWire (w : ℕ) (s : Spec):List Bool:=true::s.sign::FieldPacket.wire (rawFields w s)
def jobWire (w l : ℕ) (s : Spec):List Bool:=true::s.sign::FieldPacket.wire (TwoJobPack.actualFields w l s.rows s.fields)

theorem stack_calls (p : Phase):stackCalls (machine p)≤4 := by
  cases p with
  | load a p=>rw [machine,relocate_calls];exact (FieldPacket.stack_calls p).trans (by decide)
  | job a p=>rw [machine,relocate_calls];exact TwoJobPack.stack_calls a p
  | _=>simp [machine,stackCalls]

set_option linter.unusedSimpArgs false in
theorem header_run (w l : ℕ) (s : Spec) (raw out : List Bool):
    Ticks (TM2.step machine) 2 (input w l (rawWire w s++raw) out)
      ⟨some (.load s.sign (.marker 0)),some s.sign,owners (idle w l out) (FieldPacket.wire (rawFields w s)++raw)⟩ := by
  let tail:=FieldPacket.wire (rawFields w s)++raw
  have h1 : TM2.step machine (input w l (true::s.sign::tail) out)=
      some ⟨some .sign,some true,owners (idle w l out) (s.sign::tail)⟩ := by
    simp [machine,TM2.step,TM2.stepAux,input,owners,Function.update];funext q;cases q <;> rfl
  have h2 : TM2.step machine ⟨some .sign,some true,owners (idle w l out) (s.sign::tail)⟩=
      some ⟨some (.load s.sign (.marker 0)),some s.sign,owners (idle w l out) tail⟩ := by
    simp [machine,TM2.step,TM2.stepAux,owners,Function.update];funext q;cases q <;> rfl
  exact .cons h1 (.cons h2 (.nil _))

theorem load_run (w l : ℕ) (s : Spec) (raw out : List Bool):
    Ticks (TM2.step machine) ((FieldPacket.wire (rawFields w s)).length+2)
      ⟨some (.load s.sign (.marker 0)),some s.sign,owners (idle w l out) (FieldPacket.wire (rawFields w s)++raw)⟩
      ⟨some (.job s.sign (.core (.read .next))),none,owners (TwoJobPack.input w l s.rows s.fields out).stk raw⟩ := by
  have h:=FieldPacket.read_all (rawFields w s) raw (some s.sign)
  have hr : Related layout (Phase.load s.sign) (fun _=>.reset s.sign)
      (FieldPacket.cfg (some (.marker 0)) (some s.sign) (fun _=>[]) (FieldPacket.wire (rawFields w s)++raw))
      ⟨some (.load s.sign (.marker 0)),some s.sign,owners (idle w l out) (FieldPacket.wire (rawFields w s)++raw)⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext j;change ((owners (idle w l out) (FieldPacket.wire (rawFields w s)++raw) (slot j))).map id=_
    rw [List.map_id]
    cases j with
    | none=>rfl
    | some j=>fin_cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next layout (Phase.load s.sign) (fun _=>.reset s.sign) FieldPacket.machine machine (fun _=>rfl) h hr
  let dest:=owners (TwoJobPack.input w l s.rows s.fields out).stk raw
  have hget (j : FieldPacket.Bank) : u (slot j)=dest (slot j) := by
    have h:=congrFun huv j;change (u (slot j)).map id=_ at h
    rw [List.map_id] at h
    cases j with
    | none=>exact h
    | some j=>fin_cases j <;> exact h
  have he : u=dest := by
    funext q
    by_cases hq:∃ j,q=slot j
    · obtain ⟨j,rfl⟩:=hq;exact hget j
    · have h:=huf q (fun j e=>hq ⟨j,e⟩)
      rw [h]
      cases q with
      | inr q=>cases q;exact False.elim (hq ⟨none,rfl⟩)
      | inl q=>cases q with
        | core q=>cases q <;> first | rfl | exact False.elim (hq ⟨some 4,rfl⟩)
        | writer q=>cases q with
          | none=>rfl
          | some j=>
            by_cases hj:j=4
            · subst j;rfl
            · exact False.elim (hq ⟨some j,by simp [slot,hj]⟩)
  subst u
  have hreset : TM2.step machine ⟨some (.reset s.sign),some false,dest⟩=
      some ⟨some (.job s.sign (.core (.read .next))),none,dest⟩:=rfl
  have ht:=ticks_join hu (ticks_one hreset)
  convert ht using 1

theorem job_run (w l B : ℕ) (s : Spec) (raw out : List Bool)
    (hw : B*B+2*B<w) (hf : ∀ x∈s.rows,x.2+l≤B):
    ∃ t ≤ s.rows.length*TwoFactorRowsBounds.onePoly w l+5+
        FieldPacketWriter.size (TwoJobPack.actualFields w l s.rows s.fields) 12+4,
      Ticks (TM2.step machine) t
        ⟨some (.job s.sign (.core (.read .next))),none,owners (TwoJobPack.input w l s.rows s.fields out).stk raw⟩
        (input w l raw (jobWire w l s++out)) := by
  obtain ⟨t,ht,h⟩:=TwoJobPack.encoded_job s.sign w l B s.rows s.fields out hw hf
  have hr : Related jobLayout (Phase.job s.sign) (fun _=>.rearm)
      (TwoJobPack.input w l s.rows s.fields out)
      ⟨some (.job s.sign (.core (.read .next))),none,owners (TwoJobPack.input w l s.rows s.fields out).stk raw⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext j;change ((TwoJobPack.input w l s.rows s.fields out).stk j).map id=_;simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next jobLayout (Phase.job s.sign) (fun _=>.rearm)
    (TwoJobPack.machine s.sign) machine (fun _=>rfl) h hr
  have he : u=owners (TwoJobPack.output s.sign w l s.rows s.fields out).stk raw := by
    funext q
    cases q with
    | inl q=>have h:=congrFun huv q;change (u (.inl q)).map id=_ at h;simpa [owners,TwoJobPack.output] using h
    | inr q=>exact huf _ (by intro j h;cases h)
  subst u
  have hstep : TM2.step machine ⟨some .rearm,none,owners (TwoJobPack.output s.sign w l s.rows s.fields out).stk raw⟩=
      some (input w l raw (jobWire w l s++out)) := by
    change some (TM2.stepAux (machine .rearm) none (owners (TwoJobPack.output s.sign w l s.rows s.fields out).stk raw))=_
    congr 1
    -- all ready-field owners are consumed; only the real factor seed needs restarting
    simp [machine,TM2.stepAux,input]
    funext q
    cases q with
    | inr q=>rfl
    | inl q=>cases q with
      | core q=>cases q <;> rfl
      | writer q=>cases q with
        | none=>rfl
        | some j=>fin_cases j <;> rfl
  exact ⟨t+1,by omega,ticks_join hu (ticks_one hstep)⟩


def sourceStream (w : ℕ) (ss : List Spec) : List Bool := ss.flatMap (rawWire w)++[false]
def packedStream (w l : ℕ) (ss : List Spec) : List Bool := ss.flatMap (jobWire w l)++[false]
def onePrice (w l : ℕ) (s : Spec) : ℕ :=
  2+(FieldPacket.wire (rawFields w s)).length+2+s.rows.length*TwoFactorRowsBounds.onePoly w l+5+
    FieldPacketWriter.size (TwoJobPack.actualFields w l s.rows s.fields) 12+4
def streamPrice (w l : ℕ) (ss : List Spec) : ℕ := (ss.map (onePrice w l)).sum+2

theorem one_packet (w l B : ℕ) (s : Spec) (raw out : List Bool)
    (hw : B*B+2*B<w) (hf : ∀ x∈s.rows,x.2+l≤B) :
    ∃ t ≤ onePrice w l s,Ticks (TM2.step machine) t
      (input w l (rawWire w s++raw) out) (input w l raw (jobWire w l s++out)) := by
  have h:=header_run w l s raw out
  have hl:=load_run w l s raw out
  obtain ⟨t,ht,hj⟩:=job_run w l B s raw out hw hf
  refine ⟨_,?_,ticks_join (ticks_join h hl) hj⟩
  unfold onePrice;omega

set_option linter.unusedSimpArgs false in
theorem finish_run (w l : ℕ) (raw out : List Bool) :
    Ticks (TM2.step machine) 2 (input w l (false::raw) out) (output w l raw out) := by
  have h : TM2.step machine (input w l (false::raw) out)=
      some ⟨some .done,some false,owners (idle w l out) raw⟩ := by
    simp [machine,TM2.step,TM2.stepAux,input,owners,Function.update];funext q;cases q <;> rfl
  exact .cons h (.cons rfl (.nil _))

theorem encoded_stream (w l B : ℕ) (ss : List Spec) (tail out : List Bool)
    (hw : B*B+2*B<w) (hf : ∀ s∈ss,∀ x∈s.rows,x.2+l≤B) :
    ∃ t ≤ streamPrice w l ss,Ticks (TM2.step machine) t
      (input w l (sourceStream w ss++tail) out)
      (output w l tail (ss.reverse.flatMap (jobWire w l)++out)) := by
  induction ss generalizing out with
  | nil=>exact ⟨2,by simp [streamPrice],finish_run w l tail out⟩
  | cons s ss ih=>
    obtain ⟨t,ht,h⟩:=one_packet w l B s (sourceStream w ss++tail) out hw (hf s (by simp))
    obtain ⟨u,hu,h'⟩:=ih (jobWire w l s++out) (fun x hx=>hf x (by simp [hx]))
    refine ⟨t+u,?_,?_⟩
    · simp [streamPrice] at hu ⊢;omega
    · simpa [sourceStream,List.reverse_cons,List.flatMap_append,List.append_assoc] using ticks_join h h'

theorem encoded_packets (w l B : ℕ) (ss : List Spec)
    (hw : B*B+2*B<w) (hf : ∀ s∈ss,∀ x∈s.rows,x.2+l≤B) :
    ∃ t ≤ streamPrice w l ss.reverse,Ticks (TM2.step machine) t
      (input w l (sourceStream w ss.reverse) [false]) (output w l [] (packedStream w l ss)) := by
  obtain ⟨t,ht,h⟩:=encoded_stream w l B ss.reverse [] [false] hw (by
    intro s hs;exact hf s (by simpa using hs))
  exact ⟨t,ht,by simpa [packedStream] using h⟩

end SharpSparseBases.Algorithm.Binary.TwoJobStream
