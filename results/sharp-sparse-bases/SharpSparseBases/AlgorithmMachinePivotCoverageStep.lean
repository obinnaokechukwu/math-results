module
public import SharpSparseBases.AlgorithmMachinePacket
public import SharpSparseBases.AlgorithmMachineConditionalTM1
public import SharpSparseBases.AlgorithmMachineAdditionTM2
import Mathlib.Tactic
/-! Literal add one coverage numerator contribution. Raw binary power,
miss numerator and accumulated sum enter as distinct words. The actual
packed subtractor emits a success flag, which is consumed before the
paid interleave+addition controller. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotCoverageStep
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | sub (b:ConditionalTM2.Bank) | add (b:AdditionTM2.Bank) | power | miss | total | work
deriving DecidableEq, Repr, Fintype
inductive Phase | pair (which:Bool) (p:Packet.Phase) | sub (p:ConditionalTM2.Phase)
  | flag | add (p:AdditionTM2.Phase) | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def packetSlot (b:Bool):Packet.Bank→Bank
  | .x=>if b then .total else .power
  | .y=>if b then .sub .output else .miss
  | .work=>.work | .out=>if b then .add .input else .sub .input
def packetLayout (b:Bool):Layout Packet.Alphabet Alphabet:=
  ⟨⟨packetSlot b,by intro a c h;cases b <;> cases a <;> cases c <;> simp_all [packetSlot]⟩,fun _=>Equiv.refl Bool⟩
def subLayout:Layout ConditionalTM2.Alphabet Alphabet:=
  ⟨⟨Bank.sub,fun _ _ h=>Bank.sub.inj h⟩,fun _=>Equiv.refl Bool⟩
def addLayout:Layout AdditionTM2.Alphabet Alphabet:=
  ⟨⟨Bank.add,fun _ _ h=>Bank.add.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .pair b p=>relocate (packetLayout b) (Phase.pair b) (fun _=>if b then .add (.read true) else .sub (.left false)) (Packet.machine p)
  | .sub p=>relocate subLayout Phase.sub (fun _=>.flag) (ConditionalTM2.machine p)
  | .flag=>.pop (.sub .output) (fun _ _=>none) (.goto fun _=>.pair true .first)
  | .add p=>relocate addLayout Phase.add (fun _=>.done) (AdditionTM2.machine p)
  | .done=>.halt
def owners (power miss total sin sout ain aout:List Bool):Bank→List Bool
  | .power=>power | .miss=>miss | .total=>total | .work=>[]
  | .sub b=>match b with | .input=>sin | .output=>sout | _=>[]
  | .add b=>match b with | .input=>ain | .output=>aout | _=>[]
def cfg (q:Option Phase) (v:Register) (power miss total sin sout ain aout:List Bool):Cfg:=
  ⟨q,v,owners power miss total sin sout ain aout⟩
theorem stack_calls (q:Phase):stackCalls (machine q)≤3:=by
  cases q with
  | pair b p=>rw [machine,relocate_calls];exact Packet.stack_calls p
  | sub p=>rw [machine,relocate_calls];exact (ConditionalTM1.stack_calls p).trans (by decide)
  | add p=>rw [machine,relocate_calls];exact (AdditionTM2.stack_calls p).trans (by decide)
  | _=>decide

theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

theorem pairSub (x y total:List Bool) (h:x.length=y.length):
    Ticks (TM2.step machine) (4*x.length+3)
      (cfg (some (.pair false .first)) none x y total [] [] [] [])
      (cfg (some (.sub (.left false))) none [] [] total (ConditionalMachine.interleave x y) [] [] []):=by
  apply liftExact (packetLayout false) (Phase.pair false) (fun _=>.sub (.left false)) Packet.machine (fun _=>rfl) (Packet.packet_run x y h none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | power=>exact (hj .x rfl).elim
    | miss=>exact (hj .y rfl).elim
    | sub b=>cases b <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl

theorem subRun (w x y:ℕ) (hxy:y≤x) (hx:x<2^w) (hy:y<2^w) (total:List Bool):
    ∃n≤7*w+4,∃v,Ticks (TM2.step machine) n
      (cfg (some (.sub (.left false))) none [] [] total (ConditionalMachine.interleave (bits w x) (bits w y)) [] [] [])
      (cfg (some .flag) v [] [] total [] (true::bits w (x-y)) [] []):=by
  obtain ⟨n,hn,v,hr⟩:=ConditionalTM2.encoded_conditional w x y hx hy
  have he:decide (y≤x)=true:=decide_eq_true hxy
  have hne:¬x<y:=by omega
  simp only [he,ite_eq_right hne] at hr
  refine ⟨n,hn,v,?_⟩
  apply liftExact subLayout Phase.sub (fun _=>.flag) ConditionalTM2.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with | sub b=>exact (hj b rfl).elim | _=>rfl

theorem flagStep (diff total:List Bool) (v:Register):
    TM2.step machine (cfg (some .flag) v [] [] total [] (true::diff) [] [])=
      some (cfg (some (.pair true .first)) none [] [] total [] diff [] []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  funext j;cases j with
  | sub b=>cases b <;> rfl
  | _=>rfl

theorem pairAdd (diff total:List Bool) (h:total.length=diff.length):
    Ticks (TM2.step machine) (4*total.length+3)
      (cfg (some (.pair true .first)) none [] [] total [] diff [] [])
      (cfg (some (.add (.read true))) none [] [] [] [] [] (ConditionalMachine.interleave total diff) []):=by
  apply liftExact (packetLayout true) (Phase.pair true) (fun _=>.add (.read true)) Packet.machine (fun _=>rfl) (Packet.packet_run total diff h none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | total=>exact (hj .x rfl).elim
    | sub b=>cases b <;> first | rfl | exact (hj .y rfl).elim
    | add b=>cases b <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl

theorem addRun (w q diff:ℕ) (hf:q+diff<2^w):
    ∃n≤5*w+3,∃v,Ticks (TM2.step machine) n
      (cfg (some (.add (.read true))) none [] [] [] [] [] (ConditionalMachine.interleave (bits w q) (bits w diff)) [])
      (cfg (some .done) v [] [] [] [] [] [] (bits w (q+diff))):=by
  obtain ⟨n,hn,v,hr⟩:=AdditionTM2.encoded_addition w q diff hf
  rw [AdditionTM2.input_eq] at hr
  refine ⟨n,hn,v,?_⟩
  apply liftExact addLayout Phase.add (fun _=>.done) AdditionTM2.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with | add b=>exact (hj b rfl).elim | _=>rfl

theorem encoded_step (w power miss q:ℕ) (hm:miss≤power) (hp:power<2^w) (hf:q+(power-miss)<2^w):
    ∃n≤20*w+15,∃v,Ticks (TM2.step machine) n
      (cfg (some (.pair false .first)) none (bits w power) (bits w miss) (bits w q) [] [] [] [])
      (cfg none v [] [] [] [] [] [] (bits w (q+(power-miss)))):=by
  have h1:=pairSub (bits w power) (bits w miss) (bits w q) (by simp [bits_length])
  obtain ⟨n,hn,v,h2⟩:=subRun w power miss hm hp (hm.trans_lt hp) (bits w q)
  have h3:=ticks_one (flagStep (bits w (power-miss)) (bits w q) v)
  have h4:=pairAdd (bits w (power-miss)) (bits w q) (by simp [bits_length])
  obtain ⟨m,hm',v',h5⟩:=addRun w q (power-miss) hf
  have h6:TM2.step machine (cfg (some .done) v' [] [] [] [] [] [] (bits w (q+(power-miss))))=
    some (cfg none v' [] [] [] [] [] [] (bits w (q+(power-miss)))):=rfl
  refine ⟨_,?_,v',ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) (ticks_one h6)⟩
  simp only [bits_length]
  omega
end SharpSparseBases.Algorithm.Binary.PivotCoverageStep
