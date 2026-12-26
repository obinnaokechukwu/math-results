module
public import SharpSparseBases.AlgorithmMachinePivotQueueZeroFlags
public import SharpSparseBases.AlgorithmMachineUnaryBinary
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic
/-! Actual suffix record count: paid queue copy, one physical unary token per record, then actual binary counter. Original queue preserved. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotQueueCount
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | target (b:PivotQueueZeroFlags.Bank) | miss (b:UnaryBinary.Bank) | original | saved | rev
deriving DecidableEq, Repr, Fintype
inductive Phase | copy (p:CopyWord.Phase) | target (p:PivotQueueZeroFlags.Phase) | miss (p:UnaryBinary.Phase) | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot:CopyWord.Bank→Bank
  | .source=>.original | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.target (.parse .stream)
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def targetSlot:PivotQueueZeroFlags.Bank→Bank
  | .flags=>.miss .count | b=>.target b
def targetLayout:Layout PivotQueueZeroFlags.Alphabet Alphabet:=
  ⟨⟨targetSlot,by intro a b h;cases a <;> cases b <;> simp_all [targetSlot]⟩,fun _=>Equiv.refl Bool⟩
def missLayout:Layout UnaryBinary.Alphabet Alphabet:=
  ⟨⟨Bank.miss,fun _ _ h=>Bank.miss.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.target .next) (CopyWord.machine p)
  | .target p=>relocate targetLayout Phase.target (fun _=>.miss .next) (PivotQueueZeroFlags.machine p)
  | .miss p=>relocate missLayout Phase.miss (fun _=>.done) (UnaryBinary.machine p)
  | .done=>.halt
def owners (orig input _index:List Bool) (word:List Bool) (flags _seed _result:List Bool):Bank→List Bool
  | .original=>orig | .target b=>PivotQueueZeroFlags.owners input [] [] b
  | .miss b=>UnaryBinary.owners flags word [] b
  | _=>[]
def cfg (q:Option Phase) (v:Register) (orig input index:List Bool) (words:List Bool) (flags seed result:List Bool):Cfg:=
  ⟨q,v,owners orig input index words flags seed result⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | target p=>rw [machine,relocate_calls];exact (PivotQueueZeroFlags.stack_calls p).trans (by decide)
  | miss p=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
  | done=>decide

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

theorem copyRun (queue seed:List Bool) (words:List Bool):
    Ticks (TM2.step machine) (3*queue.length+4)
      (cfg (some (.copy (.read false))) none queue [] [] words [] seed [])
      (cfg (some (.target .next)) none queue queue [] words [] seed []):=by
  apply liftExact copyLayout Phase.copy (fun _=>.target .next) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy queue none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | target b=>cases b with
      | parse b=>cases b <;> first | rfl | exact (hj .forwardCopy rfl).elim
      | flags=>rfl
    | _=>rfl

theorem targetRun (ws:List (List Bool)) (U:ℕ) (h:∀w∈ws,w.length≤U) (words:List Bool) (seed:List Bool):
    let queue:=TrialList.queueWire ws
    ∃n≤ws.length*(5*U+7)+2,Ticks (TM2.step machine) n
      (cfg (some (.target .next)) none queue queue [] words [] seed [])
      (cfg (some (.miss .next)) none queue [] [] words (List.replicate ws.length false) seed []):=by
  intro queue
  obtain ⟨n,hn,hr⟩:=PivotQueueZeroFlags.collect ws [] U none h
  simp only [List.append_nil] at hr
  refine ⟨n,hn,?_⟩
  apply liftExact targetLayout Phase.target (fun _=>.miss .next) PivotQueueZeroFlags.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | target b=>cases b with
      | parse b=>cases b <;> first | rfl | exact (hj (.parse .stream) rfl).elim
      | flags=>rfl
    | miss b=>cases b <;> first | rfl | exact (hj .flags rfl).elim
    | _=>rfl

theorem encoded_count (ws:List (List Bool)) (U w:ℕ) (h:∀x∈ws,x.length≤U) (hfit:ws.length<2^w):
    let queue:=TrialList.queueWire ws
    ∃n≤3*queue.length+4+ws.length*(5*U+7)+2+ws.length*(2*w+3)+3,
      Ticks (TM2.step machine) n
      (cfg (some (.copy (.read false))) none queue [] [] (bits w 0) [] [] [])
      (cfg none none queue [] [] (bits w ws.length) [] [] []):=by
  intro queue
  have h0:=copyRun queue [] (bits w 0)
  obtain ⟨n,hn,h1⟩:=targetRun ws U h (bits w 0) []
  have h2:Ticks (TM2.step machine) (ws.length*(2*w+3)+2)
      (cfg (some (.miss .next)) none queue [] [] (bits w 0) (List.replicate ws.length false) [] [])
      (cfg (some .done) none queue [] [] (bits w ws.length) [] [] []):=by
    have hh:=UnaryBinary.convert_run w 0 (List.replicate ws.length false) none (by simpa using hfit)
    simp only [List.length_replicate,Nat.zero_add] at hh
    apply liftExact missLayout Phase.miss (fun _=>.done) UnaryBinary.machine (fun _=>rfl) hh
    · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
    · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
    · intro j hj;cases j with | miss b=>exact (hj b rfl).elim | _=>rfl
  have h3:TM2.step machine (cfg (some .done) none queue [] [] (bits w ws.length) [] [] [])=
    some (cfg none none queue [] [] (bits w ws.length) [] [] []):=rfl
  exact ⟨_,by omega,ticks_join (ticks_join (ticks_join h0 h1) h2) (ticks_one h3)⟩
end SharpSparseBases.Algorithm.Binary.PivotQueueCount
