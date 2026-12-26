module
public import SharpSparseBases.AlgorithmMachineDirectBinaryRankSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectBinaryJoin
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm PivotAttemptCycle
inductive Bank (B:Type) | front (k:DirectBinaryRank.Bank) | core (k:B)
 deriving DecidableEq,Fintype
inductive Phase (Q:Type) | front (p:DirectBinaryRank.Phase) | core (p:Q) | done
 deriving Fintype
instance (Q:Type):Inhabited (Phase Q):=⟨.done⟩
abbrev Alphabet {B:Type} (_:Bank B):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (B Q:Type):=TM2.Cfg (@Alphabet B) (Phase Q) Register
abbrev Stmt (B Q:Type):=TM2.Stmt (@Alphabet B) (Phase Q) Register
variable {B Q:Type} [DecidableEq B]
def slot (e:Fin 4↪B):DirectBinaryRank.Bank→Bank B
 | .out=>.core (e 0)
 | .header i=>.core (e i.succ)
 | k=>.front k
omit [DecidableEq B] in
theorem slot_inj (e:Fin 4↪B):Function.Injective (slot e):=by
 intro a b h
 cases a <;> cases b <;> first
 | rfl
 | exact Bank.front.inj h
 | cases h
 | (rename_i i j;have E:=e.injective (Bank.core.inj h);exact congrArg DirectBinaryRank.Bank.header (Fin.succ_inj.mp E))
 | (rename_i i;have E:=e.injective (Bank.core.inj h);exact False.elim (Fin.succ_ne_zero i E))
 | (rename_i i;have E:=e.injective (Bank.core.inj h);exact False.elim (Fin.succ_ne_zero i E.symm))
def frontLayout (e:Fin 4↪B):Layout DirectBinaryRank.Alphabet (@Alphabet B):=
 ⟨⟨slot e,slot_inj e⟩,fun _=>Equiv.refl Bool⟩
def coreLayout:Layout (fun _:B=>Bool) (@Alphabet B):=
 ⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine (e:Fin 4↪B) (q0:Q) (M:Q→TM2.Stmt (fun _:B=>Bool) Q Register):Phase Q→Stmt B Q
 | .front p=>relocate (frontLayout e) Phase.front (fun _=>.core q0) (DirectBinaryRank.machine p)
 | .core p=>relocate coreLayout Phase.core (fun _=>.done) (M p)
 | .done=>.halt
def input (raw:List Bool):Cfg B Q:=⟨some (.front (.head 0 (.field (.length true)))),none,
 fun k=>match k with | .front j=>(DirectBinaryRank.input raw).stk j | .core _=>[]⟩
def wrap (p:Option (Phase Q)) (v:Register) (s:B→List Bool):Cfg B Q:=⟨p,v,
 fun k=>match k with | .front _=>[] | .core j=>s j⟩
def values (tab:List Bool) (N r x:ℕ):Fin 4→List Bool:=Fin.cases tab (DirectBinaryRank.heads N r x)
noncomputable def seed (e:Fin 4↪B) (tab:List Bool) (N r x:ℕ):B→List Bool:=fun k=>
 if h:∃i,e i=k then values tab N r x (Classical.choose h) else []
theorem seed_at (e:Fin 4↪B) (tab:List Bool) (N r x:ℕ) (i:Fin 4):
 seed e tab N r x (e i)=values tab N r x i:=by
 unfold seed
 rw [dite_eq_left (show ∃j,e j=e i from ⟨i,rfl⟩)]
 congr 1
 exact e.injective (Classical.choose_spec (show ∃j,e j=e i from ⟨i,rfl⟩))
theorem seed_else (e:Fin 4↪B) (tab:List Bool) (N r x:ℕ) (j:B) (h:∀i,j≠e i):
 seed e tab N r x j=[]:=by
 unfold seed
 rw [dite_eq_right (fun ⟨i,hi⟩=>h i hi.symm)]

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem frontRun (e:Fin 4↪B) (q0:Q) (M:Q→TM2.Stmt (fun _:B=>Bool) Q Register)
 {N r:ℕ} (T:TwoTable N r N) (x:Fin N) (hr:r≤N):
 let raw:=DirectBinaryRank.sourceInput T x
 let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
 ∃n≤DirectBinaryRank.uniformClock raw.length,Ticks (TM2.step (machine e q0 M)) n
 (input raw) (wrap (some (.core q0)) none (seed e tab N r x.val)):=by
 intro raw tab
 obtain ⟨n,hn,h⟩:=DirectBinaryRank.encoded_source T x hr
 have rel:Related (frontLayout e) Phase.front (fun _=>.core q0) (DirectBinaryRank.input raw) (input raw:Cfg B Q):=by
   refine ⟨rfl,rfl,?_⟩
   funext j;change List.map id _=_;rw [List.map_id]
   cases j with
   | header i=>rfl
   | out=>rfl
   | _=>rfl
 obtain ⟨s,hs,p,f⟩:=halt_to_next (frontLayout e) Phase.front (fun _=>.core q0) DirectBinaryRank.machine
  (machine e q0 M) (fun _=>rfl) h rel
 let expected:Bank B→List Bool:=(wrap (Q:=Q) (some (.core q0)) none (seed e tab N r x.val)).stk
 have hp (j:DirectBinaryRank.Bank):s (slot e j)=(DirectBinaryRank.output tab N r x.val).stk j:=by
   have H:=congrFun p j;change List.map id (s (slot e j))=_ at H;rw [List.map_id] at H;exact H
 have he:s=expected:=by
   funext j
   cases j with
   | front k=>cases k with
     | header i=>exact f _ (by intro k h;cases k <;> cases h)
     | out=>exact f _ (by intro k h;cases k <;> cases h)
     | nat k=>cases k with
       | field k=>cases k <;> first | exact hp (.nat (.field _)) | rfl
       | unary k=>cases k <;> first | exact hp (.nat (.unary _)) | rfl
     | rowRev=>exact hp .rowRev
     | tableRev=>exact hp .tableRev
   | core k=>
     by_cases hk:∃i:Fin 4,k=e i
     · obtain ⟨i,rfl⟩:=hk
       rw [show expected (.core (e i))=seed e tab N r x.val (e i) from rfl,seed_at]
       refine Fin.cases ?_ (fun i=>?_) i
       · exact hp .out
       · exact hp (.header i)
     · have H:∀j,Bank.core k≠slot e j:=by
         intro j h;cases j with
         | header i=>exact hk ⟨i.succ,Bank.core.inj h⟩
         | out=>exact hk ⟨0,Bank.core.inj h⟩
         | _=>cases h
       rw [f _ H]
       change []=seed e tab N r x.val k
       symm;exact seed_else e tab N r x.val k (fun i hi=>hk ⟨i,hi⟩)
 rw [he] at hs
 exact ⟨n,hn,hs⟩

theorem coreRun (e:Fin 4↪B) (q0:Q) (M:Q→TM2.Stmt (fun _:B=>Bool) Q Register)
 (n:ℕ) (a s:B→List Bool) (v:Register)
 (h:Ticks (TM2.step M) n ⟨some q0,none,a⟩ ⟨none,v,s⟩):
 Ticks (TM2.step (machine e q0 M)) (n+1) (wrap (some (.core q0)) none a) (wrap none v s):=by
 have rel:Related coreLayout Phase.core (fun _=>.done) (⟨some q0,none,a⟩:TM2.Cfg (fun _:B=>Bool) Q Register) (wrap (some (.core q0)) none a):=by
   refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
 obtain ⟨u,hu,p,f⟩:=halt_to_next coreLayout Phase.core (fun _=>.done) M (machine e q0 M) (fun _=>rfl) h rel
 have he:u=(wrap (Q:=Q) none v s).stk:=by
   funext j;cases j with
   | core k=>have H:=congrFun p k;change List.map id (u (.core k))=_ at H;rw [List.map_id] at H;exact H
   | front k=>exact f _ (by intro k e;cases e)
 rw [he] at hu
 exact ticks_join hu (ticks_one rfl)

omit [DecidableEq B] in
theorem calls (e:Fin 4↪B) (q0:Q) (M:Q→TM2.Stmt (fun _:B=>Bool) Q Register) (c:ℕ)
 (hc:∀p,stackCalls (M p)≤c):
 ∀p,stackCalls (machine e q0 M p)≤max 3 c:=by
 intro p;cases p with
 | front q=>rw [machine,relocate_calls];exact (DirectBinaryRank.stack_calls q).trans (le_max_left _ _)
 | core q=>rw [machine,relocate_calls];exact (hc q).trans (le_max_right _ _)
 | done=>simp [machine,stackCalls]
omit [DecidableEq B] in
theorem input_bound (raw:List Bool):Bounded (input (B:=B) (Q:=Q) raw).stk raw.length:=by
 intro j;cases j with
 | core k=>exact Nat.zero_le _
 | front k=>exact DirectBinaryRank.input_bound raw k
theorem finite_support [Fintype B] [Fintype Q] (e:Fin 4↪B) (q0:Q) (M:Q→TM2.Stmt (fun _:B=>Bool) Q Register):
 ∃S,TM1.Supports (tr (machine e q0 M)) S:=SingletonTape.finite_support _
theorem encoded_join_one_tape [Fintype B] [Fintype Q]
 (e:Fin 4↪B) (q0:Q) (M:Q→TM2.Stmt (fun _:B=>Bool) Q Register)
 {N r:ℕ} (T:TwoTable N r N) (x:Fin N) (hr:r≤N)
 (n U c:ℕ) (hn:n≤U) (hc:∀p,stackCalls (M p)≤c) (v:Register) (s:B→List Bool)
 (h:Ticks (TM2.step M) n ⟨some q0,none,seed e (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) N r x.val⟩ ⟨none,v,s⟩):
 let raw:=DirectBinaryRank.sourceInput T x
 ∃z:TapeCfg (@Alphabet B) (Phase Q) Register,
 ∃k≤SingletonTape.ordinaryClock raw.length (DirectBinaryRank.uniformClock raw.length+U+1) (max 3 c),
 TrCfg (wrap none v s) z ∧ Ticks (TM1.step (tr (machine e q0 M))) k (packedTape raw.length (input raw)) z:=by
 intro raw
 obtain ⟨m,hm,h1⟩:=frontRun e q0 M T x hr
 have h2:=coreRun e q0 M n _ s v h
 change m≤DirectBinaryRank.uniformClock raw.length at hm
 exact SingletonTape.translated (machine e q0 M) _ _ _ (m+(n+1)) _ _ (input_bound raw) (by omega) (calls e q0 M c hc) (ticks_join h1 h2)
end SharpSparseBases.Algorithm.Binary.DirectBinaryJoin
