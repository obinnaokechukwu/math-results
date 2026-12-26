module
public import SharpSparseBases.AlgorithmMachineGridProjectedSource
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProjectedClean
open Turing ConditionalTM2 CountedStackCompiler StackLinker
open GridProjectedRow hiding machine input owners
abbrev Bank:=GridProjectedRow.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
def keep :Bank→Bool | .foldI .out | .foldM .out=>true | _=>false
noncomputable def slots:=FiniteDrain.scratchSlots keep
noncomputable def K:ℕ:=Fintype.card (FiniteDrain.Scratch keep)
inductive Phase | run (p:GridProjectedRow.Phase) | clear (p:FiniteDrain.Phase K) | done
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def layout:Layout Alphabet Alphabet:=⟨Function.Embedding.refl _,fun _=>Equiv.refl _⟩
noncomputable def machine :Phase→Stmt
 | .run p=>relocate layout Phase.run (fun _=>.clear (FiniteDrain.start K)) (GridProjectedRow.machine p)
 | .clear p=>relocate layout Phase.clear (fun _=>.done) (FiniteDrain.machine slots p)
 | .done=>.halt
noncomputable def input (c:GridProjectedRow.Cfg):Cfg:=⟨some (Label Phase.run (fun _=>.clear (FiniteDrain.start K)) c),c.var,c.stk⟩
def result (I M:List Bool):Bank→List Bool
 | .foldI .out=>I | .foldM .out=>M | _=>[]
theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | run p=>simpa [machine,relocate_calls] using GridProjectedRow.stack_calls p
  | clear p=>have h:=FiniteDrain.stack_calls slots p;rw [machine,relocate_calls];exact Nat.le_trans h (by decide)
  | done=>decide
theorem actual_run (a b:GridProjectedRow.Cfg) (t L:ℕ)
    (h:Ticks (TM2.step GridProjectedRow.machine) t a b) (hl:b.l=none) (hv:b.var=none)
    (hL:Bounded a.stk L):
    ∃ n≤t+Fintype.card Bank*(L+5*t+1)+2,Ticks (TM2.step machine) n (input a)
      ⟨none,none,result (b.stk (.foldI .out)) (b.stk (.foldM .out))⟩ :=by
  have hb:Bounded b.stk (L+t*5):=run_bound GridProjectedRow.machine h L 5 hL GridProjectedRow.stack_calls
  obtain ⟨n,hn,z,hd,hzl,hzv,hz⟩:=FiniteDrain.actual_clear keep b.stk b.var (L+t*5) hb
  have hr:Related layout Phase.run (fun _=>.clear (FiniteDrain.start K)) a (input a):=by
    refine ⟨rfl,rfl,?_⟩
    funext j;change (a.stk j).map id=_;rw [List.map_id]
  have h':Ticks (TM2.step GridProjectedRow.machine) t a ⟨none,none,b.stk⟩:=by
    have he:b=⟨none,none,b.stk⟩:=by cases b; simp_all
    rw [←he];exact h
  obtain ⟨s0,h0,hp,_⟩:=halt_to_next layout Phase.run (fun _=>.clear (FiniteDrain.start K)) GridProjectedRow.machine machine (fun _=>rfl) h' hr
  have he:s0=b.stk:=by funext j;have hh:=congrFun hp j;change (s0 j).map id=_ at hh;simpa using hh
  subst s0
  have hd':Ticks (TM2.step (FiniteDrain.machine slots)) n (FiniteDrain.cfg (some (FiniteDrain.start K)) none b.stk) ⟨none,none,z.stk⟩:=by
    have hz':z=⟨none,none,z.stk⟩:=by cases z; simp_all
    rw [←hz',←hv];exact hd
  have hr':Related layout Phase.clear (fun _=>.done) (FiniteDrain.cfg (some (FiniteDrain.start K)) none b.stk) ⟨some (.clear (FiniteDrain.start K)),none,b.stk⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (b.stk j).map id=_;rw [List.map_id];rfl
  obtain ⟨s1,h1,hp1,_⟩:=halt_to_next layout Phase.clear (fun _=>.done) (FiniteDrain.machine slots) machine (fun _=>rfl) hd' hr'
  have he1:s1=result (b.stk (.foldI .out)) (b.stk (.foldM .out)):=by
    funext k
    have hh:=congrFun hp1 k
    change (s1 k).map id=_ at hh
    rw [List.map_id,hz] at hh
    cases k with
    | trim j=>simpa [keep,result] using hh
    | gate j=>simpa [keep,result] using hh
    | foldI j=>cases j <;> simpa [keep,result] using hh
    | foldM j=>cases j <;> simpa [keep,result] using hh
  subst s1
  have h2:TM2.step machine ⟨some .done,none,result (b.stk (.foldI .out)) (b.stk (.foldM .out))⟩=some ⟨none,none,result (b.stk (.foldI .out)) (b.stk (.foldM .out))⟩:=rfl
  refine ⟨t+n+1,?_,ticks_join (ticks_join h0 h1) (ticks_one h2)⟩
  rw [Nat.mul_comm 5 t]
  omega
end SharpSparseBases.Algorithm.Binary.GridProjectedClean
