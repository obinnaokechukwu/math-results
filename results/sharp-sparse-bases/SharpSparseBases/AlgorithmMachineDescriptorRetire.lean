module
public import SharpSparseBases.AlgorithmMachineDescriptorJob
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
public import SharpSparseBases.AlgorithmMachineDescriptorFactorClock
import Mathlib.Tactic

/-! Re-arm the actual descriptor-to-job controller by physically
retiring all nonpersistent owners after the exact child run. Only
prefix, original I and marked tables, and the cumulative job wire
survive. All retained parameter copies must be provided again by
the charged external route copier. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorRetire
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Bank:=DescriptorJob.Bank
abbrev Alphabet:=DescriptorJob.Alphabet
abbrev Register:=DescriptorJob.Reg
def keep:Bank→Bool
  | .core (.raw .prefix) | .core (.desc .tableI) | .core (.desc .tableM) | .writer none=>true
  | _=>false
abbrev K:=Fintype.card (FiniteDrain.Scratch keep)
noncomputable def slots:Fin K→Bank:=FiniteDrain.scratchSlots keep
inductive Phase | job (p:DescriptorJob.Phase) | clear (p:FiniteDrain.Phase K) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def sameLayout:Layout DescriptorJob.Alphabet Alphabet:=⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
noncomputable def machine (m:TokenTagStream.Mode) (sgn:Bool):Phase→Stmt
  | .job p=>relocate sameLayout Phase.job (fun _=>.clear (FiniteDrain.start K)) (DescriptorJob.machine m sgn p)
  | .clear p=>relocate sameLayout Phase.clear (fun _=>.done) (FiniteDrain.machine slots p)
  | .done=>.halt
def entry (a:DescriptorJob.Cfg):Cfg:=⟨a.l.map Phase.job,a.var,a.stk⟩
def reset (s:Bank→List Bool):Bank→List Bool:=fun k=>if keep k then s k else []
def price (T L:ℕ):ℕ:=T+Fintype.card Bank*(L+6*T+1)+2
theorem calls (m:TokenTagStream.Mode) (sgn:Bool) (p:Phase):stackCalls (machine m sgn p)≤6:=by
  cases p with
  | job p=>rw [machine,relocate_calls];exact DescriptorJob.stack_calls m sgn p
  | clear p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls slots p).trans (by decide)
  | done=>simp [machine,stackCalls]
theorem encoded {m:TokenTagStream.Mode} {sgn:Bool} (a b:DescriptorJob.Cfg) (n L:ℕ)
    (h:Ticks (TM2.step (DescriptorJob.machine m sgn)) n a b) (hb:b.l=none) (ha:Bounded a.stk L)
    (hstart:a.l.isSome=true):
    ∃ t≤price n L,Ticks (TM2.step (machine m sgn)) t (entry a) ⟨none,none,reset b.stk⟩ :=by
  have br:b=⟨none,b.var,b.stk⟩:=by cases b;simp_all
  have hre:Related sameLayout Phase.job (fun _=>.clear (FiniteDrain.start K)) a (entry a):=by
    refine ⟨?_,rfl,?_⟩
    · cases h:a.l with
      | none=>rw [h] at hstart;contradiction
      | some p=>simp [entry,Label,h]
    · funext k;change (a.stk k).map id=_;simp
  rw [br] at h
  obtain ⟨s,hs,hproj,_⟩:=halt_to_next sameLayout Phase.job (fun _=>.clear (FiniteDrain.start K))
    (DescriptorJob.machine m sgn) (machine m sgn) (fun _=>rfl) h hre
  have he:s=b.stk:=by funext k;have h:=congrFun hproj k;change (s k).map id=b.stk k at h;simpa using h
  rw [he] at hs
  have hl:Bounded b.stk (L+n*6):=CountedStackCompiler.run_bound (DescriptorJob.machine m sgn) (by rw [←br] at h;exact h) L 6 ha (DescriptorJob.stack_calls m sgn)
  obtain ⟨t,ht,z,hclear,hz,hv,hreset⟩:=FiniteDrain.actual_clear keep b.stk b.var (L+n*6) hl
  have hz':z=⟨none,none,reset b.stk⟩:=by
    rcases z with ⟨q,r,u⟩
    change q=none at hz
    change r=none at hv
    subst q;subst r
    congr 1
    funext k;exact hreset k
  rw [hz'] at hclear
  have hrel:Related sameLayout Phase.clear (fun _=>.done)
      (FiniteDrain.cfg (some (FiniteDrain.start K)) b.var b.stk)
      ⟨some (.clear (FiniteDrain.start K)),b.var,b.stk⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (b.stk k).map id=b.stk k;simp
  obtain ⟨u,hu,hp,_⟩:=halt_to_next sameLayout Phase.clear (fun _=>.done)
    (FiniteDrain.machine slots) (machine m sgn) (fun _=>rfl) hclear hrel
  have hu':u=reset b.stk:=by funext k;have h:=congrFun hp k;change (u k).map id=reset b.stk k at h;simpa using h
  rw [hu'] at hu
  have hhalt:TM2.step (machine m sgn) ⟨some .done,none,reset b.stk⟩=some ⟨none,none,reset b.stk⟩:=rfl
  refine ⟨n+t+1,?_,ticks_join (ticks_join hs hu) (ticks_one hhalt)⟩
  unfold price
  rw [Nat.mul_comm n 6] at ht
  omega
theorem reset_prefix (s:Bank→List Bool):reset s (.core (.raw .prefix))=s (.core (.raw .prefix)):=rfl
theorem reset_tableI (s:Bank→List Bool):reset s (.core (.desc .tableI))=s (.core (.desc .tableI)):=rfl
theorem reset_tableM (s:Bank→List Bool):reset s (.core (.desc .tableM))=s (.core (.desc .tableM)):=rfl
theorem reset_wire (s:Bank→List Bool):reset s (.writer none)=s (.writer none):=rfl
theorem reset_other (s:Bank→List Bool) (k:Bank) (h:keep k=false):reset s k=[]:=by simp [reset,h]
end SharpSparseBases.Algorithm.Binary.DescriptorRetire
