module
public import SharpSparseBases.AlgorithmMachineDescriptorContext
import Mathlib.Tactic

/-! Paid descriptor setup, actual descriptor-to-job emission and
physical scratch retirement on one shared set of child banks.
The 20 distinct source parameter owners are preserved and may be
reused in a later descriptor round. Only the actual prefix, dense
tables and cumulative job stream survive in the child bank array. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorEmitJob
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev K:=DescriptorContext.K
abbrev Bank:=FiniteFanout.Bank DescriptorJob.Bank 20
abbrev Alphabet:=FiniteFanout.Alphabet (B:=DescriptorJob.Bank) (S:=20)
abbrev Register:=Option Bool
inductive Phase | setup (p:FiniteFanout.Phase K) | child (p:DescriptorRetire.Phase) | done deriving DecidableEq
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
def setupLayout:Layout Alphabet Alphabet:=⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def childLayout:Layout DescriptorRetire.Alphabet Alphabet:=
  ⟨⟨FiniteFanout.Bank.child,fun _ _ h=>FiniteFanout.Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (m:TokenTagStream.Mode) (sgn:Bool):Phase→Stmt
  | .setup p=>relocate setupLayout Phase.setup (fun _=>.child (.job (.core (.raw .prefix)))) (DescriptorContext.actualMachine p)
  | .child p=>relocate childLayout Phase.child (fun _=>.done) (DescriptorRetire.machine m sgn p)
  | .done=>.halt
def cfg (p:Option Phase) (r:Register) (child:DescriptorJob.Bank→List Bool) (src:Fin 20→List Bool):Cfg:=
  ⟨p,r,FiniteFanout.owners child src⟩
theorem setup_run (m:TokenTagStream.Mode) (sgn:Bool) (child:DescriptorJob.Bank→List Bool) (src:Fin 20→List Bool)
    (s:FiniteFanout.Cfg DescriptorJob.Bank 20 K)
    (h:Ticks (TM2.step DescriptorContext.actualMachine) (LocalRouteCopy.priceFrom DescriptorContext.routes ⟨0,DescriptorContext.Kpos⟩ src)
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase K))) none child src) s)
    (hl:s.l=some .done) (hv:s.var=none):
    Ticks (TM2.step (machine m sgn))
      (LocalRouteCopy.priceFrom DescriptorContext.routes ⟨0,DescriptorContext.Kpos⟩ src+1)
      (cfg (some (.setup (.run (LocalRouteCopy.firstPhase K)))) none child src)
      ⟨some (.child (.job (.core (.raw .prefix)))),none,s.stk⟩ :=by
  have hs:s=⟨some .done,none,s.stk⟩:=by cases s;simp_all
  have hh:TM2.step DescriptorContext.actualMachine s=some ⟨none,none,s.stk⟩:=by rw [hs];rfl
  have hr:Related setupLayout Phase.setup (fun _=>.child (.job (.core (.raw .prefix))))
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase K))) none child src)
      (cfg (some (.setup (.run (LocalRouteCopy.firstPhase K)))) none child src):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((FiniteFanout.owners child src k).map id)=_;rw [List.map_id];rfl
  obtain ⟨u,hu,hp,_⟩:=halt_to_next setupLayout Phase.setup (fun _=>.child (.job (.core (.raw .prefix))))
    DescriptorContext.actualMachine (machine m sgn) (fun _=>rfl) (ticks_join h (ticks_one hh)) hr
  have he:u=s.stk:=by funext k;have h:=congrFun hp k;change (u k).map id=s.stk k at h;simpa using h
  exact he ▸ hu

theorem child_run (m:TokenTagStream.Mode) (sgn:Bool) (s:Bank→List Bool) (a z:DescriptorRetire.Cfg) (n:ℕ)
    (ha:a.l=some (.job (.core (.raw .prefix)))) (hav:a.var=none)
    (hs:∀ k,s (.child k)=a.stk k) (h:Ticks (TM2.step (DescriptorRetire.machine m sgn)) n a z)
    (hz:z.l=none) (hv:z.var=none):
    ∃ u,Ticks (TM2.step (machine m sgn)) (n+1)
      ⟨some (.child (.job (.core (.raw .prefix)))),none,s⟩ ⟨none,none,u⟩ ∧
      (∀ k,u (.child k)=z.stk k) ∧ (∀ i,u (.source i)=s (.source i)) ∧ u .work=s .work :=by
  have hr:Related childLayout Phase.child (fun _=>.done) a ⟨some (.child (.job (.core (.raw .prefix)))),none,s⟩:=by
    refine ⟨?_,?_,?_⟩
    · simp [Label,ha]
    · exact hav.symm
    · funext k;change (s (.child k)).map id=a.stk k;simpa using hs k
  have he:z=⟨none,none,z.stk⟩:=by cases z;simp_all
  rw [he] at h
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next childLayout Phase.child (fun _=>.done)
    (DescriptorRetire.machine m sgn) (machine m sgn) (fun _=>rfl) h hr
  have hhalt:TM2.step (machine m sgn) ⟨some .done,none,u⟩=some ⟨none,none,u⟩:=rfl
  refine ⟨u,ticks_join hu (ticks_one hhalt),?_,?_,?_⟩
  · intro k;have h:=congrFun hp k;change (u (.child k)).map id=z.stk k at h;simpa using h
  · intro i;exact hf _ (by intro k e;cases e)
  · exact hf _ (by intro k e;cases e)
end SharpSparseBases.Algorithm.Binary.DescriptorEmitJob
