module
public import SharpSparseBases.AlgorithmMachineWeightedPrefixJoinSource
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixGuardedSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedTrialPrefix
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open WeightedPrefixJoin (IBank PBank ISource PSource Bank Alphabet Register initialLayout prefixLayout sourceSlot prefixSlot owners prefix_view prefixOwner)
inductive Phase | initial (p:DescriptorInitialPreparedRun.Phase) | prefix (p:DescriptorPrefixGuarded.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
noncomputable def machine (g k:ℕ):Phase→Stmt
 | .initial p=>relocate initialLayout Phase.initial (fun _=>.prefix .start) (DescriptorInitialPreparedRun.machine g k p)
 | .prefix p=>relocate prefixLayout Phase.prefix (fun _=>.done) (DescriptorPrefixGuarded.machine p)
 | .done=>.halt
def cfg (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩
theorem initial_run (g k:ℕ) (s t:IBank→List Bool) (r:Register) (remaining index den:List Bool) (n:ℕ)
    (h:Ticks (TM2.step (DescriptorInitialPreparedRun.machine g k)) n
      ⟨some (.fan DescriptorInitialPair.fanStart),none,s⟩ ⟨none,r,t⟩):
    Ticks (TM2.step (machine g k)) n
      (cfg (some (.initial (.fan DescriptorInitialPair.fanStart))) none (owners s (fun _=>[]) remaining index den))
      (cfg (some (.prefix .start)) r (owners t (fun _=>[]) remaining index den)):=by
  have hr:Related initialLayout Phase.initial (fun _=>.prefix .start)
    ⟨some (.fan DescriptorInitialPair.fanStart),none,s⟩
    (cfg (some (.initial (.fan DescriptorInitialPair.fanStart))) none (owners s (fun _=>[]) remaining index den)):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (s b).map id=s b;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next initialLayout Phase.initial (fun _=>.prefix .start)
    (DescriptorInitialPreparedRun.machine g k) (machine g k) (fun _=>rfl) h hr
  have he:u=owners t (fun _=>[]) remaining index den:=by
    funext b
    cases b with
    | initial b=>have e:=congrFun hp b;change (u (.initial b)).map id=t b at e;simpa [owners] using e
    | «prefix» b=>apply hf;intro q;change Bank.prefix b≠Bank.initial q;simp
    | prefixWork=>apply hf;intro q;change Bank.prefixWork≠Bank.initial q;simp
    | flagWork=>apply hf;intro q;change Bank.flagWork≠Bank.initial q;simp
    | remaining=>apply hf;intro q;change Bank.remaining≠Bank.initial q;simp
    | index=>apply hf;intro q;change Bank.index≠Bank.initial q;simp
    | den=>apply hf;intro q;change Bank.den≠Bank.initial q;simp
  rw [he] at hu;exact hu
theorem prefix_run (g k:ℕ) (t:IBank→List Bool) (remaining index den:List Bool) (w:PSource→List Bool)
    (jp ok:Bool) (u:DescriptorPrefixGuarded.CBank→List Bool) (n:ℕ)
    (hSource:∀q,owners t (fun _=>[]) remaining index den (sourceSlot q)=w q)
    (h:Ticks (TM2.step DescriptorPrefixGuarded.machine) n
      (DescriptorPrefixGuarded.cfg (some .start) (some jp) (DescriptorPrefixPreparedRun.input w).stk)
      (DescriptorPrefixGuarded.cfg none (some ok) u)):
    ∃ s:Bank→List Bool,Ticks (TM2.step (machine g k)) (n+1)
      (cfg (some (.prefix .start)) (some jp) (owners t (fun _=>[]) remaining index den))
      (cfg none (some ok) s) ∧
      project prefixLayout s=DescriptorPrefixGuarded.owners u ∧
      (∀ b,(∀q,b≠prefixSlot q)→s b=owners t (fun _=>[]) remaining index den b):=by
  have hr:Related prefixLayout Phase.prefix (fun _=>.done)
      (DescriptorPrefixGuarded.cfg (some .start) (some jp) (DescriptorPrefixPreparedRun.input w).stk)
      (cfg (some (.prefix .start)) (some jp) (owners t (fun _=>[]) remaining index den)):=by
    exact ⟨rfl,rfl,prefix_view t remaining index den w hSource⟩
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next prefixLayout Phase.prefix (fun _=>.done)
    DescriptorPrefixGuarded.machine (machine g k) (fun _=>rfl) h hr
  have hl:TM2.step (machine g k) (cfg (some .done) (some ok) s)=some (cfg none (some ok) s):=rfl
  exact ⟨s,ticks_join hs (ticks_one hl),hp,hf⟩
end SharpSparseBases.Algorithm.Binary.WeightedTrialPrefix
