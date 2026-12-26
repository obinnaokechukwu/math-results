module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixFlagsSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedPrefixJoin
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev IBank:=DescriptorInitialPreparedRun.Bank
abbrev PBank:=DescriptorPrefixInput.PBank
abbrev ISource:=DescriptorInitialPair.Source
abbrev PSource:=DescriptorPrefixInput.Source
inductive Bank | initial (b:IBank) | prefix (b:PBank) | prefixWork | flagWork | remaining | index | den deriving DecidableEq
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | initial (p:DescriptorInitialPreparedRun.Phase) | prefix (p:DescriptorPrefixFlags.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def initialLayout:Layout DescriptorInitialPreparedRun.Alphabet Alphabet:=
  ⟨⟨Bank.initial,fun _ _ h=>Bank.initial.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def sourceSlot:PSource→Bank
 | .shared s=>.initial (.source (DescriptorInitialPair.sources s))
 | .jmag=>.initial (.child DescriptorInitialPair.jOwner)
 | .common=>.initial (.child DescriptorInitialPair.commonOwner)
 | .remaining=>.remaining | .idx=>.index | .den=>.den
noncomputable def sourceBack:Bank→PSource
 | .initial (.source i)=>.shared ((Fintype.equivFin ISource).symm i)
 | .initial (.child b)=>if b=DescriptorInitialPair.jOwner then .jmag else .common
 | .remaining=>.remaining | .index=>.idx | .den=>.den
 | _=>.remaining
theorem source_back (s:PSource):sourceBack (sourceSlot s)=s:=by
  cases s with
  | shared s=>
    change DescriptorPrefixInput.Source.shared ((Fintype.equivFin ISource).symm ((Fintype.equivFin ISource) s))=.shared s
    rw [Equiv.symm_apply_apply]
  | _=>rfl
theorem sourceSlot_inj:Function.Injective sourceSlot:=Function.LeftInverse.injective source_back
noncomputable def prefixSlot:DescriptorPrefixFlags.Bank→Bank
 | none=>.flagWork
 | some (.child b)=>.prefix b
 | some .work=>.prefixWork
 | some (.source i)=>sourceSlot ((Fintype.equivFin PSource).symm i)
noncomputable def prefixBack:Bank→DescriptorPrefixFlags.Bank
 | .flagWork=>none
 | .prefix b=>some (.child b)
 | .prefixWork=>some .work
 | b=>some (.source (DescriptorPrefixInput.sources (sourceBack b)))
theorem prefix_source_back (s:PSource):prefixBack (sourceSlot s)=some (.source (DescriptorPrefixInput.sources s)):=by
  cases s <;> first | rfl | simp [prefixBack,sourceSlot,sourceBack,DescriptorPrefixInput.sources,DescriptorInitialPair.sources,Equiv.symm_apply_apply]
theorem prefixSlot_inj:Function.Injective prefixSlot:=by
  apply Function.LeftInverse.injective (g:=prefixBack)
  intro a
  cases a with
  | none=>rfl
  | some a=>cases a with
    | source i=>
      change prefixBack (sourceSlot ((Fintype.equivFin PSource).symm i))=some (.source i)
      rw [prefix_source_back]
      change some (FiniteFanout.Bank.source ((Fintype.equivFin PSource) ((Fintype.equivFin PSource).symm i)))=some (.source i)
      rw [Equiv.apply_symm_apply]
    | _=>rfl
noncomputable def prefixLayout:Layout DescriptorPrefixFlags.Alphabet Alphabet:=
  ⟨⟨prefixSlot,prefixSlot_inj⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (g k:ℕ):Phase→Stmt
 | .initial p=>relocate initialLayout Phase.initial (fun _=>.prefix .start) (DescriptorInitialPreparedRun.machine g k p)
 | .prefix p=>relocate prefixLayout Phase.prefix (fun _=>.done) (DescriptorPrefixFlags.machine p)
 | .done=>.halt
def owners (s:IBank→List Bool) (p:PBank→List Bool) (remaining index den:List Bool):Bank→List Bool
 | .initial b=>s b | .prefix b=>p b | .remaining=>remaining | .index=>index | .den=>den | _=>[]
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
theorem prefix_view (t:IBank→List Bool) (remaining index den:List Bool) (w:PSource→List Bool)
    (h:∀q,owners t (fun _=>[]) remaining index den (sourceSlot q)=w q):
    project prefixLayout (owners t (fun _=>[]) remaining index den)=
      DescriptorPrefixFlags.owners (DescriptorPrefixPreparedRun.input w).stk:=by
  funext b
  cases b with
  | none=>rfl
  | some b=>cases b with
    | child b=>rfl
    | work=>rfl
    | source i=>
      change (owners t (fun _=>[]) remaining index den (sourceSlot ((Fintype.equivFin PSource).symm i))).map id=
        w ((Fintype.equivFin PSource).symm i)
      exact (List.map_id _).trans (h _)
theorem prefix_run (g k:ℕ) (t:IBank→List Bool) (remaining index den:List Bool) (w:PSource→List Bool)
    (jp:Bool) (u:PBank→List Bool) (n:ℕ)
    (hSource:∀q,owners t (fun _=>[]) remaining index den (sourceSlot q)=w q)
    (h:Ticks (TM2.step DescriptorPrefixFlags.machine) n
      (DescriptorPrefixFlags.cfg (some .start) (some jp) (DescriptorPrefixPreparedRun.input w).stk)
      (DescriptorPrefixFlags.cfg none none (DescriptorPrefixPreparedRun.output w u).stk)):
    ∃ s:Bank→List Bool,Ticks (TM2.step (machine g k)) (n+1)
      (cfg (some (.prefix .start)) (some jp) (owners t (fun _=>[]) remaining index den))
      (cfg none none s) ∧
      project prefixLayout s=DescriptorPrefixFlags.owners (DescriptorPrefixPreparedRun.output w u).stk ∧
      (∀ b,(∀q,b≠prefixSlot q)→s b=owners t (fun _=>[]) remaining index den b):=by
  have hr:Related prefixLayout Phase.prefix (fun _=>.done)
      (DescriptorPrefixFlags.cfg (some .start) (some jp) (DescriptorPrefixPreparedRun.input w).stk)
      (cfg (some (.prefix .start)) (some jp) (owners t (fun _=>[]) remaining index den)):=by
    exact ⟨rfl,rfl,prefix_view t remaining index den w hSource⟩
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next prefixLayout Phase.prefix (fun _=>.done)
    DescriptorPrefixFlags.machine (machine g k) (fun _=>rfl) h hr
  have hl:TM2.step (machine g k) (cfg (some .done) none s)=some (cfg none none s):=rfl
  exact ⟨s,ticks_join hs (ticks_one hl),hp,hf⟩
end SharpSparseBases.Algorithm.Binary.WeightedPrefixJoin
