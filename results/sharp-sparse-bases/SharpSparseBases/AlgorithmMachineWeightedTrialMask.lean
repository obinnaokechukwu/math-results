module
public import SharpSparseBases.AlgorithmMachineWeightedTrialSourceFrame
public import SharpSparseBases.AlgorithmMachineWeightedCheckedBoxMeaning
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedTrialMask
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev TBank:=WeightedPrefixJoin.Bank
abbrev GBank:=WeightedGreedyPrepared.Bank
abbrev GSource:=WeightedGreedyRoute.Source
abbrev ISource:=DescriptorInitialPair.Source
inductive Bank | trial (b:TBank) | greedy (b:GreedyBox.Bank) | work | threshold | middle deriving DecidableEq
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | trial (p:WeightedTrialPrefix.Phase) | branch (ok:Bool) | greedy (p:WeightedGreedyPrepared.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def trialLayout:Layout WeightedPrefixJoin.Alphabet Alphabet:=
  ⟨⟨Bank.trial,fun _ _ h=>Bank.trial.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def initialSlot (s:ISource):Bank:=.trial (.initial (.source (DescriptorInitialPair.sources s)))
noncomputable def sourceSlot:GSource→Bank
 | .empty=>initialSlot .empty | .tableI=>initialSlot .tableI | .tableM=>initialSlot .tableM
 | .R=>initialSlot (.dim 0) | .C=>initialSlot (.dim 1) | .N=>initialSlot (.dim 2)
 | .threshold=>.threshold | .middle=>.middle | .prefix=>.trial WeightedPrefixJoin.prefixOwner
def sourceDecode:ISource→GSource
 | .tableI=>.tableI | .tableM=>.tableM | .dim i=>if i=0 then .R else if i=1 then .C else .N
 | _=>.empty
noncomputable def sourceBack:Bank→GSource
 | .trial (.initial (.source i))=>sourceDecode ((Fintype.equivFin ISource).symm i)
 | .trial _=>.prefix | .threshold=>.threshold | .middle=>.middle | _=>.empty
theorem source_back (s:GSource):sourceBack (sourceSlot s)=s:=by
  cases s <;> first | rfl | simp [sourceSlot,initialSlot,sourceBack,sourceDecode,DescriptorInitialPair.sources,Equiv.symm_apply_apply]
noncomputable def greedySlot:GBank→Bank
 | .child b=>.greedy b
 | .work=>.work
 | .source i=>sourceSlot ((Fintype.equivFin GSource).symm i)
noncomputable def greedyBack:Bank→GBank
 | .greedy b=>.child b
 | .work=>.work
 | b=>.source (WeightedGreedyRoute.sources (sourceBack b))
theorem greedy_source_back (s:GSource):greedyBack (sourceSlot s)=.source (WeightedGreedyRoute.sources s):=by
  cases s <;> first | rfl | simp [greedyBack,sourceSlot,initialSlot,sourceBack,sourceDecode,DescriptorInitialPair.sources,Equiv.symm_apply_apply]
theorem greedySlot_inj:Function.Injective greedySlot:=by
  apply Function.LeftInverse.injective (g:=greedyBack)
  intro a
  cases a with
  | source i=>
    change greedyBack (sourceSlot ((Fintype.equivFin GSource).symm i))=.source i
    rw [greedy_source_back]
    change FiniteFanout.Bank.source ((Fintype.equivFin GSource) ((Fintype.equivFin GSource).symm i))=.source i
    rw [Equiv.apply_symm_apply]
  | _=>rfl
noncomputable def greedyLayout:Layout WeightedGreedyPrepared.Alphabet Alphabet:=
  ⟨⟨greedySlot,greedySlot_inj⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (g k:ℕ):Phase→Stmt
 | .trial p=>relocate trialLayout Phase.trial (fun r=>.branch (r.getD false)) (WeightedTrialPrefix.machine g k p)
 | .branch true=>.load (fun _=>none) (.goto fun _=>.greedy (.fan WeightedGreedyRoute.fanStart))
 | .branch false=>.load (fun _=>some false) .halt
 | .greedy p=>relocate greedyLayout Phase.greedy (fun _=>.done) (WeightedGreedyPrepared.machine p)
 | .done=>.load (fun _=>some true) .halt
def owners (s:TBank→List Bool) (t mid:List Bool):Bank→List Bool
 | .trial b=>s b | .threshold=>t | .middle=>mid | _=>[]
def cfg (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩
def boxOwner:Bank:=.greedy .out
theorem trial_run (g k:ℕ) (s z:TBank→List Bool) (t mid:List Bool) (ok:Bool) (n:ℕ)
    (h:Ticks (TM2.step (WeightedTrialPrefix.machine g k)) n
      ⟨some (.initial (.fan DescriptorInitialPair.fanStart)),none,s⟩ ⟨none,some ok,z⟩):
    Ticks (TM2.step (machine g k)) n
      (cfg (some (.trial (.initial (.fan DescriptorInitialPair.fanStart)))) none (owners s t mid))
      (cfg (some (.branch ok)) (some ok) (owners z t mid)):=by
  have hr:Related trialLayout Phase.trial (fun r=>.branch (r.getD false))
    ⟨some (.initial (.fan DescriptorInitialPair.fanStart)),none,s⟩
    (cfg (some (.trial (.initial (.fan DescriptorInitialPair.fanStart)))) none (owners s t mid)):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (s b).map id=s b;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next trialLayout Phase.trial (fun r=>.branch (r.getD false))
    (WeightedTrialPrefix.machine g k) (machine g k) (fun _=>rfl) h hr
  have he:u=owners z t mid:=by
    funext b;cases b with
    | trial b=>have e:=congrFun hp b;change (u (.trial b)).map id=z b at e;simpa [owners] using e
    | greedy b=>apply hf;intro q;change Bank.greedy b≠Bank.trial q;simp
    | work=>apply hf;intro q;change Bank.work≠Bank.trial q;simp
    | threshold=>apply hf;intro q;change Bank.threshold≠Bank.trial q;simp
    | middle=>apply hf;intro q;change Bank.middle≠Bank.trial q;simp
  rw [he] at hu;exact hu
theorem greedy_view (z:TBank→List Bool) (t mid:List Bool) (w:GSource→List Bool)
    (h:∀q,owners z t mid (sourceSlot q)=w q):
    project greedyLayout (owners z t mid)=(WeightedGreedyPrepared.input w).stk:=by
  funext b
  cases b with
  | child b=>rfl
  | work=>rfl
  | source i=>
    change (owners z t mid (sourceSlot ((Fintype.equivFin GSource).symm i))).map id=w ((Fintype.equivFin GSource).symm i)
    exact (List.map_id _).trans (h _)
theorem greedy_run (g k:ℕ) (z:TBank→List Bool) (t mid:List Bool) (w:GSource→List Bool)
    (u:GreedyBox.Bank→List Bool) (r:Register) (n:ℕ)
    (hSource:∀q,owners z t mid (sourceSlot q)=w q)
    (h:Ticks (TM2.step WeightedGreedyPrepared.machine) n (WeightedGreedyPrepared.input w) (WeightedGreedyPrepared.output w r u)):
    ∃ s:Bank→List Bool,Ticks (TM2.step (machine g k)) (n+2)
      (cfg (some (.branch true)) (some true) (owners z t mid)) (cfg none (some true) s) ∧ s boxOwner=u .out:=by
  have h0:TM2.step (machine g k) (cfg (some (.branch true)) (some true) (owners z t mid))=
      some (cfg (some (.greedy (.fan WeightedGreedyRoute.fanStart))) none (owners z t mid)):=rfl
  have hr:Related greedyLayout Phase.greedy (fun _=>.done) (WeightedGreedyPrepared.input w)
      (cfg (some (.greedy (.fan WeightedGreedyRoute.fanStart))) none (owners z t mid)):=by
    exact ⟨rfl,rfl,greedy_view z t mid w hSource⟩
  obtain ⟨s,hs,hp,_⟩:=halt_to_next greedyLayout Phase.greedy (fun _=>.done)
    WeightedGreedyPrepared.machine (machine g k) (fun _=>rfl) h hr
  have hlast:TM2.step (machine g k) (cfg (some .done) r s)=some (cfg none (some true) s):=rfl
  have he:=congrFun hp (.child GreedyBox.Bank.out)
  change (s boxOwner).map id=u .out at he
  rw [List.map_id] at he
  refine ⟨s,?_,he⟩
  have hfull:=ticks_join (ticks_join (ticks_one h0) hs) (ticks_one hlast)
  convert hfull using 1;omega
end SharpSparseBases.Algorithm.Binary.WeightedTrialMask
