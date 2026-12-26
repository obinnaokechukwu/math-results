module
public import SharpSparseBases.AlgorithmMachineWeightedTrialInventory
public import SharpSparseBases.AlgorithmMachineWeightedTrialQueueSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedRawAttempt
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev IBank:=WeightedTrialInventory.Bank
abbrev QBank:=WeightedTrialQueue.Bank
inductive Bank | inventory (b:IBank) | greedy (b:GreedyBox.Bank) | threshold | middle | greedyWork | queueRev | queueCount | out
  deriving DecidableEq
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | inventory (p:WeightedTrialInventory.Phase) | queue (p:WeightedTrialQueue.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def inventoryLayout:Layout WeightedTrialInventory.Alphabet Alphabet:=
  ⟨⟨Bank.inventory,fun _ _ h=>Bank.inventory.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def queueSlot:QBank→Bank
 | .trial (.trial b)=>.inventory (WeightedTrialInventory.trialSlot b)
 | .trial (.greedy b)=>.greedy b
 | .trial .threshold=>.threshold | .trial .middle=>.middle | .trial .work=>.greedyWork
 | .rev=>.queueRev | .count=>.queueCount | .out=>.out
noncomputable def queueBack:Bank→QBank
 | .inventory b=>.trial (.trial (WeightedTrialInventory.trialBack b))
 | .greedy b=>.trial (.greedy b)
 | .threshold=>.trial .threshold | .middle=>.trial .middle | .greedyWork=>.trial .work
 | .queueRev=>.rev | .queueCount=>.count | .out=>.out
theorem queueSlot_inj:Function.Injective queueSlot:=by
  apply Function.LeftInverse.injective (g:=queueBack)
  intro b
  cases b with
  | trial b=>cases b with
    | trial b=>
      have e:WeightedTrialInventory.trialBack (WeightedTrialInventory.trialSlot b)=b:=by
        cases b with
        | initial b=>cases b with
          | source i=>
            change WeightedTrialInventory.trialBack (WeightedTrialInventory.sourceSlot ((Fintype.equivFin DescriptorInitialPair.Source).symm i))=.initial (.source i)
            rw [WeightedTrialInventory.trial_source_back]
            change WeightedPrefixJoin.Bank.initial (.source ((Fintype.equivFin DescriptorInitialPair.Source) ((Fintype.equivFin DescriptorInitialPair.Source).symm i)))=_
            rw [Equiv.apply_symm_apply]
          | _=>rfl
        | _=>rfl
      exact congrArg WeightedTrialQueue.Bank.trial (congrArg WeightedTrialMask.Bank.trial e)
    | _=>rfl
  | _=>rfl
noncomputable def queueLayout:Layout WeightedTrialQueue.Alphabet Alphabet:=
  ⟨⟨queueSlot,queueSlot_inj⟩,fun _=>Equiv.refl Bool⟩
def queueStart:WeightedTrialQueue.Phase:=.trial (.trial (.initial (.fan DescriptorInitialPair.fanStart)))
noncomputable def machine (g k:ℕ):Phase→Stmt
 | .inventory p=>relocate inventoryLayout Phase.inventory (fun _=>.queue queueStart) (WeightedTrialInventory.machine p)
 | .queue p=>relocate queueLayout Phase.queue (fun _=>.done) (WeightedTrialQueue.machine g k p)
 | .done=>.halt
def owners (s:IBank→List Bool) (t mid out:List Bool):Bank→List Bool
 | .inventory b=>s b | .threshold=>t | .middle=>mid | .out=>out | _=>[]
def cfg (p:Option Phase) (r:Register) (s:Bank→List Bool):Cfg:=⟨p,r,s⟩
def input (R C N B g k t:ℕ) (I M Y mid out:List Bool):Cfg:=
  cfg (some (.inventory .seed)) none (owners (WeightedTrialInventory.input R C N B g k I M Y).stk (List.replicate t false) mid out)
theorem inventory_run (R C N B g k t:ℕ) (I M Y mid out:List Bool) (hR:0<R):
    Ticks (TM2.step (machine g k)) (WeightedTrialInventory.price R C N B g k)
      (input R C N B g k t I M Y mid out)
      (cfg (some (.queue queueStart)) none (owners (WeightedTrialInventory.output R C N B g k I M Y).stk (List.replicate t false) mid out)):=by
  let a:=WeightedTrialInventory.input R C N B g k I M Y
  let z:=WeightedTrialInventory.output R C N B g k I M Y
  have hr:Related inventoryLayout Phase.inventory (fun _=>.queue queueStart) a
      (input R C N B g k t I M Y mid out):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (a.stk b).map id=a.stk b;simp
  obtain ⟨s,h,hp,hf⟩:=halt_to_next inventoryLayout Phase.inventory (fun _=>.queue queueStart)
    WeightedTrialInventory.machine (machine g k) (fun _=>rfl) (WeightedTrialInventory.encoded R C N B g k I M Y hR) hr
  have he:s=owners z.stk (List.replicate t false) mid out:=by
    funext b
    cases b with
    | inventory b=>have e:=congrFun hp b;change (s (.inventory b)).map id=z.stk b at e;simpa [owners] using e
    | greedy b=>apply hf;intro q;change Bank.greedy b≠Bank.inventory q;simp
    | threshold=>apply hf;intro q;change Bank.threshold≠Bank.inventory q;simp
    | middle=>apply hf;intro q;change Bank.middle≠Bank.inventory q;simp
    | greedyWork=>apply hf;intro q;change Bank.greedyWork≠Bank.inventory q;simp
    | queueRev=>apply hf;intro q;change Bank.queueRev≠Bank.inventory q;simp
    | queueCount=>apply hf;intro q;change Bank.queueCount≠Bank.inventory q;simp
    | out=>apply hf;intro q;change Bank.out≠Bank.inventory q;simp
  rw [he] at h;exact h
theorem queue_view (s:IBank→List Bool) (z:WeightedPrefixJoin.Bank→List Bool) (t mid out:List Bool)
    (h:project WeightedTrialInventory.trialLayout s=z):
    project queueLayout (owners s t mid out)=WeightedTrialQueue.owners (WeightedTrialMask.owners z t mid) out:=by
  funext b
  cases b with
  | trial b=>cases b with
    | trial b=>
      have e:=congrFun h b
      change (s (WeightedTrialInventory.trialSlot b)).map id=z b at e
      exact e
    | threshold=>change t.map id=t;exact List.map_id _
    | middle=>change mid.map id=mid;exact List.map_id _
    | _=>rfl
  | out=>change out.map id=out;exact List.map_id _
  | _=>rfl
theorem queue_run (g k:ℕ) (s:IBank→List Bool) (z:WeightedPrefixJoin.Bank→List Bool)
    (t mid out out':List Bool) (w:WeightedTrialMask.Bank→List Bool) (n:ℕ)
    (hView:project WeightedTrialInventory.trialLayout s=z)
    (h:Ticks (TM2.step (WeightedTrialQueue.machine g k)) n
      (WeightedTrialQueue.cfg (some queueStart) none (WeightedTrialMask.owners z t mid) out)
      (WeightedTrialQueue.cfg none none w out')):
    ∃ u:Bank→List Bool,Ticks (TM2.step (machine g k)) (n+1)
     (cfg (some (.queue queueStart)) none (owners s t mid out)) (cfg none none u) ∧ u .out=out':=by
  have hr:Related queueLayout Phase.queue (fun _=>.done)
      (WeightedTrialQueue.cfg (some queueStart) none (WeightedTrialMask.owners z t mid) out)
      (cfg (some (.queue queueStart)) none (owners s t mid out)):=by
    exact ⟨rfl,rfl,queue_view s z t mid out hView⟩
  obtain ⟨u,hu,hp,_⟩:=halt_to_next queueLayout Phase.queue (fun _=>.done)
    (WeightedTrialQueue.machine g k) (machine g k) (fun _=>rfl) h hr
  have hlast:TM2.step (machine g k) (cfg (some .done) none u)=some (cfg none none u):=rfl
  have e:=congrFun hp WeightedTrialQueue.Bank.out
  change (u .out).map id=out' at e
  exact ⟨u,ticks_join hu (ticks_one hlast),by simpa using e⟩
end SharpSparseBases.Algorithm.Binary.WeightedRawAttempt
