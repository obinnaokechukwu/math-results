module
public import SharpSparseBases.AlgorithmMachineWeightedTrialMaskSource
public import SharpSparseBases.AlgorithmMachineFieldEmit
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedTrialQueue
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev TBank:=WeightedTrialMask.Bank
inductive Bank | trial (b:TBank) | rev | count | out deriving DecidableEq
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | trial (p:WeightedTrialMask.Phase) | branch (ok:Bool) | field (p:FieldEmit.Phase) | header | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def trialLayout:Layout WeightedTrialMask.Alphabet Alphabet:=
  ⟨⟨Bank.trial,fun _ _ h=>Bank.trial.inj h⟩,fun _=>Equiv.refl Bool⟩
def fieldSlot:FieldEmit.Bank→Bank
 | .word=>.trial WeightedTrialMask.boxOwner | .rev=>.rev | .count=>.count | .out=>.out
def fieldLayout:Layout FieldEmit.Alphabet Alphabet:=
  ⟨⟨fieldSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (g k:ℕ):Phase→Stmt
 | .trial p=>relocate trialLayout Phase.trial (fun r=>.branch (r.getD false)) (WeightedTrialMask.machine g k p)
 | .branch true=>.load (fun _=>none) (.goto fun _=>.field .read)
 | .branch false=>.load (fun _=>none) .halt
 | .field p=>relocate fieldLayout Phase.field (fun _=>.header) (FieldEmit.machine p)
 | .header=>.push .out (fun _=>true) (.goto fun _=>.done)
 | .done=>.halt
def owners (s:TBank→List Bool) (out:List Bool):Bank→List Bool | .trial b=>s b | .out=>out | _=>[]
def cfg (p:Option Phase) (r:Register) (s:TBank→List Bool) (out:List Bool):Cfg:=⟨p,r,owners s out⟩
theorem trial_run (g k:ℕ) (s z:TBank→List Bool) (out:List Bool) (ok:Bool) (n:ℕ)
    (h:Ticks (TM2.step (WeightedTrialMask.machine g k)) n
      ⟨some (.trial (.initial (.fan DescriptorInitialPair.fanStart))),none,s⟩ ⟨none,some ok,z⟩):
    Ticks (TM2.step (machine g k)) n
      (cfg (some (.trial (.trial (.initial (.fan DescriptorInitialPair.fanStart))))) none s out)
      (cfg (some (.branch ok)) (some ok) z out):=by
  have hr:Related trialLayout Phase.trial (fun r=>.branch (r.getD false))
    ⟨some (.trial (.initial (.fan DescriptorInitialPair.fanStart))),none,s⟩
    (cfg (some (.trial (.trial (.initial (.fan DescriptorInitialPair.fanStart))))) none s out):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (s b).map id=s b;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next trialLayout Phase.trial (fun r=>.branch (r.getD false))
    (WeightedTrialMask.machine g k) (machine g k) (fun _=>rfl) h hr
  have he:u=owners z out:=by
    funext b;cases b with
    | trial b=>have e:=congrFun hp b;change (u (.trial b)).map id=z b at e;simpa [owners] using e
    | rev=>apply hf;intro q;change Bank.rev≠Bank.trial q;simp
    | count=>apply hf;intro q;change Bank.count≠Bank.trial q;simp
    | out=>apply hf;intro q;change Bank.out≠Bank.trial q;simp
  rw [he] at hu;exact hu
theorem emit_run (g k:ℕ) (z:TBank→List Bool) (out:List Bool):
    let word:=z WeightedTrialMask.boxOwner
    Ticks (TM2.step (machine g k)) (3*word.length+8)
      (cfg (some (.branch true)) (some true) z out)
      (cfg none none (Function.update z WeightedTrialMask.boxOwner []) (true::FieldParse.wire word++out)):=by
  intro word
  have h0:TM2.step (machine g k) (cfg (some (.branch true)) (some true) z out)=
      some (cfg (some (.field .read)) none z out):=rfl
  have hr:Related fieldLayout Phase.field (fun _=>.header) (FieldEmit.cfg (some .read) none word [] [] out)
      (cfg (some (.field .read)) none z out):=by
    refine ⟨rfl,rfl,?_⟩;funext b;cases b <;> change (_:List Bool).map id=_ <;> simp [fieldLayout,fieldSlot,cfg,owners,FieldEmit.cfg,FieldEmit.owners,word]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next fieldLayout Phase.field (fun _=>.header)
    FieldEmit.machine (machine g k) (fun _=>rfl) (FieldEmit.encoded_field word out none) hr
  let z':=Function.update z WeightedTrialMask.boxOwner []
  have he:u=owners z' (FieldParse.wire word++out):=by
    funext b
    cases b with
    | trial b=>
      by_cases hb:b=WeightedTrialMask.boxOwner
      · subst b;have e:=congrFun hp FieldEmit.Bank.word;change (u (.trial WeightedTrialMask.boxOwner)).map id=[] at e
        simpa [owners,z'] using e
      · change u (.trial b)=Function.update z WeightedTrialMask.boxOwner [] b
        rw [Function.update_of_ne hb]
        apply hf;intro q;cases q <;> simp [fieldLayout,fieldSlot,hb]
    | rev=>have e:=congrFun hp FieldEmit.Bank.rev;change (u .rev).map id=[] at e;simpa [owners] using e
    | count=>have e:=congrFun hp FieldEmit.Bank.count;change (u .count).map id=[] at e;simpa [owners] using e
    | out=>have e:=congrFun hp FieldEmit.Bank.out;change (u .out).map id=FieldParse.wire word++out at e;simpa [owners] using e
  rw [he] at hu
  have h1:TM2.step (machine g k) (cfg (some .header) none z' (FieldParse.wire word++out))=
    some (cfg (some .done) none z' (true::FieldParse.wire word++out)):=by
    simp [cfg,machine,TM2.step,TM2.stepAux,owners]
    funext b;cases b <;> rfl
  have h2:TM2.step (machine g k) (cfg (some .done) none z' (true::FieldParse.wire word++out))=
      some (cfg none none z' (true::FieldParse.wire word++out)):=rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_one h0) hu) (ticks_one h1)) (ticks_one h2)
  convert h using 1;omega
end SharpSparseBases.Algorithm.Binary.WeightedTrialQueue
