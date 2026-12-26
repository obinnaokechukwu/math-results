module
public import SharpSparseBases.AlgorithmMachineClearedFeedback
public import SharpSparseBases.AlgorithmMachineRoundRawHandoff
public import SharpSparseBases.AlgorithmMachineFiniteDrain
import Mathlib.Tactic
/-! A single normally halting adaptive feedback child: real candidate
queue from current source generator, paid record terminator, actual
round, two physical pops-to-empty of selected numerator/denominator,
then finite side-swapped ready state. No supplied future round lists. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RoundFeedbackKernel
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:=DynamicLoop.Bank
abbrev Alphabet:=DynamicLoop.Alphabet
abbrev Register:=Option Bool
inductive Phase | seed (side:Bool) | run (side:Bool) (q:DynamicRound.Phase) |
  drain (side:Bool) (q:FiniteDrain.Phase 2) | done (side:Bool)
deriving DecidableEq,Repr
instance:Inhabited Phase:=⟨.seed false⟩
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def slots (i:Fin 2):Bank:=DynamicLoop.clearBank (decide (i.val=1))
def drainLayout:Layout (@FiniteDrain.Alphabet Bank) Alphabet:=⟨(Equiv.refl Bank).toEmbedding,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .seed _side=>.push DynamicLoop.recordBank (fun _=>false) (.goto fun _=>.run _side (.evaluate .next))
  | .run side q=>relocate (DynamicLoop.runLayout side) (Phase.run side) (fun _=>.drain side (FiniteDrain.start 2)) (DynamicRound.machine q)
  | .drain side q=>relocate drainLayout (Phase.drain side) (fun _=>.done (!side)) (FiniteDrain.machine slots q)
  | .done _=>.halt
def cfg (p:Option Phase) (v:Register) (s:Bank→List Bool):Cfg:=⟨p,v,s⟩
theorem slots_inj:Function.Injective slots:=by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | cases e
theorem drainInput_eq (side:Bool) (num den nextBox nextResidual:List Bool) (static:TrialEvaluate.Field→List Bool):
    (DynamicLoop.owners side (DynamicLoop.dirtyInner num den nextBox nextResidual static) []) (slots 0)=num ∧
    (DynamicLoop.owners side (DynamicLoop.dirtyInner num den nextBox nextResidual static) []) (slots 1)=den:=by
  cases side <;> exact ⟨rfl,rfl⟩
theorem drain_result (side:Bool) (num den nextBox nextResidual:List Bool) (static:TrialEvaluate.Field→List Bool):
    Function.update (Function.update (DynamicLoop.owners side (DynamicLoop.dirtyInner num den nextBox nextResidual static) []) (slots 0) [])
      (slots 1) []=DynamicLoop.owners side (DynamicLoop.dirtyInner [] [] nextBox nextResidual static) []:=by
  funext k
  cases side <;> cases k with
  | inner k=>cases k with
    | round b=>cases b with
      | scan b=>cases b with
        | record s f=>cases s <;> cases f <;> rfl
        | _=>rfl
      | _=>rfl
    | current=>rfl
    | list k=>cases k with
      | child k=>cases k with | static f=>cases f <;> rfl | _=>rfl
      | _=>rfl
  | _=>rfl
theorem drain_exact (side:Bool) (num den nextBox nextResidual:List Bool) (static:TrialEvaluate.Field→List Bool):
    Ticks (TM2.step (FiniteDrain.machine slots)) (num.length+den.length+3)
      (FiniteDrain.cfg (some (FiniteDrain.start 2)) none
        (DynamicLoop.owners side (DynamicLoop.dirtyInner num den nextBox nextResidual static) []))
      (FiniteDrain.cfg none none
        (DynamicLoop.owners (!side) (DynamicRound.base nextBox [] [] (Function.update static .residual nextResidual)) [])):=by
  let s:=DynamicLoop.owners side (DynamicLoop.dirtyInner num den nextBox nextResidual static) []
  have H:=drainInput_eq side num den nextBox nextResidual static
  have h1:=FiniteDrain.drain_word slots (0:Fin 2) s num H.1 none
  have hden:(Function.update s (slots 0) []) (slots 1)=den:=by
    rw [Function.update_of_ne (by intro e;have he:=slots_inj e;exact (by decide : (1:Fin 2)≠0) he)]
    exact H.2
  have h2:=FiniteDrain.drain_word slots (1:Fin 2) (Function.update s (slots 0) []) den hden none
  let t:=Function.update (Function.update s (slots 0) []) (slots 1) []
  have h3:Ticks (TM2.step (FiniteDrain.machine slots)) 1 (FiniteDrain.cfg (some .done) none t) (FiniteDrain.cfg none none t):=ticks_one rfl
  have h:=ticks_join (ticks_join h1 h2) h3
  have he:t=DynamicLoop.owners (!side) (DynamicRound.base nextBox [] [] (Function.update static .residual nextResidual)) []:=
    (drain_result side num den nextBox nextResidual static).trans (DynamicLoop.pingpong side nextBox nextResidual [] static)
  change Ticks (TM2.step (FiniteDrain.machine slots)) _ _ (FiniteDrain.cfg none none t) at h
  rw [he] at h
  convert h using 1
  all_goals first | omega | rfl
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

set_option linter.unusedSimpArgs false in

theorem seed_step (side:Bool) (current raw:List Bool) (static:TrialEvaluate.Field→List Bool):
    TM2.step machine (cfg (some (.seed side)) none (DynamicLoop.owners side (DynamicRound.base current [] raw static) []))=
      some (cfg (some (.run side (.evaluate .next))) none (DynamicLoop.owners side (DynamicRound.base current [false] raw static) [])):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,DynamicLoop.owners,Function.update]
  funext k
  cases side <;> cases k with
  | inner b=>cases b with
    | list b=>cases b with
      | child b=>cases b with
        | static f=>cases f <;> rfl
        | build b=>cases b <;> rfl
        | _=>rfl
      | _=>rfl
    | round b=>cases b <;> rfl
    | current=>rfl
  | _=>rfl

theorem encoded_kernel (side:Bool) (n w:ℕ) (current raw nextBox nextResidual:List Bool)
    (static:TrialEvaluate.Field→List Bool) (a:BestScan.Record)
    (ht:Ticks (TM2.step DynamicRound.machine) n
      (DynamicRound.state (some (.evaluate .next)) none (DynamicRound.base current [false] raw static))
      (DynamicRound.state none none (DynamicRound.terminalOwners w a nextBox nextResidual static))):
    Ticks (TM2.step machine) (1+n+(2*w+3)+1)
      (cfg (some (.seed side)) none (DynamicLoop.owners side (DynamicRound.base current [] raw static) []))
      (cfg none none (DynamicLoop.owners (!side) (DynamicRound.base nextBox [] [] (Function.update static .residual nextResidual)) [])):=by
  have h1:=ticks_one (seed_step side current raw static)
  have h2:Ticks (TM2.step machine) n
      (cfg (some (.run side (.evaluate .next))) none (DynamicLoop.owners side (DynamicRound.base current [false] raw static) []))
      (cfg (some (.drain side (FiniteDrain.start 2))) none (DynamicLoop.owners side (DynamicRound.terminalOwners w a nextBox nextResidual static) [])):=by
    apply liftExact (DynamicLoop.runLayout side) (Phase.run side) (fun _=>.drain side (FiniteDrain.start 2)) DynamicRound.machine (fun _=>rfl) ht
    · refine ⟨rfl,rfl,?_⟩;funext k
      change List.map id (DynamicRound.base _ _ _ _ (DynamicLoop.swap side (DynamicLoop.swap side k)))=_
      rw [List.map_id,DynamicLoop.swap_inv];rfl
    · funext k
      change List.map id (DynamicRound.terminalOwners _ _ _ _ _ (DynamicLoop.swap side (DynamicLoop.swap side k)))=_
      rw [List.map_id,DynamicLoop.swap_inv]
    · intro j hj
      cases j with
      | inner k=>exact (hj (DynamicLoop.swap side k) (by change DynamicLoop.Bank.inner k=DynamicLoop.Bank.inner (DynamicLoop.swap side (DynamicLoop.swap side k));rw [DynamicLoop.swap_inv])).elim
      | _=>rfl
  have hd:=drain_exact side (bits w a.num) (bits w a.den) nextBox nextResidual static
  rw [DynamicLoop.dirtyInner_exact] at hd
  simp only [bits_length] at hd
  let out:=DynamicLoop.owners (!side) (DynamicRound.base nextBox [] [] (Function.update static .residual nextResidual)) []
  have h3:Ticks (TM2.step machine) (w+w+3)
      (cfg (some (.drain side (FiniteDrain.start 2))) none (DynamicLoop.owners side (DynamicRound.terminalOwners w a nextBox nextResidual static) []))
      (cfg (some (.done (!side))) none out):=by
    apply liftExact drainLayout (Phase.drain side) (fun _=>.done (!side)) (FiniteDrain.machine slots) (fun _=>rfl) hd
    · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
    · funext k;change List.map id _=_;rw [List.map_id];rfl
    · intro j hj;exact False.elim (hj j rfl)
  have h4:Ticks (TM2.step machine) 1 (cfg (some (.done (!side))) none out) (cfg none none out):=ticks_one rfl
  have h:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
  convert h using 1
  omega
end SharpSparseBases.Algorithm.Binary.RoundFeedbackKernel
