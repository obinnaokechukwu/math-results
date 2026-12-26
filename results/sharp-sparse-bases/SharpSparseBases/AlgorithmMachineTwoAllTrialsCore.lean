module
public import SharpSparseBases.AlgorithmMachineTwoAttemptRead
public import SharpSparseBases.AlgorithmMachineTwoTrialRetireSource
public import SharpSparseBases.AlgorithmMachineTwoRawTrialInputBound

/-! Actual repeated direct trial source controller. The next raw
descriptor is physically parsed; each sample trial computes its own
widths and arithmetic frame, then the actual generated record is
retained while all prior scratch is charged and retired. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAllTrials
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
abbrev Child:=TwoRawWidthAlias.Bank
abbrev Bank:=TwoTrialRetire.Bank⊕Bool
local instance childEq : DecidableEq Child := inferInstance
local instance retireEq : DecidableEq TwoTrialRetire.Bank := inferInstance
local instance selfEq : DecidableEq Bank := inferInstance
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | next | parse (p:TwoAttemptRead.Phase) | trial (p:TwoRawWidthAlias.Phase)
  | retire (p:TwoTrialRetire.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def param (i:Fin 3):Child:=if i.val=0 then .inr (.inl (TwoLibraryOps.base .zeroB))
  else if i.val=1 then .inr (.inl (TwoLibraryOps.aux .rawK)) else .inr (.inl (TwoLibraryOps.base .zeroT))
def streamOwner:Bank:=.inr false
def countOwner:Bank:=.inr true
def childSlot (j:Child):Bank:=.inl (.inl j)
def parseSlot:TwoAttemptRead.Bank→Bank
  | .stream=>streamOwner | .count=>countOwner | .out i=>childSlot (param i)
theorem param_injective:Function.Injective param:=by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h
theorem parse_injective:Function.Injective parseSlot:=by
  intro a b h
  cases a <;> cases b with
  | stream=>first | rfl | cases h
  | count=>first | rfl | cases h
  | out j=>first | (exact congrArg TwoAttemptRead.Bank.out (param_injective (Sum.inl.inj (Sum.inl.inj h)))) | cases h
def parseLayout:Layout TwoAttemptRead.Alphabet Alphabet:=
  ⟨⟨parseSlot,parse_injective⟩,fun _=>Equiv.refl Bool⟩
def trialLayout:Layout TwoRawWidthAlias.Alphabet Alphabet:=⟨⟨childSlot,fun _ _ h=>Sum.inl.inj (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
def retireLayout:Layout TwoTrialRetire.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def trialStart:Phase:=.trial (.width (UnaryHornerCircuit.entry (L:=TwoWidthCircuit.L) 0))
noncomputable def machine:Phase→Stmt
  | .next=>.peek streamOwner (fun _ x=>x) (.branch (·=some true)
      (.load (fun _=>none) (go (.parse .head)))
      (.pop streamOwner (fun _ _=>none) (go .done)))
  | .parse p=>relocate parseLayout Phase.parse (fun _=>trialStart) (TwoAttemptRead.machine p)
  | .trial p=>relocate trialLayout Phase.trial (fun _=>.retire (.drain (FiniteDrain.start TwoTrialRetire.D))) (TwoRawWidthAlias.machine p)
  | .retire p=>relocate retireLayout Phase.retire (fun _=>.next) (TwoTrialRetire.machine p)
  | .done=>.halt
def owners (g:Child→List Bool) (stream count temp:List Bool):Bank→List Bool
  | .inl (.inl j)=>g j | .inl (.inr _)=>temp | .inr false=>stream | .inr true=>count
def cfg (p:Option Phase) (g:Child→List Bool) (stream count temp:List Bool):Cfg:=⟨p,none,owners g stream count temp⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | parse p=>rw [machine,relocate_calls];exact (TwoAttemptRead.stack_calls p).trans (by decide)
  | trial p=>rw [machine,relocate_calls];exact TwoRawWidthAlias.calls p
  | retire p=>rw [machine,relocate_calls];exact (TwoTrialRetire.calls p).trans (by decide)
  | _=>decide
theorem next_run (g:Child→List Bool) (tail:List Bool):
    Ticks (TM2.step machine) 1 (cfg (some .next) g (true::tail) [] [])
      (cfg (some (.parse .head)) g (true::tail) [] []):=ticks_one rfl
theorem finish_run (g:Child→List Bool):
    Ticks (TM2.step machine) 2 (cfg (some .next) g [false] [] []) (cfg none g [] [] []):=by
  have h:TM2.step machine (cfg (some .next) g [false] [] [])=some (cfg (some .done) g [] [] []):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,streamOwner,go]
    funext j
    cases j with
    | inl j=>rw [Function.update_of_ne (by intro e;cases e)];cases j <;> rfl
    | inr j=>
      cases j with
      | false=>rw [Function.update_self];rfl
      | true=>rw [Function.update_of_ne (by decide)];rfl
  exact ticks_join (ticks_one h) (ticks_one rfl)
variable {N R r:ℕ}
def ready (T:TwoTable R r N) (queue:List Bool):Child→List Bool:=(TwoRawWidthAlias.rawInput T 0 0 0 queue).stk
end SharpSparseBases.Algorithm.Binary.TwoAllTrials
