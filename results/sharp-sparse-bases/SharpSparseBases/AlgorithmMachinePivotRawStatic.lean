module
public import SharpSparseBases.AlgorithmMachinePivotAttemptCycleSource
import Mathlib.Tactic
/-! Actual paid static input fanout for the repeated pivot branch. Each
width word is sourced from a protected raw owner; reverse one and queue
sentinels are physically generated. No prepared candidate record. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRawStatic
open Turing StackLinker CountedStackCompiler ConditionalTM2
open PivotRawAttemptRoute PivotRawAttemptMachine
variable {d:ℕ}
inductive Bank (d:ℕ) | source (k:RawBank d) | dest (k:RawBank d) | saved | fw | work
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (d:ℕ) | reverse (p:CopyWord.Phase) | sentinel
 | copy (p:FiniteFanout.Phase (Fintype.card (RawBank d))) | done
instance : Inhabited (Phase d):=⟨.done⟩
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Reg
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Reg
def route:RawBank d→RawBank d
 | .tail=>.sentinel | .rank _ | .level | .quota=>.empty | k=>k
def reverseSlot:CopyWord.Bank→Bank d
 | .source=>.source .unit | .saved=>.saved | .reverseCopy=>.source .oneRev | .forwardCopy=>.fw
def reverseLayout (d:ℕ):Layout CopyWord.Alphabet (Alphabet d):=
 ⟨⟨reverseSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
noncomputable def fanoutSlot:FiniteFanout.Bank (RawBank d) (Fintype.card (RawBank d))→Bank d
 | .child j=>.dest j | .source i=>.source ((PivotAllFanout.sourceIndex _).symm i) | .work=>.work
noncomputable def fanoutBack:Bank d→FiniteFanout.Bank (RawBank d) (Fintype.card (RawBank d))
 | .dest j=>.child j | .source j=>.source (PivotAllFanout.sourceIndex _ j) | _=>.work
theorem fanout_inj:Function.Injective (fanoutSlot (d:=d)):=by
 apply Function.LeftInverse.injective (g:=fanoutBack)
 intro k
 cases k <;> simp [fanoutSlot,fanoutBack]
noncomputable def fanoutLayout (d:ℕ):Layout (@FiniteFanout.Alphabet (RawBank d) (Fintype.card (RawBank d))) (Alphabet d):=
 ⟨⟨fanoutSlot,fanout_inj⟩,fun _=>Equiv.refl Bool⟩
noncomputable def copyStart (d:ℕ):Phase d:=.copy (.run (LocalRouteCopy.firstPhase (Fintype.card (RawBank d))))
noncomputable def machine:Phase d→Stmt d
 | .reverse p=>relocate (reverseLayout d) Phase.reverse (fun _=>.sentinel) (CopyWord.machine p)
 | .sentinel=>.push (.source .sentinel) (fun _=>false) (.goto fun _=>copyStart d)
 | .copy p=>relocate (fanoutLayout d) Phase.copy (fun _=>.done) (PivotAllFanout.machine route p)
 | .done=>.halt
def inputWords (rad:Fin (d+2)→ℕ) (C w W:ℕ) (weights incidence res:List Bool):RawBank d→List Bool
 | .empty | .rank _ | .level | .quota | .sentinel | .oneRev | .tail=>[]
 | j=>rawWords rad (fun _=>0) 0 0 C w W weights incidence res [] j
def owners (src:RawBank d→List Bool):Bank d→List Bool
 | .source j=>src j | _=>[]
def input (rad:Fin (d+2)→ℕ) (C w W:ℕ) (weights incidence res:List Bool):Cfg d:=
 ⟨some (.reverse (.read true)),none,owners (inputWords rad C w W weights incidence res)⟩
def seedWords (src:RawBank d→List Bool):RawBank d→List Bool:=
 Function.update (Function.update src .oneRev (src .unit).reverse) .sentinel [false]
theorem source_route (rad:Fin (d+2)→ℕ) (C w W:ℕ) (weights incidence res:List Bool):
  (seedWords (inputWords rad C w W weights incidence res))∘route=
  PivotAttemptCycle.staticWords rad C w W weights incidence res [false]:=by
  funext k;cases k <;> rfl
theorem stack_calls (q:Phase d):stackCalls (machine q)≤3:=by
 cases q with
 | reverse p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
 | copy p=>rw [machine,relocate_calls];exact FiniteFanout.calls _ _ _ p
 | _=>simp [machine,stackCalls]
theorem encoded_source (rad:Fin (d+2)→ℕ) (C w W:ℕ) (weights incidence res:List Bool):
  let src:=inputWords rad C w W weights incidence res
  let ready:=seedWords src
  ∃s,Ticks (TM2.step machine) (2*w+5+PivotAllFanout.price route ready) (input rad C w W weights incidence res)
    ⟨none,none,s⟩ ∧
    (∀k,s (.dest k)=PivotAttemptCycle.staticWords rad C w W weights incidence res [false] k) ∧
    (∀k,k≠.oneRev→k≠.sentinel→s (.source k)=src k):=by
  intro src ready
  obtain ⟨a,hA,hAP,hAF⟩:=halt_to_next (reverseLayout d) Phase.reverse (fun _=>.sentinel)
    CopyWord.machine machine (fun _=>rfl) (CopyWord.encoded_reverse_copy (bits w 1) none)
    (b:=input rad C w W weights incidence res) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
  have ha:a (.source .sentinel)=[]:=hAF _ (by intro k e;cases k <;> cases e)
  let b:=Function.update a (.source .sentinel) [false]
  have hPush:Ticks (TM2.step machine) 1 (⟨some .sentinel,none,a⟩:Cfg d) ⟨some (copyStart d),none,b⟩:=by
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,ha,b]
  have hSrc (k:RawBank d):b (.source k)=ready k:=by
    by_cases h1:k=.sentinel
    · subst k;exact Function.update_self ..
    · change Function.update a (.source .sentinel) [false] (.source k)=_
      rw [Function.update_of_ne (fun e=>h1 (Bank.source.inj e))]
      by_cases h2:k=.oneRev
      · subst k
        have H:=congrFun hAP .reverseCopy;change List.map id _=_ at H;rw [List.map_id] at H;exact H
      · by_cases h3:k=.unit
        · subst k
          have H:=congrFun hAP .source;change List.map id _=_ at H;rw [List.map_id] at H;exact H
        · rw [hAF _ (by
          intro k' e
          cases k' with
          | source=>exact h3 (Bank.source.inj e)
          | reverseCopy=>exact h2 (Bank.source.inj e)
          | _=>cases e)]
          simp [ready,seedWords,h1,h2]
          rfl
  have hProj:project (fanoutLayout d) b=(FiniteFanout.cfg
    (some (.run (LocalRouteCopy.firstPhase (Fintype.card (RawBank d))))) none (fun _=>[]) (PivotAllFanout.wordsIndex ready)).stk:=by
    funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | source i=>exact hSrc _
    | child j=>
      change Function.update a (.source .sentinel) [false] (.dest j)=[]
      rw [Function.update_of_ne (by intro e;cases e)]
      exact hAF _ (by intro k e;cases k <;> cases e)
    | work=>
      change Function.update a (.source .sentinel) [false] .work=[]
      rw [Function.update_of_ne (by intro e;cases e)]
      exact hAF _ (by intro k e;cases k <;> cases e)
  obtain ⟨z,hZ,hZP,_⟩:=halt_to_next (fanoutLayout d) Phase.copy (fun _=>.done)
    (PivotAllFanout.machine route) machine (fun _=>rfl) (PivotAllFanout.encoded route ready)
    (b:=⟨some (copyStart d),none,b⟩) ⟨rfl,rfl,hProj⟩
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,none,z⟩:Cfg d) ⟨none,none,z⟩:=ticks_one rfl
  refine ⟨z,?_,?_,?_⟩
  · have h:=ticks_join (ticks_join (ticks_join hA hPush) hZ) hStop
    simp only [bits_length] at h
    convert h using 1 ; omega
  · intro k
    have H:=congrFun hZP (.child k);change List.map id _=_ at H;rw [List.map_id] at H
    exact H.trans (congrFun (source_route rad C w W weights incidence res) k)
  · intro k h1 h2
    have H:=congrFun hZP (.source (PivotAllFanout.sourceIndex (RawBank d) k))
    change List.map id (z (.source ((PivotAllFanout.sourceIndex _).symm ((PivotAllFanout.sourceIndex _) k))))=_ at H
    rw [List.map_id,Equiv.symm_apply_apply] at H
    have h':z (.source k)=ready k:=by
      change z (.source k)=ready ((PivotAllFanout.sourceIndex _).symm ((PivotAllFanout.sourceIndex _) k)) at H
      simpa using H
    simpa [ready,seedWords,h1,h2] using h'
end SharpSparseBases.Algorithm.Binary.PivotRawStatic
