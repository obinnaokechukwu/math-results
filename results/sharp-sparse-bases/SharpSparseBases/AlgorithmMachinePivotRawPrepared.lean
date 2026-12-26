module
public import SharpSparseBases.AlgorithmMachinePivotRawStatic
public import SharpSparseBases.AlgorithmMachinePivotRawParams
public import SharpSparseBases.AlgorithmMachinePivotAllAttempts
import Mathlib.Tactic
/-! Actual repeated-pivot preparation and loop on one physical set of
owners. Parameter stream and static inputs are physically produced before
the first actual attempt. No prefilled attempt wire or candidate queue. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRawPrepared
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotRawAttemptRoute PivotRawAttemptMachine
variable {d:ℕ}
inductive Bank (d:ℕ) | raw (k:RawBank d) | par (k:PivotRawParams.Bank d)
 | static (k:PivotRawStatic.Bank d) | cycle (k:PivotAttemptCycle.Bank d)
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (d:ℕ) | params (p:PivotRawParams.Phase d)
 | static (p:PivotRawStatic.Phase d) | run (p:PivotAttemptCycle.Control d) | done
instance : Inhabited (Phase d):=⟨.done⟩
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Reg
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Reg
def outKey (d:ℕ):Bank d:=.cycle (PivotAttemptCycle.queueKey d)
def paramSlot:PivotRawParams.Bank d→Bank d
 | .radix i=>.raw (.cap i) | .residual=>.raw .residual
 | .loop (.emit .out)=>.cycle (PivotAttemptCycle.streamKey d)
 | k=>.par k
def paramBack:Bank d→PivotRawParams.Bank d
 | .raw (.cap i)=>.radix i | .raw .residual=>.residual
 | .cycle (.decode (.header .stream))=>PivotRawParams.outKey d
 | .par k=>k | _=>.work
theorem param_inj:Function.Injective (paramSlot (d:=d)):=by
 apply Function.LeftInverse.injective (g:=paramBack)
 intro k
 cases k with
 | loop k=>cases k with | odo k=>rfl | emit k=>cases k <;> rfl
 | _=>rfl
def paramLayout (d:ℕ):Layout (PivotRawParams.Alphabet d) (Alphabet d):=
 ⟨⟨paramSlot,param_inj⟩,fun _=>Equiv.refl Bool⟩
def staticSlot:PivotRawStatic.Bank d→Bank d
 | .source k=>.raw k | .dest k=>.cycle (.static k) | k=>.static k
def staticBack:Bank d→PivotRawStatic.Bank d
 | .raw k=>.source k | .cycle (.static k)=>.dest k | .static k=>k | _=>.work
theorem static_inj:Function.Injective (staticSlot (d:=d)):=by
 apply Function.LeftInverse.injective (g:=staticBack)
 intro k;cases k <;> rfl
def staticLayout (d:ℕ):Layout (PivotRawStatic.Alphabet d) (Alphabet d):=
 ⟨⟨staticSlot,static_inj⟩,fun _=>Equiv.refl Bool⟩
def cycleLayout (d:ℕ):Layout (PivotAttemptCycle.Alphabet (d:=d)) (Alphabet d):=
 ⟨⟨Bank.cycle,fun _ _ e=>Bank.cycle.inj e⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase d→Stmt d
 | .params p=>relocate (paramLayout d) Phase.params (fun _=>.static (.reverse (.read true))) (PivotRawParams.machine p)
 | .static p=>relocate (staticLayout d) Phase.static (fun _=>.run .next) (PivotRawStatic.machine p)
 | .run p=>relocate (cycleLayout d) Phase.run (fun _=>.done) (PivotAttemptCycle.machine p)
 | .done=>.halt
def owners (raw:RawBank d→List Bool):Bank d→List Bool
 | .raw k=>raw k | _=>[]
def input (raw:RawBank d→List Bool):Cfg d:=
 ⟨some (.params (.copy (LocalRouteCopy.firstPhase (d+2)))),none,owners raw⟩
theorem stack_calls (p:Phase d):stackCalls (machine p)≤4:=by
 cases p with
 | params q=>rw [machine,relocate_calls];exact (PivotRawParams.stack_calls q).trans (by decide)
 | static q=>rw [machine,relocate_calls];exact (PivotRawStatic.stack_calls q).trans (by decide)
 | run q=>rw [machine,relocate_calls];exact PivotAttemptCycle.stack_calls q
 | done=>simp [machine,stackCalls]
theorem encoded_attach (rad:Fin (d+2)→ℕ) (C w W:ℕ) (weights incidence res params expected:List Bool)
    (t n:ℕ) (a:PivotRawParams.Bank d→List Bool)
    (hP:Ticks (TM2.step PivotRawParams.machine) t (PivotRawParams.input rad res) ⟨none,none,a⟩)
    (hStream:a (PivotRawParams.outKey d)=params)
    (hRad:∀i,a (.radix i)=List.replicate (rad i-1) false) (hRes:a .residual=res)
    (hLoop:Ticks (TM2.step PivotAttemptCycle.machine) n
      (PivotAttemptCycle.input (PivotAttemptCycle.staticWords rad C w W weights incidence res [false]) params)
      (PivotAttemptCycle.cfg none none (PivotAttemptCycle.state
        (PivotAttemptCycle.staticWords rad C w W weights incidence res expected) [false]))):
    let raw:=PivotRawStatic.inputWords rad C w W weights incidence res
    let ready:=PivotRawStatic.seedWords raw
    ∃ z,Ticks (TM2.step machine) (t+(2*w+5+PivotAllFanout.price PivotRawStatic.route ready)+n+1)
      (input raw) ⟨none,none,z⟩ ∧ z (outKey d)=expected ∧
      (∀k,k≠.oneRev→k≠.sentinel→z (.raw k)=raw k):=by
  intro raw ready
  obtain ⟨s,hS,hSP,hSF⟩:=halt_to_next (paramLayout d) Phase.params (fun _=>.static (.reverse (.read true)))
    PivotRawParams.machine machine (fun _=>rfl) hP (b:=input raw) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | loop k=>cases k with | odo k=>rfl | emit k=>cases k <;> rfl
      | _=>rfl⟩
  have hsRaw (k:RawBank d):s (.raw k)=raw k:=by
    cases k with
    | cap i=>have H:=congrFun hSP (.radix i);change List.map id _=_ at H;rw [List.map_id,hRad] at H;exact H
    | residual=>have H:=congrFun hSP .residual;change List.map id _=_ at H;rw [List.map_id,hRes] at H;exact H
    | _=>apply hSF;intro k e;cases k with
      | loop k=>cases k with | odo k=>cases e | emit k=>cases k <;> cases e
      | _=>cases e
  have hsStream:s (.cycle (PivotAttemptCycle.streamKey d))=params:=by
    have H:=congrFun hSP (PivotRawParams.outKey d);change List.map id _=_ at H;rw [List.map_id,hStream] at H;exact H
  obtain ⟨b,hB,hBD,hBF⟩:=PivotRawStatic.encoded_source rad C w W weights incidence res
  obtain ⟨v,hV,hVP,hVF⟩:=halt_to_next (staticLayout d) Phase.static (fun _=>.run .next)
    PivotRawStatic.machine machine (fun _=>rfl) hB (b:=⟨some (.static (.reverse (.read true))),none,s⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | source k=>exact hsRaw k
      | _=>apply hSF;intro k e;cases k with
        | loop k=>cases k with | odo k=>cases e | emit k=>cases k <;> cases e
        | _=>cases e⟩
  have hvStream:v (.cycle (PivotAttemptCycle.streamKey d))=params:=
    (hVF _ (by intro k e;cases k <;> cases e)).trans hsStream
  have hvStatic (k:RawBank d):v (.cycle (.static k))=PivotAttemptCycle.staticWords rad C w W weights incidence res [false] k:=by
    have H:=congrFun hVP (.dest k);change List.map id _=_ at H;rw [List.map_id,hBD] at H;exact H
  have hOther (k:PivotAttemptCycle.Bank d) (h1:k≠PivotAttemptCycle.streamKey d)
      (h2:∀j,k≠.static j):v (.cycle k)=[]:=by
    apply (hVF _ ?_).trans
    · apply hSF
      intro j e
      cases j with
      | loop j=>
        cases j with
        | odo j=>cases e
        | emit j=>cases j <;> first | exact h1 (Bank.cycle.inj e) | cases e
      | _=>cases e
    · intro j e
      cases j with
      | dest j=>exact h2 j (Bank.cycle.inj e)
      | _=>cases e
  have hProj:project (cycleLayout d) v=(PivotAttemptCycle.input
      (PivotAttemptCycle.staticWords rad C w W weights incidence res [false]) params).stk:=by
    funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | static k=>exact hvStatic k
    | decode k=>
      cases k with
      | header k=>
        cases k with
        | stream=>exact hvStream
        | _=>exact hOther _ (by intro e;cases e) (by intro j e;cases e)
      | _=>exact hOther _ (by intro e;cases e) (by intro j e;cases e)
    | _=>exact hOther _ (by intro e;cases e) (by intro j e;cases e)
  obtain ⟨z,hZ,hZP,hZF⟩:=halt_to_next (cycleLayout d) Phase.run (fun _=>.done)
    PivotAttemptCycle.machine machine (fun _=>rfl) hLoop (b:=⟨some (.run .next),none,v⟩) ⟨rfl,rfl,hProj⟩
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,none,z⟩:Cfg d) ⟨none,none,z⟩:=ticks_one rfl
  refine ⟨z,ticks_join (ticks_join (ticks_join hS hV) hZ) hStop,?_,?_⟩
  · have H:=congrFun hZP (PivotAttemptCycle.queueKey d);change List.map id _=_ at H;rw [List.map_id] at H;exact H
  · intro k h1 h2
    rw [hZF _ (by intro k e;cases e)]
    have H:=congrFun hVP (.source k);change List.map id _=_ at H;rw [List.map_id,hBF k h1 h2] at H;exact H
end SharpSparseBases.Algorithm.Binary.PivotRawPrepared
