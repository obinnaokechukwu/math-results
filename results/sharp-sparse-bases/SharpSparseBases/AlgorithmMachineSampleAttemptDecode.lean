module
public import SharpSparseBases.AlgorithmMachineRawHeader
public import SharpSparseBases.AlgorithmMachineSampleParameterOrder
public import SharpSparseBases.AlgorithmMachineUnaryTrueMove
import Mathlib.Tactic
/-! Actual weighted group record parser. The level field spends its
one compulsory token and converts to true unary for the class scan;
all positive b_i fields remain literal false unary. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleAttemptDecode
open Turing StackLinker CountedStackCompiler ConditionalTM2
variable {d:ℕ}
inductive Bank (d:ℕ) | header (k:RawHeader.Bank (d+1)) | level
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (d:ℕ) | next | parse (p:RawHeader.Phase (d+1)) | trim | convert (p:UnaryTrueMove.Phase) | done
deriving DecidableEq,Repr,Fintype
instance:Inhabited (Phase d):=⟨.done⟩
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Reg
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Reg
def headerLayout (d:ℕ):Layout (RawHeader.Alphabet (d+1)) (Alphabet d):=
 ⟨⟨Bank.header,fun _ _ e=>Bank.header.inj e⟩,fun _=>Equiv.refl Bool⟩
def convertSlot:UnaryTrueMove.Bank→Bank d
 | .source=>.header (.field 0) | .out=>.level
def convertLayout (d:ℕ):Layout UnaryTrueMove.Alphabet (Alphabet d):=
 ⟨⟨convertSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase d→Stmt d
 | .next=>.pop (.header .stream) (fun _ b=>b) (.branch (·=some true)
      (.load (fun _=>none) (.goto fun _=>.parse (RawHeader.phaseAt (d+1) 0))) (.goto fun _=>.done))
 | .parse p=>relocate (headerLayout d) Phase.parse (fun _=>.trim) (RawHeader.machine p)
 | .trim=>.pop (.header (.field 0)) (fun _ _=>none) (.goto fun _=>.convert .next)
 | .convert p=>relocate (convertLayout d) Phase.convert (fun _=>.done) (UnaryTrueMove.machine p)
 | .done=>.load (fun _=>none) .halt
def owners (wire:List Bool) (fields:Fin (d+1)→List Bool) (v:List Bool):Bank d→List Bool
 | .header k=>RawHeader.owners wire [] [] fields k | .level=>v
def cfg (p:Option (Phase d)) (v:Reg) (wire:List Bool) (fields:Fin (d+1)→List Bool) (lev:List Bool):Cfg d:=
  ⟨p,v,owners wire fields lev⟩
def fields (v:ℕ) (b:Fin d→ℕ):Fin (d+1)→List Bool:=Fin.cons (List.replicate (v+1) false) (fun i=>List.replicate (b i) false)
def finalFields (b:Fin d→ℕ):Fin (d+1)→List Bool:=Fin.cons [] (fun i=>List.replicate (b i) false)
theorem key_header (v:ℕ) (b:Fin d→ℕ) (hb:∀i,0<b i):
    PivotParameterOrder.keyRecord (SampleParameterOrder.key (v,b))=true::RawHeader.wireFrom (fields v b) 0:=by
  unfold PivotParameterOrder.keyRecord SampleParameterOrder.key RawHeader.wireFrom RawHeader.pending
  simp only [List.drop_zero,List.ofFn_cons,List.flatMap_def,List.map_cons,List.map_ofFn,Function.comp_def,fields,List.flatten_cons]
  congr 2
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [show b i-1+1=b i by have:=hb i;omega]
theorem stack_calls (p:Phase d):stackCalls (machine p)≤2:=by
  cases p with
  | parse p=>rw [machine,relocate_calls];exact RawHeader.stack_calls p
  | convert p=>rw [machine,relocate_calls];exact UnaryTrueMove.stack_calls p
  | _=>simp [machine,stackCalls]
theorem encoded (v:ℕ) (b:Fin d→ℕ) (hb:∀i,0<b i) (tail:List Bool):
    Ticks (TM2.step machine) (RawHeader.costFrom (fields v b) 0+v+6)
      (cfg (some .next) none (PivotParameterOrder.keyRecord (SampleParameterOrder.key (v,b))++tail) (fun _=>[]) [])
      (cfg none none tail (finalFields b) (List.replicate v true)):=by
  rw [key_header v b hb]
  let fs:=fields v b
  have h0:TM2.step machine (cfg (some .next) none (true::RawHeader.wireFrom fs 0++tail) (fun _=>[]) [])=
    some (cfg (some (.parse (RawHeader.phaseAt (d+1) 0))) none (RawHeader.wireFrom fs 0++tail) (fun _=>[]) []):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,RawHeader.owners]
    funext j;cases j with | header b=>cases b <;> rfl | _=>rfl
  obtain ⟨s,hS,hP,hF⟩:=halt_to_next (headerLayout d) Phase.parse (fun _=>.trim)
    RawHeader.machine machine (fun _=>rfl) (RawHeader.encoded_header fs tail)
    (b:=cfg (some (.parse (RawHeader.phaseAt (d+1) 0))) none (RawHeader.wireFrom fs 0++tail) (fun _=>[]) [])
    ⟨rfl,rfl,by funext j;change List.map id _=_;rw [List.map_id];rfl⟩
  have he:s=owners tail fs []:=by
    funext j
    cases j with
    | header k=>have H:=congrFun hP k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | level=>exact hF _ (by intro k e;cases e)
  rw [he] at hS
  let ts:Fin (d+1)→List Bool:=Fin.cons (List.replicate v false) (fun i:Fin d=>List.replicate (b i) false)
  have hTrim:Ticks (TM2.step machine) 1 (cfg (some .trim) none tail fs []) (cfg (some (.convert .next)) none tail ts []) :=by
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,RawHeader.owners,fs,fields,ts,List.replicate_succ]
    funext k
    cases k with
    | header k=>cases k with
      | field i=>refine Fin.cases ?_ (fun j=>?_) i <;> simp [owners,RawHeader.owners]
      | _=>rfl
    | _=>rfl
  obtain ⟨z,hZ,hZP,hZF⟩:=halt_to_next (convertLayout d) Phase.convert (fun _=>.done)
    UnaryTrueMove.machine machine (fun _=>rfl) (UnaryTrueMove.encoded (List.replicate v false) [] none)
    (b:=cfg (some (.convert .next)) none tail ts []) ⟨rfl,rfl,by
      funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl⟩
  have hz:z=owners tail (finalFields b) (List.replicate v true):=by
    funext k
    cases k with
    | level=>have H:=congrFun hZP .out;change List.map id _=_ at H;rw [List.map_id,List.length_replicate,List.append_nil] at H;exact H
    | header k=>cases k with
      | field i=>
        refine Fin.cases ?_ (fun j=>?_) i
        · have H:=congrFun hZP .source;change List.map id _=_ at H;rw [List.map_id] at H;exact H
        · exact hZF _ (by intro k e;cases k with
            | source=>exact Fin.succ_ne_zero _ (RawHeader.Bank.field.inj (Bank.header.inj e))
            | out=>cases e)
      | _=>exact hZF _ (by intro k e;cases k <;> cases e)
  rw [hz] at hZ
  have hStop:Ticks (TM2.step machine) 1 (cfg (some .done) none tail (finalFields b) (List.replicate v true))
    (cfg none none tail (finalFields b) (List.replicate v true)):=ticks_one rfl
  have H:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h0) hS) hTrim) hZ) hStop
  simp only [List.length_replicate] at H
  convert H using 1;change RawHeader.costFrom fs 0+v+6=_;omega
end SharpSparseBases.Algorithm.Binary.SampleAttemptDecode
