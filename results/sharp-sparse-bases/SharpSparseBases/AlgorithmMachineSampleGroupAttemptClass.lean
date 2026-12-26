module
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptLayout
public import SharpSparseBases.AlgorithmMachineBooleanPatch
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
variable {d:ℕ}
def rawWords (rad:Fin (d+2)→ℕ) (b:Fin d→ℕ) (w globalN A v C r:ℕ)
    (req:List Recount.Request) (res:List Bool):Source d→List Bool
 | .axis i=>List.replicate (rad i) true
 | .radix i=>List.replicate (rad i-1) false
 | .count i=>List.replicate (b i) false
 | .level=>List.replicate v true
 | .residualCount=>List.replicate r false
 | .A=>List.replicate A true
 | .Nbits=>bits w globalN
 | .unit=>bits w 1
 | .zero | .zeroCount=>bits w 0
 | .incidence=>Recount.recountWire req
 | .residual=>res
 | .C=>List.replicate C true
def reverseRad (rad:Fin (d+2)→ℕ):Fin (d+2)→ℕ:=fun i=>rad i.rev
def classOutput (rad:Fin (d+2)→ℕ) (w v:ℕ) (req:List Recount.Request) (res:List Bool):
    SampleClassPark.Bank d→List Bool:=
  (SampleClassPark.output (reverseRad rad) w v req res (ClassDense.denseTable (reverseRad rad) res req v)).stk
def clsState (src:Source d→List Bool) (out:List Bool) (rad:Fin (d+2)→ℕ) (w v:ℕ) (req:List Recount.Request) (res:List Bool):Bank d→List Bool:=
  patch clsSlot clsBack (owners src out) (classOutput rad w v req res)
theorem class_ready (rad:Fin (d+2)→ℕ) (b:Fin d→ℕ) (w globalN A v C r:ℕ) (req:List Recount.Request) (res out:List Bool):
    ∀j,owners (rawWords rad b w globalN A v C r req res) out (clsSlot j)=
      (SampleClassPark.input (reverseRad rad) w v req res).stk j:=by
  intro j;cases j with
  | flag=>rfl
  | guard j=>cases j with
    | saved=>rfl
    | cls j=>cases j with
      | static k=>cases k <;> rfl
      | _=>rfl

theorem class_run (rad:Fin (d+2)→ℕ) (b:Fin d→ℕ) (w globalN A v C r:ℕ) (req:List Recount.Request) (res out:List Bool)
    (U:ℕ) (hpos:∀i,0<rad i) (hU:∀i,rad i≤U)
    (ha:∀q∈req,∀c∈q,∀i∈c,i<(List.ofFn (reverseRad rad)).sum) (hres:req.length=res.length)
    (hw:0<w) (hc:res.length<2^w):
    ∃ n≤SampleClassPark.price (reverseRad rad) U w v req res,
      Ticks (TM2.step (machine d)) n (input (rawWords rad b w globalN A v C r req res) out)
        ⟨some .classGuard,none,clsState (rawWords rad b w globalN A v C r req res) out rad w v req res⟩:=by
  obtain ⟨n,hn,h⟩:=SampleClassPark.encoded (reverseRad rad) (fun i=>hpos i.rev) U w v (fun i=>hU i.rev) req res ha hres hw hc
  exact ⟨n,hn,patched_run clsSlot clsBack cls_left Phase.cls (fun _=>.classGuard) (SampleClassPark.machine d) (machine d) (fun _=>rfl) _ _ _ _ _ _ n
    (class_ready rad b w globalN A v C r req res out) h⟩

theorem class_flag (src:Source d→List Bool) (out:List Bool) (rad:Fin (d+2)→ℕ) (w v:ℕ) (req:List Recount.Request) (res:List Bool):
    clsState src out rad w v req res (.classPart .flag)=[(ClassDense.denseTable (reverseRad rad) res req v).any id]:=by
  exact patch_at clsSlot clsBack cls_left _ _ SampleClassPark.Bank.flag
theorem class_dense (src:Source d→List Bool) (out:List Bool) (rad:Fin (d+2)→ℕ) (w v:ℕ) (req:List Recount.Request) (res:List Bool):
    clsState src out rad w v req res (.classPart (denseKey d))=ClassDense.denseTable (reverseRad rad) res req v:=by
  have h:=patch_at clsSlot clsBack cls_left (owners src out) (classOutput rad w v req res) (denseKey d)
  change clsState src out rad w v req res (.classPart (denseKey d))=_ at h
  rw [h]
  simp [classOutput,SampleClassPark.output,SampleClassPark.owners,SampleClassPark.parked,denseKey]
theorem cls_source (rad:Fin (d+2)→ℕ) (b:Fin d→ℕ) (w globalN A v C r:ℕ) (req:List Recount.Request) (res out:List Bool)
    (j:Source d):
    clsState (rawWords rad b w globalN A v C r req res) out rad w v req res (.source j)=rawWords rad b w globalN A v C r req res j:=by
  cases j <;> simp [clsState,patch,clsSlot,clsBack,classOutput,SampleClassPark.output,SampleClassPark.parked,SampleClassPark.owners,ClassRawQuery.input,ClassRawQuery.owners,rawWords,owners,reverseRad,ClassRawQuery.denseKey,LevelMatch.tok]

theorem class_guard_true (u:Bank d→List Bool) (h:u (.classPart .flag)=[true]):
    Ticks (TM2.step (machine d)) 1 ⟨some .classGuard,none,u⟩ ⟨some (.mult (.copy (.read false))),none,u⟩:=by
  apply ticks_one
  simp [machine,TM2.step,TM2.stepAux,h]
theorem class_guard_false (u:Bank d→List Bool) (h:u (.classPart .flag)=[false]):
    Ticks (TM2.step (machine d)) 1 ⟨some .classGuard,none,u⟩ ⟨some (clearStart d),none,u⟩:=by
  apply ticks_one
  simp [machine,TM2.step,TM2.stepAux,h]
end
end SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
