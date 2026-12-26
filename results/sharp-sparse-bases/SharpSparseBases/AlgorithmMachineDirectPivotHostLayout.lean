module
public import SharpSparseBases.AlgorithmMachineDirectRequestBound
public import SharpSparseBases.AlgorithmMachinePivotDirectTwoTape
public import SharpSparseBases.AlgorithmMachinePivotRawParams
public import SharpSparseBases.AlgorithmMachineRawSeedWords
public import SharpSparseBases.AlgorithmMachineAuxiliaryCostWire
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectPivotHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
open PivotRawAttemptRoute (Raw)
inductive Bank
 | token (k:PivotTokenFields.Bank 3)
 | request (k:DirectTableCell.Bank)
 | params (k:PivotRawParams.Bank 0)
 | weights (k:AuxiliaryCostWire.Bank 2)
 | cycle (k:PivotAttemptCycle.Bank 0)
 | width | saved | reversed | forward
 deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Store:=Bank→List Bool
def source (i:Fin 3):Bank:=.token (.field i .input)
def count (i:Fin 3):Bank:=.token (.field i .mask)
def cap (i:Fin 3):Bank:=.token (.field i .radix)
def table:Bank:=.request DirectTableCell.table
def raw (j:Raw 2):Bank:=.cycle (.static j)
def queue:Bank:=raw .tail
def stream:Bank:=.cycle (PivotAttemptCycle.streamKey 0)
def cycleSlot:PivotAttemptCycle.Bank 0→Bank
 | .static (.axis i)=>count i.castSucc
 | .static (.cap i)=>cap i.castSucc
 | .static .count=>count 2
 | j=>.cycle j
def cycleBack:Bank→PivotAttemptCycle.Bank 0
 | .token (.field i .mask)=>if h:i.val<2 then .static (.axis ⟨i.val,h⟩) else .static .count
 | .token (.field i .radix)=>if h:i.val<2 then .static (.cap ⟨i.val,h⟩) else .static .empty
 | .cycle j=>j
 | _=>.static .empty
theorem cycle_inj:Function.Injective cycleSlot:=by
 apply Function.LeftInverse.injective (g:=cycleBack)
 intro k
 cases k with
 | static j=>cases j <;> first | rfl | (rename_i i;fin_cases i <;> rfl)
 | _=>rfl
def cycleLayout:Layout (@PivotAttemptCycle.Alphabet 0) Alphabet:=⟨⟨cycleSlot,cycle_inj⟩,fun _=>Equiv.refl Bool⟩
def requestSlot:DirectTableCell.Bank→Bank
 | .cell (.field .rows)=>count 0
 | .cell .out=>raw .incidence
 | k=>.request k
def requestBack:Bank→DirectTableCell.Bank
 | .token (.field _ .mask)=>.cell (.field .rows)
 | .cycle (.static .incidence)=>.cell .out
 | .request k=>k
 | _=>.saved
theorem request_inj:Function.Injective requestSlot:=by
 apply Function.LeftInverse.injective (g:=requestBack)
 intro k;cases k with
 | cell j=>cases j with
   | field j=>cases j <;> rfl
   | _=>rfl
 | _=>rfl
def requestLayout:Layout DirectTableCell.Alphabet Alphabet:=⟨⟨requestSlot,request_inj⟩,fun _=>Equiv.refl Bool⟩
def paramsSlot:PivotRawParams.Bank 0→Bank
 | .radix i=>cap i.castSucc
 | .loop (.emit .out)=>stream
 | k=>.params k
def paramsBack:Bank→PivotRawParams.Bank 0
 | .token (.field i .radix)=>if h:i.val<2 then .radix ⟨i.val,h⟩ else .work
 | .cycle (.decode (.header .stream))=>.loop (.emit .out)
 | .params j=>j
 | _=>.work
theorem params_inj:Function.Injective paramsSlot:=by
 apply Function.LeftInverse.injective (g:=paramsBack)
 intro j;cases j with
 | radix i=>fin_cases i <;> rfl
 | loop k=>cases k with
   | emit k=>cases k <;> rfl
   | _=>rfl
 | _=>rfl
def paramsLayout:Layout (PivotRawParams.Alphabet 0) Alphabet:=⟨⟨paramsSlot,params_inj⟩,fun _=>Equiv.refl Bool⟩
def weightsSlot:AuxiliaryCostWire.Bank 2→Bank
 | .axis i=>count i.castSucc | .unit=>raw .unit | .weight=>raw .weight | .out=>raw .weights
 | k=>.weights k
def weightsBack:Bank→AuxiliaryCostWire.Bank 2
 | .token (.field i .mask)=>if h:i.val<2 then .axis ⟨i.val,h⟩ else .out
 | .cycle (.static .unit)=>.unit | .cycle (.static .weight)=>.weight | .cycle (.static .weights)=>.out
 | .weights k=>k
 | _=>.out
theorem weights_inj:Function.Injective weightsSlot:=by
 apply Function.LeftInverse.injective (g:=weightsBack)
 intro j;cases j with
 | axis i=>fin_cases i <;> rfl
 | _=>rfl
def weightsLayout:Layout (AuxiliaryCostWire.Alphabet 2) Alphabet:=⟨⟨weightsSlot,weights_inj⟩,fun _=>Equiv.refl Bool⟩
def seedSlot:InitialMaskField.Bank→Bank
 | .input=>.width | .saved=>.saved | .mask=>raw .zero | .radix=>raw .unit
def seedLayout:Layout InitialMaskField.Alphabet Alphabet:=
 ⟨⟨seedSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def tokenLayout:Layout (@PivotTokenFields.Alphabet 3) Alphabet:=
 ⟨⟨Bank.token,fun _ _ h=>Bank.token.inj h⟩,fun _=>Equiv.refl Bool⟩
inductive Copy | target | residual | weight | oneRev deriving DecidableEq,Repr,Fintype
def copySlot (c:Copy):CopyWord.Bank→Bank
 | .source=>match c with | .target=>source 2 | .residual=>count 2 | _=>raw .unit
 | .saved=>.saved
 | .forwardCopy=>match c with | .target=>.request DirectTableCell.target | .residual=>raw .residual | .weight=>raw .weight | .oneRev=>.forward
 | .reverseCopy=>if c=.oneRev then raw .oneRev else .reversed
def copyLayout (c:Copy):Layout CopyWord.Alphabet Alphabet:=
 ⟨⟨copySlot c,by intro a b h;cases c <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def keep:Bank→Bool
 | .token (.field _ .input)=>true
 | .request (.row (.packet .source))=>true
 | .width=>true
 | .cycle (.static .tail)=>true
 | _=>false
abbrev DrainCount:=Fintype.card (FiniteDrain.Scratch keep)
inductive Phase (D:ℕ) | tokens (p:PivotTokenFields.Phase 3) | copy (c:Copy) (p:CopyWord.Phase)
 | seed (p:RawSeedWords.Phase) | weights (p:AuxiliaryCostWire.Phase 2)
 | markers | request (p:DirectRequestLoop.Phase) | params (p:PivotRawParams.Phase 0)
 | cycle (p:PivotAttemptCycle.Control 0) | drain (p:FiniteDrain.Phase D) | done
abbrev Control:=Phase DrainCount
abbrev Cfg:=TM2.Cfg Alphabet Control Register
abbrev Stmt:=TM2.Stmt Alphabet Control Register
def cfg (p:Option Control) (v:Register) (s:Store):Cfg:=⟨p,v,s⟩
def afterCopy:Copy→Control
 | .target=>.copy .residual (.read false)
 | .residual=>.seed (.field (.read true))
 | .weight=>.copy .oneRev (.read true)
 | .oneRev=>.weights (AuxiliaryCostWire.phaseAt 2 2)
noncomputable def machine:Control→Stmt
 | .tokens p=>relocate tokenLayout Phase.tokens (fun _=>.copy .target (.read false)) (PivotTokenFields.machine (fun _=>true) p)
 | .copy c p=>relocate (copyLayout c) (Phase.copy c) (fun _=>afterCopy c) (CopyWord.machine p)
 | .seed p=>relocate seedLayout Phase.seed (fun _=>.copy .weight (.read false)) (RawSeedWords.machine p)
 | .weights p=>relocate weightsLayout Phase.weights (fun _=>.markers) (AuxiliaryCostWire.machine p)
 | .markers=>.push (raw .incidence) (fun _=>false) (.push (raw .tail) (fun _=>false)
     (.push (raw .sentinel) (fun _=>false) (.goto fun _=>.request .nextTarget)))
 | .request p=>relocate requestLayout Phase.request (fun _=>.params (.copy (LocalRouteCopy.firstPhase 2))) (DirectRequestLoop.machine p)
 | .params p=>relocate paramsLayout Phase.params (fun _=>.cycle .next) (PivotRawParams.machine p)
 | .cycle p=>relocate cycleLayout Phase.cycle (fun _=>.drain (FiniteDrain.start DrainCount)) (PivotAttemptCycle.machine p)
 | .drain p=>relocate ⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩ Phase.drain (fun _=>.done) (FiniteDrain.machine (FiniteDrain.scratchSlots keep) p)
 | .done=>.load (fun _=>none) .halt
def dimensions (R N r:ℕ):Fin 3→List Bool:=fun i=>List.replicate (![R,N,r] i) false
def owners (tab:List Bool) (R N r w:ℕ) (out:List Bool):Store
 | .token (.field i .input)=>dimensions R N r i
 | .request (.row (.packet .source))=>tab
 | .width=>List.replicate w false
 | .cycle (.static .tail)=>out
 | _=>[]
def input (tab:List Bool) (R N r w:ℕ):Cfg:=cfg (some (.tokens (PivotTokenFields.phaseAt 3 0))) none (owners tab R N r w [])
def output (tab:List Bool) (R N r w:ℕ) (out:List Bool):Cfg:=cfg none none (owners tab R N r w out)
theorem stack_calls (p:Control):stackCalls (machine p)≤4:=by
 cases p with
 | tokens p=>rw [machine,relocate_calls];exact PivotTokenFields.stack_calls _ p
 | copy c p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
 | seed p=>rw [machine,relocate_calls];cases p with
   | field q=>rw [RawSeedWords.machine,relocate_calls];exact InitialMaskField.stack_calls _ q
   | _=>decide
 | weights p=>rw [machine,relocate_calls];exact (AuxiliaryCostWire.stack_calls p).trans (by decide)
 | markers=>decide
 | request p=>rw [machine,relocate_calls];exact DirectRequestLoop.stack_calls p
 | params p=>rw [machine,relocate_calls];exact (PivotRawParams.stack_calls p).trans (by decide)
 | cycle p=>rw [machine,relocate_calls];exact PivotAttemptCycle.stack_calls p
 | drain p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by decide)
 | done=>decide
end SharpSparseBases.Algorithm.Binary.DirectPivotHost
