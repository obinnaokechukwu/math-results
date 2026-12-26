module
public import SharpSparseBases.AlgorithmMachineRowCoverRow
public import SharpSparseBases.AlgorithmMachineGreedyMaskSource
public import SharpSparseBases.AlgorithmMachineCopyWord

/-! Actual full row selection on dense sources, same selected sample
mask and current target coverage. A real row-cover producer's output
is exactly the greedy worker's input owner. Reuse both source table
owners, unary row indices and threshold; append chosen flags physically. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyRows
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000
inductive Bank | row (b:RowCoverRow.Bank) | greedy (b:GreedyMaskStep.Bank)
  | rows | targets | copySaved | copyReverse | selectedRev | selected
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | next | copy (p:CopyWord.Phase) | row (p:RowCoverRow.Phase)
  | greedy (p:GreedyMaskStep.Phase) | emit | reverse (p:ReverseMove.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def rowLayout:Layout RowCoverRow.Alphabet Alphabet:=
  ⟨⟨Bank.row,fun _ _ h=>Bank.row.inj h⟩,fun _=>Equiv.refl Bool⟩
def greedySlot:GreedyMaskStep.Bank→Bank
  | .scan .row=>.row .out
  | b=>.greedy b
def greedyLayout:Layout GreedyMaskStep.Alphabet Alphabet:=
  ⟨⟨greedySlot,by
    intro a b h
    cases a with
    | scan a=>
      cases b with
      | scan b=>cases a <;> cases b <;> simp_all [greedySlot]
      | threshold=>cases a <;> simp_all [greedySlot]
      | saved=>cases a <;> simp_all [greedySlot]
    | threshold=>
      cases b with
      | scan b=>cases b <;> simp_all [greedySlot]
      | threshold=>rfl
      | saved=>cases h
    | saved=>
      cases b with
      | scan b=>cases b <;> simp_all [greedySlot]
      | threshold=>cases h
      | saved=>rfl⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CopyWord.Bank→Bank
  | .source=>.targets | .saved=>.copySaved | .reverseCopy=>.copyReverse | .forwardCopy=>.row .remaining
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def revSlot:ReverseMove.Bank→Bank
  | .word=>.selectedRev | .out=>.selected
def revLayout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨revSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def rowIndex:Bank:=.row (.site (.read false .row))
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next=>.pop .rows (fun _ x=>x) (.branch Option.isSome (go (.copy (.read false))) (go (.reverse .move)))
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.row .next) (CopyWord.machine p)
  | .row p=>relocate rowLayout Phase.row (fun _=>.greedy (.scan .row)) (RowCoverRow.machine p)
  | .greedy p=>relocate greedyLayout Phase.greedy (fun _=>.emit) (GreedyMaskStep.machine p)
  | .emit=>.push .selectedRev (fun x=>x.getD false) (.push rowIndex (fun _=>false) (go .next))
  | .reverse p=>relocate revLayout Phase.reverse (fun _=>.done) (ReverseMove.machine p)
  | .done=>.halt
def owners (row:RowCoverRow.Bank→List Bool) (greedy:GreedyMaskStep.Bank→List Bool)
    (rows targets selRev sel:List Bool):∀ k:Bank,List (Alphabet k)
  | .row b=>row b | .greedy b=>greedy b
  | .rows=>rows | .targets=>targets | .selectedRev=>selRev | .selected=>sel
  | .copySaved | .copyReverse=>[]
def cfg (p:Option Phase) (r:Register) (row:RowCoverRow.Bank→List Bool) (greedy:GreedyMaskStep.Bank→List Bool)
    (rows targets selRev sel:List Bool):Cfg:=⟨p,r,owners row greedy rows targets selRev sel⟩
def rawRow (x q N:ℕ) (I marks selected:List Bool) (rem row:List Bool):RowCoverRow.Bank→List Bool:=
  RowCoverRow.owners (RowCoverSite.input x q N I marks selected).stk rem [] row
def rawGreedy (covered:List Bool) (t:ℕ):GreedyMaskStep.Bank→List Bool:=
  GreedyMaskStep.owners [] covered [] [] [] (UnaryThreshold.z t) []
def ready (x q N C R t:ℕ) (I marks selected covered selRev:List Bool) (r:Register):Cfg:=
  cfg (some .next) r (rawRow x q N I marks selected [] []) (rawGreedy covered t)
    (List.replicate R false) (List.replicate C false) selRev []
def input (R C N t:ℕ) (I marks selected:List Bool):Cfg:=
  ready 0 0 N C R t I marks selected (List.replicate C false) [] none
def output (x q N C t:ℕ) (I marks selected covered sel:List Bool):Cfg:=
  cfg none none (rawRow x q N I marks selected [] []) (rawGreedy covered t) [] (List.replicate C false) [] sel
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | row p=>rw [machine,relocate_calls];exact RowCoverRow.stack_calls p
  | greedy p=>rw [machine,relocate_calls];exact GreedyMaskStep.stack_calls p
  | reverse p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | _=>decide
end SharpSparseBases.Algorithm.Binary.GreedyRows
