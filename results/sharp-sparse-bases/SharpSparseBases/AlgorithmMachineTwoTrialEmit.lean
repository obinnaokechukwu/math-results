module
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineFieldEmit
public import SharpSparseBases.AlgorithmMachineTrialList

/-! Physically concatenate the two actual source box membership
masks, emit the literal framed trial and prepend it to an existing
trial queue. Both original masks are preserved by paid copying. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTrialEmit
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | row | col | work | word | rev | count | out deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (row:Bool) (p:CompactCopy.Phase) | frame (p:FieldEmit.Phase) | header | done deriving DecidableEq,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def copySlot (row:Bool):CompactCopy.Bank→Bank
  | .source=>if row then .row else .col | .work=>.work | .out=>.word
def copyLayout (row:Bool):Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot row,by
  intro a b h;cases row <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def frameSlot:FieldEmit.Bank→Bank | .word=>.word | .rev=>.rev | .count=>.count | .out=>.out
def frameLayout:Layout FieldEmit.Alphabet Alphabet:=⟨⟨frameSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def afterCopy (row:Bool):Phase:=if row then .frame .read else .copy true .take
def machine:Phase→Stmt
  | .copy row p=>relocate (copyLayout row) (Phase.copy row) (fun _=>afterCopy row) (CompactCopy.machine p)
  | .frame p=>relocate frameLayout Phase.frame (fun _=>.header) (FieldEmit.machine p)
  | .header=>.push .out (fun _=>true) (.goto fun _=>.done)
  | .done=>.halt
def owners (row col word out:List Bool):Bank→List Bool
  | .row=>row | .col=>col | .word=>word | .out=>out | _=>[]
def cfg (p:Phase) (row col word out:List Bool):Cfg:=⟨some p,none,owners row col word out⟩
def input (row col out:List Bool):Cfg:=cfg (.copy false .take) row col [] out
def output (row col out:List Bool):Cfg:=⟨none,none,owners row col [] (true::FieldParse.wire (row++col)++out)⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy row p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | frame p=>rw [machine,relocate_calls];exact FieldEmit.stack_calls p
  | _=>decide

theorem copy_run (row:Bool) (a b word tail:List Bool):
    let src:=if row then a else b
    Ticks (TM2.step machine) (2*src.length+3)
      (cfg (.copy row .take) a b word tail) (cfg (afterCopy row) a b (src++word) tail):=by
  intro src
  have h:=CompactCopy.encoded_copy src word none
  have hr:Related (copyLayout row) (Phase.copy row) (fun _=>afterCopy row)
    (CompactCopy.cfg .take none src [] word) (cfg (.copy row .take) a b word tail):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _ = _;rw [List.map_id];cases row <;> cases j <;> rfl
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next (copyLayout row) (Phase.copy row) (fun _=>afterCopy row)
    CompactCopy.machine machine (fun _=>rfl) h hr
  have hg (j:CompactCopy.Bank):u (copySlot row j)=CompactCopy.owners src [] (src++word) j:=by
    have e:=congrFun hp j;change (u (copySlot row j)).map id=_ at e;rw [List.map_id] at e;exact e
  have he:u=owners a b (src++word) tail:=by
    funext j;cases row <;> cases j <;> first
    | exact hg .source
    | exact hg .work
    | exact hg .out
    | exact huf _ (by intro k e;cases k <;> cases e)
  subst u;exact hu
theorem frame_run (a b word tail:List Bool):
    Ticks (TM2.step machine) (3*word.length+5) (cfg (.frame .read) a b word tail)
      (cfg .header a b [] (FieldParse.wire word++tail)):=by
  have h:=FieldEmit.encoded_field word tail none
  have hr:Related frameLayout Phase.frame (fun _=>.header) (FieldEmit.cfg (some .read) none word [] [] tail)
    (cfg (.frame .read) a b word tail):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _ = _;rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next frameLayout Phase.frame (fun _=>.header) FieldEmit.machine machine (fun _=>rfl) h hr
  have hg (j:FieldEmit.Bank):u (frameSlot j)=FieldEmit.owners [] [] [] (FieldParse.wire word++tail) j:=by
    have e:=congrFun hp j;change (u (frameSlot j)).map id=_ at e;rw [List.map_id] at e;exact e
  have he:u=owners a b [] (FieldParse.wire word++tail):=by
    funext j;cases j <;> first
    | exact hg .word
    | exact hg .rev
    | exact hg .count
    | exact hg .out
    | exact huf _ (by intro k e;cases k <;> cases e)
  subst u;exact hu
theorem header_run (a b tail:List Bool):
    Ticks (TM2.step machine) 2 (cfg .header a b [] tail) ⟨none,none,owners a b [] (true::tail)⟩:=by
  have h:TM2.step machine (cfg .header a b [] tail)=some (cfg .done a b [] (true::tail)):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners];funext j;cases j <;> rfl
  exact ticks_join (ticks_one h) (ticks_one rfl)
theorem encoded (a b tail:List Bool):
    Ticks (TM2.step machine) (5*(a.length+b.length)+13) (input a b tail) (output a b tail):=by
  have h1:=copy_run false a b [] tail
  have h2:=copy_run true a b b tail
  have h3:=frame_run a b (a++b) tail
  have h4:=header_run a b (FieldParse.wire (a++b)++tail)
  simp only [Bool.false_eq_true,ite_false,ite_true,List.append_nil,afterCopy] at h1 h2
  have h:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
  have he:2*b.length+3+(2*a.length+3)+(3*(a++b).length+5)+2=5*(a.length+b.length)+13:=by simp only [List.length_append];omega
  rw [he] at h
  exact h
end SharpSparseBases.Algorithm.Binary.TwoTrialEmit
