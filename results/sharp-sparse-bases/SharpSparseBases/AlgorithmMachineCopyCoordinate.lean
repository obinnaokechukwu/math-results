module
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineCoordinateEmit

/-! Physical coordinate emitter that preserves the selected source word
while prepending its marked coordinate to an existing degree word. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CopyCoordinate
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker

inductive Bank | source | copyWork | word | coordWork | degree deriving DecidableEq, Repr, Fintype
inductive Phase | copy (p : CompactCopy.Phase) | coord (p : CoordinateEmit.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def copySlot : CompactCopy.Bank→Bank | .source=>.source | .work=>.copyWork | .out=>.word
def copyLayout : Layout CompactCopy.Alphabet Alphabet :=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def coordSlot : CoordinateEmit.Bank→Bank | .word=>.word | .rev=>.coordWork | .degree=>.degree
def coordLayout : Layout CoordinateEmit.Alphabet Alphabet :=
  ⟨⟨coordSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.coord .start) (CompactCopy.machine p)
  | .coord p=>relocate coordLayout Phase.coord (fun _=>.done) (CoordinateEmit.machine p)
  | .done=>.halt
def owners (source word degree : List Bool) : Bank→List Bool
  | .source=>source | .word=>word | .degree=>degree | _=>[]
def input (source degree : List Bool) (r : Reg) : Cfg :=
  ⟨some (.copy .take),r,owners source [] degree⟩
def output (source degree : List Bool) : Cfg :=
  ⟨none,none,owners source [] (true::CoeffLoad.bitField source++degree)⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | coord p=>rw [machine,relocate_calls];exact CoordinateEmit.stack_calls p
  | done=>decide

theorem encoded_coordinate (source degree : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (5*source.length+10) (input source degree r) (output source degree) := by
  have h₁:=CompactCopy.encoded_copy source [] r
  have hr : Related copyLayout Phase.copy (fun _=>.coord .start)
      (CompactCopy.cfg .take r source [] []) (input source degree r) := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners source [] degree) (copySlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.coord .start)
    CompactCopy.machine machine (fun _=>rfl) h₁ hr
  have heq : s=owners source source degree := by
    funext k
    cases k with
    | source=>have h:=congrFun hsv CompactCopy.Bank.source;simpa [project,copyLayout,copySlot,CompactCopy.owners,owners] using h
    | copyWork=>have h:=congrFun hsv CompactCopy.Bank.work;simpa [project,copyLayout,copySlot,CompactCopy.owners,owners] using h
    | word=>have h:=congrFun hsv CompactCopy.Bank.out;simpa [project,copyLayout,copySlot,CompactCopy.owners,owners] using h
    | coordWork | degree=>apply hsf;intro k;cases k <;> decide
  subst s
  have h₂:=CoordinateEmit.encoded_coordinate source degree none
  have hr' : Related coordLayout Phase.coord (fun _=>.done) (CoordinateEmit.cfg .start none source [] degree)
      ⟨some (.coord .start),none,owners source source degree⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners source source degree) (coordSlot k)).map id=_
    rw [List.map_id];cases k <;> rfl
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next coordLayout Phase.coord (fun _=>.done)
    CoordinateEmit.machine machine (fun _=>rfl) h₂ hr'
  have heq' : t=(output source degree).stk := by
    funext k
    cases k with
    | source | copyWork=>apply htf;intro k;cases k <;> decide
    | word=>have h:=congrFun htv CoordinateEmit.Bank.word;simpa [project,coordLayout,coordSlot,CoordinateEmit.owners,output,owners] using h
    | coordWork=>have h:=congrFun htv CoordinateEmit.Bank.rev;simpa [project,coordLayout,coordSlot,CoordinateEmit.owners,output,owners] using h
    | degree=>have h:=congrFun htv CoordinateEmit.Bank.degree;simpa [project,coordLayout,coordSlot,CoordinateEmit.owners,output,owners] using h
  subst t
  have hlast : TM2.step machine ⟨some .done,none,(output source degree).stk⟩=some (output source degree):=rfl
  have hfin:=ticks_join (ticks_join hs ht) (ticks_one hlast)
  convert hfin using 1
  omega

end SharpSparseBases.Algorithm.Binary.CopyCoordinate
