module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler

/-! Paid physical fanout of an owned finite bit word. The original is
restored; the duplicate is produced either in the same or reverse order.
No Lean-level assignment of dynamic stack data. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CopyWord
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | source | saved | reverseCopy | forwardCopy
deriving DecidableEq, Repr, Fintype
inductive Phase | read (reverse:Bool) | restore (reverse:Bool) | forward | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def go (q:Phase):Stmt:=.goto fun _=>q
def machine : Phase→Stmt
  | .read reverse=>.pop .source (fun _ b=>b) (.branch Option.isSome
      (.push .saved (fun b=>b.getD false) (.push .reverseCopy (fun b=>b.getD false) (go (.read reverse))))
      (go (.restore reverse)))
  | .restore reverse=>.pop .saved (fun _ b=>b) (.branch Option.isSome
      (.push .source (fun b=>b.getD false) (go (.restore reverse))) (go (if reverse then .done else .forward)))
  | .forward=>.pop .reverseCopy (fun _ b=>b) (.branch Option.isSome
      (.push .forwardCopy (fun b=>b.getD false) (go .forward)) (go .done))
  | .done=>.halt

def owners (source saved rev fw:List Bool):∀ k:Bank,List (Alphabet k)
  | .source=>source | .saved=>saved | .reverseCopy=>rev | .forwardCopy=>fw
def cfg (q:Option Phase) (r:Register) (source saved rev fw:List Bool):Cfg :=⟨q,r,owners source saved rev fw⟩

theorem stack_calls (q:Phase):stackCalls (machine q)≤3 := by
  cases q with
  | read b=>cases b <;> decide
  | restore b=>cases b <;> decide
  | forward=>decide
  | done=>decide

set_option linter.unusedSimpArgs false in
private theorem readStep (reverse x:Bool) (xs saved rev fw:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.read reverse)) r (x::xs) saved rev fw)=
      some (cfg (some (.read reverse)) (some x) xs (x::saved) (x::rev) fw) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem readEnd (reverse:Bool) (saved rev fw:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.read reverse)) r [] saved rev fw)=
      some (cfg (some (.restore reverse)) none [] saved rev fw) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem restoreStep (reverse x:Bool) (source saved rev fw:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.restore reverse)) r source (x::saved) rev fw)=
      some (cfg (some (.restore reverse)) (some x) (x::source) saved rev fw) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem restoreEnd (reverse:Bool) (source rev fw:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.restore reverse)) r source [] rev fw)=
      some (cfg (some (if reverse then .done else .forward)) none source [] rev fw) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem forwardStep (x:Bool) (source rev fw:List Bool) (r:Register) :
    TM2.step machine (cfg (some .forward) r source [] (x::rev) fw)=
      some (cfg (some .forward) (some x) source [] rev (x::fw)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem forwardEnd (source fw:List Bool) (r:Register) :
    TM2.step machine (cfg (some .forward) r source [] [] fw)=
      some (cfg (some .done) none source [] [] fw) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

private theorem haltStep (source rev fw:List Bool) :
    TM2.step machine (cfg (some .done) none source [] rev fw)=
      some (cfg none none source [] rev fw) := rfl

theorem readRun (reverse:Bool) (xs saved rev fw:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) xs.length (cfg (some (.read reverse)) r xs saved rev fw)
      (cfg (some (.read reverse)) z [] (xs.reverse++saved) (xs.reverse++rev) fw) := by
  induction xs generalizing saved rev r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::saved) (x::rev) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (readStep reverse x xs saved rev fw r) hz⟩

theorem restoreRun (reverse:Bool) (saved source rev fw:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) saved.length (cfg (some (.restore reverse)) r source saved rev fw)
      (cfg (some (.restore reverse)) z (saved.reverse++source) [] rev fw) := by
  induction saved generalizing source r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x saved ih=>
    obtain ⟨z,hz⟩:=ih (x::source) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreStep reverse x source saved rev fw r) hz⟩

theorem forwardRun (rev source fw:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) rev.length (cfg (some .forward) r source [] rev fw)
      (cfg (some .forward) z source [] [] (rev.reverse++fw)) := by
  induction rev generalizing fw r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x rev ih=>
    obtain ⟨z,hz⟩:=ih (x::fw) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (forwardStep x source rev fw r) hz⟩

theorem encoded_reverse_copy (xs:List Bool) (r:Register) :
    Ticks (TM2.step machine) (2*xs.length+3) (cfg (some (.read true)) r xs [] [] [])
      (cfg none none xs [] xs.reverse []) := by
  obtain ⟨r1,h1⟩:=readRun true xs [] [] [] r
  simp only [List.append_nil] at h1
  have h2:=ticks_one (readEnd true xs.reverse xs.reverse [] r1)
  obtain ⟨r3,h3⟩:=restoreRun true xs.reverse [] xs.reverse [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h3
  have h4:=ticks_one (restoreEnd true xs xs.reverse [] r3)
  have h5:=ticks_one (haltStep xs xs.reverse [])
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5
  rw [show 2*xs.length+3=xs.length+1+xs.length+1+1 by omega]
  exact ht

theorem encoded_forward_copy (xs:List Bool) (r:Register) :
    Ticks (TM2.step machine) (3*xs.length+4) (cfg (some (.read false)) r xs [] [] [])
      (cfg none none xs [] [] xs) := by
  obtain ⟨r1,h1⟩:=readRun false xs [] [] [] r
  simp only [List.append_nil] at h1
  have h2:=ticks_one (readEnd false xs.reverse xs.reverse [] r1)
  obtain ⟨r3,h3⟩:=restoreRun false xs.reverse [] xs.reverse [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h3
  have h4:=ticks_one (restoreEnd false xs xs.reverse [] r3)
  obtain ⟨r5,h5⟩:=forwardRun xs.reverse xs [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h5
  have h6:=ticks_one (forwardEnd xs xs r5)
  have h7:=ticks_one (haltStep xs [] xs)
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7
  rw [show 3*xs.length+4=xs.length+1+xs.length+1+xs.length+1+1 by omega]
  exact ht

end SharpSparseBases.Algorithm.Binary.CopyWord
