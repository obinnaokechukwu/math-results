module
public import SharpSparseBases.AlgorithmMachineCoeffLoad
public import SharpSparseBases.AlgorithmMachineAddressPacket

/-! Physical prepend of one canonical coordinate (outer marker and
marked bit field) to a degree suffix. Input binary word is spent. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoordinateEmit
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | word | rev | degree deriving DecidableEq, Repr, Fintype
inductive Phase | start | field | emit | done deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .start=>.push .rev (fun _=>true) (go .field)
  | .field=>.pop .word (fun _ x=>x) (.branch Option.isSome
      (.push .rev (fun _=>true) (.push .rev (fun x=>x.getD false) (go .field)))
      (.push .rev (fun _=>false) (go .emit)))
  | .emit=>.pop .rev (fun _ x=>x) (.branch Option.isSome (.push .degree (fun x=>x.getD false) (go .emit)) (go .done))
  | .done=>.halt
def owners (word rev degree : List Bool) : Bank→List Bool
  | .word=>word | .rev=>rev | .degree=>degree
def cfg (p : Phase) (r : Reg) (word rev degree : List Bool) : Cfg := ⟨some p,r,owners word rev degree⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem fieldStep (x : Bool) (word rev degree : List Bool) (r : Reg) :
    TM2.step machine (cfg .field r (x::word) rev degree)=some (cfg .field (some x) word (x::true::rev) degree) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
private theorem fieldEnd (rev degree : List Bool) (r : Reg) :
    TM2.step machine (cfg .field r [] rev degree)=some (cfg .emit none [] (false::rev) degree) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
theorem field_run (word rev degree : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (word.length+1) (cfg .field r word rev degree)
      (cfg .emit none [] ((CoeffLoad.bitField word).reverse++rev) degree) := by
  induction word generalizing rev r with
  | nil=>exact ticks_one (fieldEnd rev degree r)
  | cons x xs ih=>
    simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Ticks.cons (fieldStep x xs rev degree r) (ih (x::true::rev) (some x))

set_option linter.unusedSimpArgs false in
private theorem emitStep (x : Bool) (rev degree : List Bool) (r : Reg) :
    TM2.step machine (cfg .emit r [] (x::rev) degree)=some (cfg .emit (some x) [] rev (x::degree)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
private theorem emitRun (rev degree : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) rev.length (cfg .emit r [] rev degree)
      (cfg .emit z [] [] (rev.reverse++degree)) := by
  induction rev generalizing degree r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::degree) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (emitStep x xs degree r) hz⟩

theorem encoded_coordinate (word degree : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (3*word.length+6) (cfg .start r word [] degree)
      ⟨none,none,owners [] [] (true::CoeffLoad.bitField word++degree)⟩ := by
  have h₁ : TM2.step machine (cfg .start r word [] degree)=some (cfg .field r word [true] degree) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
    funext k;cases k <;> rfl
  have h₂:=field_run word [true] degree r
  have he:(CoeffLoad.bitField word).reverse++[true]=(true::CoeffLoad.bitField word).reverse:=by simp
  rw [he] at h₂
  obtain ⟨z,h₃⟩:=emitRun (true::CoeffLoad.bitField word).reverse degree none
  simp only [List.length_reverse,List.reverse_reverse,List.length_cons,AddressPacket.bitField_length] at h₃
  have h₄ : TM2.step machine (cfg .emit z [] [] (true::CoeffLoad.bitField word++degree))=
      some (cfg .done none [] [] (true::CoeffLoad.bitField word++degree)):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
  have h₅ : TM2.step machine (cfg .done none [] [] (true::CoeffLoad.bitField word++degree))=
      some ⟨none,none,owners [] [] (true::CoeffLoad.bitField word++degree)⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h₁) h₂) h₃) (ticks_one h₄)) (ticks_one h₅)
  convert ht using 1;omega

end SharpSparseBases.Algorithm.Binary.CoordinateEmit
