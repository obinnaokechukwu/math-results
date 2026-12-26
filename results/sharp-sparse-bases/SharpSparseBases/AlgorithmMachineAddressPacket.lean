module
public import SharpSparseBases.AlgorithmMachineAddressSpec

/-! Physical encoder of one actual accepted term's prepared packet.
The unary skip/width and coefficient word are consumed. Every marker
and literal bit is explicitly pushed, then the reversed packet is
transferred into the real output owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressPacket
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | skip | width | word | rev | out deriving DecidableEq, Repr, Fintype
inductive Phase | start | skip | width | word | emit | done
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def get (k : Bank) (p : Stmt) : Stmt := .pop k (fun _ x=>x) p
def put (b : Bool) (p : Stmt) : Stmt := .push .rev (fun _=>b) p
def machine : Phase → Stmt
  | .start => put true (go .skip)
  | .skip => get .skip (.branch Option.isSome (put true (go .skip)) (put false (go .width)))
  | .width => get .width (.branch Option.isSome (put true (go .width)) (put false (go .word)))
  | .word => get .word (.branch Option.isSome
      (put true (.push .rev (fun r=>r.getD false) (go .word))) (put false (go .emit)))
  | .emit => get .rev (.branch Option.isSome (.push .out (fun r=>r.getD false) (go .emit)) (go .done))
  | .done => .halt

def owners (s w word rev out : List Bool) : Bank → List Bool
  | .skip=>s | .width=>w | .word=>word | .rev=>rev | .out=>out

def cfg (p : Phase) (r : Reg) (s w word rev out : List Bool) : Cfg :=
  ⟨some p,r,owners s w word rev out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem startStep (s w word out : List Bool) (r : Reg) :
    TM2.step machine (cfg .start r s w word [] out)=
      some (cfg .skip r s w word [true] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem skipStep (x : Bool) (s w word rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .skip r (x::s) w word rev out)=
      some (cfg .skip (some x) s w word (true::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem skipRun (s w word rev out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) s.length (cfg .skip r s w word rev out)
      (cfg .skip z [] w word (List.replicate s.length true++rev) out) := by
  induction s generalizing r rev with
  | nil=>exact ⟨r,by simp; exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (true::rev) (some x)
    refine ⟨z,?_⟩
    have ht:=Ticks.cons (skipStep x xs w word rev out r) hz
    rw [List.length_cons,List.replicate_succ',List.append_assoc]
    exact ht

set_option linter.unusedSimpArgs false in
private theorem skipEnd (w word rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .skip r [] w word rev out)=
      some (cfg .width none [] w word (false::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem widthStep (x : Bool) (w word rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .width r [] (x::w) word rev out)=
      some (cfg .width (some x) [] w word (true::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem widthRun (w word rev out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) w.length (cfg .width r [] w word rev out)
      (cfg .width z [] [] word (List.replicate w.length true++rev) out) := by
  induction w generalizing r rev with
  | nil=>exact ⟨r,by simp; exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (true::rev) (some x)
    refine ⟨z,?_⟩
    have ht:=Ticks.cons (widthStep x xs word rev out r) hz
    rw [List.length_cons,List.replicate_succ',List.append_assoc]
    exact ht

set_option linter.unusedSimpArgs false in
private theorem widthEnd (word rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .width r [] [] word rev out)=
      some (cfg .word none [] [] word (false::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem wordStep (x : Bool) (word rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .word r [] [] (x::word) rev out)=
      some (cfg .word (some x) [] [] word (x::true::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem wordEnd (rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .word r [] [] [] rev out)=
      some (cfg .emit none [] [] [] (false::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem wordRun (word rev out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (word.length+1) (cfg .word r [] [] word rev out)
      (cfg .emit none [] [] [] ((CoeffLoad.bitField word).reverse++rev) out) := by
  induction word generalizing rev r with
  | nil=> exact ticks_one (wordEnd rev out r)
  | cons x xs ih=>
    simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Ticks.cons (wordStep x xs rev out r) (ih (x::true::rev) (some x))

set_option linter.unusedSimpArgs false in
private theorem emitStep (x : Bool) (rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .emit r [] [] [] (x::rev) out)=
      some (cfg .emit (some x) [] [] [] rev (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem emitRun (rev out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) rev.length (cfg .emit r [] [] [] rev out)
      (cfg .emit z [] [] [] [] (rev.reverse++out)) := by
  induction rev generalizing out r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::out) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (emitStep x xs out r) hz⟩

theorem bitField_length (word : List Bool) : (CoeffLoad.bitField word).length=2*word.length+1 := by
  induction word with
  | nil=>rfl
  | cons x xs ih=> simp [CoeffLoad.bitField,ih]; omega

theorem encoded_packet (s w : ℕ) (word out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) (2*s+2*w+3*word.length+9)
      (cfg .start r (List.replicate s false) (List.replicate w false) word [] out)
      (cfg .done z [] [] [] [] (CoeffLoad.packet s w word++out)) := by
  have h₁:=ticks_one (startStep (List.replicate s false) (List.replicate w false) word out r)
  obtain ⟨v₂,h₂⟩:=skipRun (List.replicate s false) (List.replicate w false) word [true] out r
  simp only [List.length_replicate] at h₂
  have h₃:=ticks_one (skipEnd (List.replicate w false) word (List.replicate s true++[true]) out v₂)
  obtain ⟨v₄,h₄⟩:=widthRun (List.replicate w false) word (false::(List.replicate s true++[true])) out none
  simp only [List.length_replicate] at h₄
  have h₅:=ticks_one (widthEnd word
    (List.replicate w true++false::(List.replicate s true++[true])) out v₄)
  have h₆:=wordRun word (false::(List.replicate w true++false::(List.replicate s true++[true]))) out none
  have he : (CoeffLoad.packet s w word).reverse =
    (CoeffLoad.bitField word).reverse++false::(List.replicate w true++false::(List.replicate s true++[true])) := by
    simp [CoeffLoad.packet,CoeffLoad.unaryField,List.reverse_append,List.reverse_cons,List.append_assoc]
  rw [←he] at h₆
  obtain ⟨v₇,h₇⟩:=emitRun (CoeffLoad.packet s w word).reverse out none
  simp only [List.reverse_reverse,List.length_reverse] at h₇
  have h₈ : TM2.step machine (cfg .emit v₇ [] [] [] [] (CoeffLoad.packet s w word++out))=
      some (cfg .done none [] [] [] [] (CoeffLoad.packet s w word++out)) := by
        simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go]
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join
    (ticks_join h₁ h₂) h₃) h₄) h₅) h₆) h₇) (ticks_one h₈)
  refine ⟨none,?_⟩
  have hl : (CoeffLoad.packet s w word).length=s+w+2*word.length+4 := by
    simp [CoeffLoad.packet,CoeffLoad.unaryField,bitField_length];omega
  rw [hl] at ht
  convert ht using 1; omega

end SharpSparseBases.Algorithm.Binary.AddressPacket
