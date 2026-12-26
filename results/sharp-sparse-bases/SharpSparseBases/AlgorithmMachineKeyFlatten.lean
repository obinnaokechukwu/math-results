module
public import SharpSparseBases.AlgorithmMachineAddressPair
public import SharpSparseBases.AlgorithmMachineAddressSpec

/-! Actual compact marked degree flattening. Coordinate and bit markers
are consumed, each literal exponent bit is pushed to reverse output,
and the single raw record marker is charged. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.KeyFlatten
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
inductive Bank | word | rev deriving DecidableEq, Repr, Fintype
inductive Phase | start | outer | marker | bit | done | error deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def get (p : Stmt) : Stmt := .pop .word (fun _ x=>x) p
def machine : Phase→Stmt
  | .start=>.push .rev (fun _=>true) (go .outer)
  | .outer=>get (.goto fun | some true=>.marker | some false=>.done | none=>.error)
  | .marker=>get (.goto fun | some true=>.bit | some false=>.outer | none=>.error)
  | .bit=>get (.branch Option.isSome (.push .rev (fun x=>x.getD false) (go .marker)) (go .error))
  | .done | .error=>.halt
def owners (word rev : List Bool) : Bank→List Bool
  | .word=>word | .rev=>rev
def cfg (p : Phase) (r : Reg) (word rev : List Bool) : Cfg := ⟨some p,r,owners word rev⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem outerStep (x : Bool) (tail rev : List Bool) (r : Reg) :
    TM2.step machine (cfg .outer r (x::tail) rev)=
      some (cfg (if x then .marker else .done) (some x) tail rev) := by
  cases x <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem markerStep (x : Bool) (tail rev : List Bool) (r : Reg) :
    TM2.step machine (cfg .marker r (x::tail) rev)=
      some (cfg (if x then .bit else .outer) (some x) tail rev) := by
  cases x <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem bitStep (x : Bool) (tail rev : List Bool) (r : Reg) :
    TM2.step machine (cfg .bit r (x::tail) rev)=
      some (cfg .marker (some x) tail (x::rev)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go,Function.update]
  funext k;cases k <;> rfl

theorem field_run (word tail rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*word.length+1)
      (cfg .marker r (CoeffLoad.bitField word++tail) rev)
      (cfg .outer (some false) tail (word.reverse++rev)) := by
  induction word generalizing rev r with
  | nil=>exact ticks_one (markerStep false tail rev r)
  | cons x xs ih=>
    have h₁:=ticks_one (markerStep true (x::(CoeffLoad.bitField xs++tail)) rev r)
    have h₂:=ticks_one (bitStep x (CoeffLoad.bitField xs++tail) rev (some true))
    have h₃:=ih (x::rev) (some x)
    simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc,Nat.mul_succ,
      show 1+1+(2*xs.length+1)=2*xs.length+2+1 by omega] using ticks_join (ticks_join h₁ h₂) h₃

theorem degree_run (b : ℕ) (q : Degree) (rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) ((2*b+2)*q.length+1)
      (cfg .outer r (AddressPair.degreeSingle b q) rev)
      (cfg .done (some false) [] ((AddressScan.encodeDegree b q).reverse++rev)) := by
  induction q generalizing rev r with
  | nil=>exact ticks_one (outerStep false [] rev r)
  | cons x xs ih=>
    have h₁:=ticks_one (outerStep true (CoeffLoad.bitField (bits b x)++AddressPair.degreeSingle b xs) rev r)
    have h₂:=field_run (bits b x) (AddressPair.degreeSingle b xs) rev (some true)
    have h₃:=ih ((bits b x).reverse++rev) (some false)
    have ht:=ticks_join (ticks_join h₁ h₂) h₃
    simpa [AddressPair.degreeSingle,AddressScan.encodeDegree,bits_length,List.reverse_append,
      List.append_assoc,Nat.mul_succ,
      show 1+(2*b+1)+((2*b+2)*xs.length+1)=(2*b+2)*xs.length+(2*b+2)+1 by omega] using ht

theorem flatten_record (b : ℕ) (q : Degree) (rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) ((2*b+2)*q.length+3)
      (cfg .start r (AddressPair.degreeSingle b q) rev)
      ⟨none,some false,owners [] ((true::AddressScan.encodeDegree b q).reverse++rev)⟩ := by
  have h₁ : TM2.step machine (cfg .start r (AddressPair.degreeSingle b q) rev)=
    some (cfg .outer r (AddressPair.degreeSingle b q) (true::rev)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
    funext k;cases k <;> rfl
  have h₂:=degree_run b q (true::rev) r
  have h₃ : TM2.step machine (cfg .done (some false) [] ((AddressScan.encodeDegree b q).reverse++true::rev))=
    some ⟨none,some false,owners [] ((AddressScan.encodeDegree b q).reverse++true::rev)⟩ := rfl
  have ht:=ticks_join (ticks_join (ticks_one h₁) h₂) (ticks_one h₃)
  simpa [List.reverse_cons,List.append_assoc,show 1+((2*b+2)*q.length+1)+1=(2*b+2)*q.length+3 by omega] using ht

end SharpSparseBases.Algorithm.Binary.KeyFlatten
