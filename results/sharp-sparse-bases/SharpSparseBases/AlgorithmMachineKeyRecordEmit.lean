module
public import SharpSparseBases.AlgorithmMachineCompactRecord
public import SharpSparseBases.AlgorithmMachineAddressPacket

/-! Serialize one actual completed canonical degree into a reversed
compact key-record aggregate. The degree is reversed physically, then
all field markers and bits are pushed in forward record order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.KeyRecordEmit
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
inductive Bank | degree | work | keys deriving DecidableEq, Repr, Fintype
inductive Phase | reverse | start | field | done deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .reverse=>.pop .degree (fun _ x=>x) (.branch Option.isSome (.push .work (fun x=>x.getD false) (go .reverse)) (go .start))
  | .start=>.push .keys (fun _=>true) (go .field)
  | .field=>.pop .work (fun _ x=>x) (.branch Option.isSome
      (.push .keys (fun _=>true) (.push .keys (fun x=>x.getD false) (go .field)))
      (.push .keys (fun _=>false) (.push .keys (fun _=>false) (go .done))))
  | .done=>.halt
def owners (degree work keys : List Bool) : Bank→List Bool
  | .degree=>degree | .work=>work | .keys=>keys
def cfg (p : Phase) (r : Reg) (degree work keys : List Bool) : Cfg := ⟨some p,r,owners degree work keys⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem reverseStep (x : Bool) (degree work keys : List Bool) (r : Reg) :
    TM2.step machine (cfg .reverse r (x::degree) work keys)=
      some (cfg .reverse (some x) degree (x::work) keys) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

private theorem reverseRun (degree work keys : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) degree.length (cfg .reverse r degree work keys)
      (cfg .reverse z [] (degree.reverse++work) keys) := by
  induction degree generalizing work r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::work) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (reverseStep x xs work keys r) hz⟩

set_option linter.unusedSimpArgs false in
private theorem fieldStep (x : Bool) (work keys : List Bool) (r : Reg) :
    TM2.step machine (cfg .field r [] (x::work) keys)=some (cfg .field (some x) [] work (x::true::keys)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem fieldEnd (keys : List Bool) (r : Reg) :
    TM2.step machine (cfg .field r [] [] keys)=some (cfg .done none [] [] (false::false::keys)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

theorem field_run (word keys : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (word.length+1) (cfg .field r [] word keys)
      (cfg .done none [] [] (false::((CoeffLoad.bitField word).reverse++keys))) := by
  induction word generalizing keys r with
  | nil=>exact ticks_one (fieldEnd keys r)
  | cons x xs ih=>
    simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc] using
      Ticks.cons (fieldStep x xs keys r) (ih (x::true::keys) (some x))

theorem encoded_key_record (degree keys : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*degree.length+4) (cfg .reverse r degree [] keys)
      ⟨none,none,owners [] [] ((CompactRecord.record degree []).reverse++keys)⟩ := by
  obtain ⟨z,h₁⟩:=reverseRun degree [] keys r
  simp only [List.append_nil] at h₁
  have h₂ : TM2.step machine (cfg .reverse z [] degree.reverse keys)=
      some (cfg .start none [] degree.reverse keys):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
  have h₃ : TM2.step machine (cfg .start none [] degree.reverse keys)=
      some (cfg .field none [] degree.reverse (true::keys)):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
    funext k;cases k <;> rfl
  have h₄:=field_run degree.reverse (true::keys) none
  have he : false::((CoeffLoad.bitField degree.reverse).reverse++true::keys)=
      (CompactRecord.record degree []).reverse++keys := by
    simp [CompactRecord.record,CoeffLoad.bitField,List.reverse_cons,List.reverse_append,List.append_assoc]
  rw [he] at h₄
  have h₅ : TM2.step machine (cfg .done none [] [] ((CompactRecord.record degree []).reverse++keys))=
      some ⟨none,none,owners [] [] ((CompactRecord.record degree []).reverse++keys)⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) (ticks_one h₃)) h₄) (ticks_one h₅)
  simp only [List.length_reverse] at ht
  convert ht using 1;omega

end SharpSparseBases.Algorithm.Binary.KeyRecordEmit
