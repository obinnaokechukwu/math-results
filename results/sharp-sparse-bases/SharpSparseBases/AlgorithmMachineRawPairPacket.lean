module
public import SharpSparseBases.AlgorithmMachineAddressPair
public import SharpSparseBases.AlgorithmMachineAddressQueueLoad

/-! Serialize a real raw pair owner, unary width and reversed coefficient
word for the source address queue. The three physical inputs are
consumed. Literal marker fields are emitted using real pushes, then
the complete field is transferred in correct order onto output. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawPairPacket
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | raw | width | coeff | rev | out deriving DecidableEq, Repr, Fintype
inductive Field | raw | coeff deriving DecidableEq, Repr, Fintype
inductive Phase | start | field (f : Field) | width | emit | done deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def slot : Field→Bank | .raw=>.raw | .coeff=>.coeff
def nextField : Field→Phase | .raw=>.width | .coeff=>.emit
def go (p : Phase) : Stmt := .goto fun _=>p
def get (k : Bank) (p : Stmt) : Stmt := .pop k (fun _ x=>x) p
def put (b : Bool) (p : Stmt) : Stmt := .push .rev (fun _=>b) p
def machine : Phase→Stmt
  | .start=>put true (go (.field .raw))
  | .field f=>get (slot f) (.branch Option.isSome
      (put true (.push .rev (fun x=>x.getD false) (go (.field f)))) (put false (go (nextField f))))
  | .width=>get .width (.branch Option.isSome (put true (go .width)) (put false (go (.field .coeff))))
  | .emit=>get .rev (.branch Option.isSome (.push .out (fun x=>x.getD false) (go .emit)) (go .done))
  | .done=>.halt

def owners (raw w coeff rev out : List Bool) : Bank→List Bool
  | .raw=>raw | .width=>w | .coeff=>coeff | .rev=>rev | .out=>out

def cfg (p : Phase) (r : Reg) (raw w coeff rev out : List Bool) : Cfg :=
  ⟨some p,r,owners raw w coeff rev out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem startStep (raw w coeff out : List Bool) (r : Reg) :
    TM2.step machine (cfg .start r raw w coeff [] out)=
      some (cfg (.field .raw) r raw w coeff [true] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

def rawPart (f : Field) (word other : List Bool) := if f=.raw then word else other
def coeffPart (f : Field) (word other : List Bool) := if f=.coeff then word else other

set_option linter.unusedSimpArgs false in
private theorem fieldStep (f : Field) (x : Bool) (word other w rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg (.field f) r (rawPart f (x::word) other) w (coeffPart f (x::word) other) rev out)=
      some (cfg (.field f) (some x) (rawPart f word other) w (coeffPart f word other) (x::true::rev) out) := by
  cases f <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,slot,rawPart,coeffPart,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem fieldEnd (f : Field) (other w rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg (.field f) r (rawPart f [] other) w (coeffPart f [] other) rev out)=
      some (cfg (nextField f) none (rawPart f [] other) w (coeffPart f [] other) (false::rev) out) := by
  cases f <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,slot,rawPart,coeffPart,nextField,Function.update]
  all_goals funext k;cases k <;> rfl

theorem fieldRun (f : Field) (word other w rev out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (word.length+1)
      (cfg (.field f) r (rawPart f word other) w (coeffPart f word other) rev out)
      (cfg (nextField f) none (rawPart f [] other) w (coeffPart f [] other)
        ((CoeffLoad.bitField word).reverse++rev) out) := by
  induction word generalizing rev r with
  | nil=>exact ticks_one (fieldEnd f other w rev out r)
  | cons x xs ih=>
    simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Ticks.cons (fieldStep f x xs other w rev out r) (ih (x::true::rev) (some x))

set_option linter.unusedSimpArgs false in
private theorem widthStep (w coeff rev out : List Bool) (x : Bool) (r : Reg) :
    TM2.step machine (cfg .width r [] (x::w) coeff rev out)=
      some (cfg .width (some x) [] w coeff (true::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

private theorem widthRun (w coeff rev out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) w.length (cfg .width r [] w coeff rev out)
      (cfg .width z [] [] coeff (List.replicate w.length true++rev) out) := by
  induction w generalizing r rev with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (true::rev) (some x)
    refine ⟨z,?_⟩
    rw [List.length_cons,List.replicate_succ',List.append_assoc]
    exact Ticks.cons (widthStep xs coeff rev out x r) hz

set_option linter.unusedSimpArgs false in
private theorem widthEnd (coeff rev out : List Bool) (r : Reg) :
    TM2.step machine (cfg .width r [] [] coeff rev out)=
      some (cfg (.field .coeff) none [] [] coeff (false::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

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

theorem encoded_rawPacket (raw : List Bool) (w : ℕ) (coeff out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (3*raw.length+2*w+3*coeff.length+10)
      (cfg .start r raw.reverse (List.replicate w false) coeff.reverse [] out)
      ⟨none,none,owners [] [] [] [] (AddressQueueLoad.rawTerm raw w coeff++out)⟩ := by
  have h₁:=ticks_one (startStep raw.reverse (List.replicate w false) coeff.reverse out r)
  have h₂:=fieldRun .raw raw.reverse coeff.reverse (List.replicate w false) [true] out r
  simp only [rawPart,coeffPart,nextField,reduceCtorEq,ite_true,ite_false,List.length_reverse] at h₂
  obtain ⟨v₃,h₃⟩:=widthRun (List.replicate w false) coeff.reverse ((CoeffLoad.bitField raw.reverse).reverse++[true]) out none
  simp only [List.length_replicate] at h₃
  have h₄:=ticks_one (widthEnd coeff.reverse (List.replicate w true++((CoeffLoad.bitField raw.reverse).reverse++[true])) out v₃)
  have h₅:=fieldRun .coeff coeff.reverse [] [] (false::(List.replicate w true++((CoeffLoad.bitField raw.reverse).reverse++[true]))) out none
  simp only [rawPart,coeffPart,nextField,reduceCtorEq,ite_true,ite_false,List.length_reverse] at h₅
  have hr : (AddressQueueLoad.rawTerm raw w coeff).reverse =
      (CoeffLoad.bitField coeff.reverse).reverse ++
        false::(List.replicate w true++((CoeffLoad.bitField raw.reverse).reverse++[true])) := by
    simp [AddressQueueLoad.rawTerm,CoeffLoad.unaryField,List.reverse_append,List.reverse_cons,List.append_assoc]
  rw [←hr] at h₅
  obtain ⟨v₆,h₆⟩:=emitRun (AddressQueueLoad.rawTerm raw w coeff).reverse out none
  simp only [List.length_reverse,List.reverse_reverse] at h₆
  have h₇ : TM2.step machine (cfg .emit v₆ [] [] [] [] (AddressQueueLoad.rawTerm raw w coeff++out))=
      some (cfg .done none [] [] [] [] (AddressQueueLoad.rawTerm raw w coeff++out)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go]
  have h₈ : TM2.step machine (cfg .done none [] [] [] [] (AddressQueueLoad.rawTerm raw w coeff++out))=
      some ⟨none,none,owners [] [] [] [] (AddressQueueLoad.rawTerm raw w coeff++out)⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join
    (ticks_join h₁ h₂) h₃) h₄) h₅) h₆) (ticks_one h₇)) (ticks_one h₈)
  have hl : (AddressQueueLoad.rawTerm raw w coeff).length=2*raw.length+w+2*coeff.length+4:=by
    simp [AddressQueueLoad.rawTerm,CoeffLoad.unaryField,AddressPacket.bitField_length];omega
  rw [hl] at ht
  convert ht using 1
  omega

end SharpSparseBases.Algorithm.Binary.RawPairPacket
