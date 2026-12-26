module
public import SharpSparseBases.AlgorithmMachineOdometer

/-! Physical unary capacity records in natural order become the
least-significant-first odometer state with zero used counts. No degree
list is accepted at the input. Original cap records are restored. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.OdometerInit
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | caps | saved | temp | out deriving DecidableEq, Repr, Fintype
inductive Phase | next | count | emit | restore | done | error deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def get (b : Bank) (s : Stmt) : Stmt := .pop b (fun _ x=>x) s
def put (b : Bank) (x : Bool) (s : Stmt) : Stmt := .push b (fun _=>x) s
def putReg (b : Bank) (s : Stmt) : Stmt := .push b (fun r=>r.getD false) s
def branchBit (s t : Stmt) : Stmt := .branch (fun r=>r.getD false) s t
def present (s : Stmt) : Stmt := .branch Option.isSome s (go .error)
def machine : Phase→Stmt
  | .next=>get .caps (present (putReg .saved (branchBit (put .temp true (go .count)) (go .restore))))
  | .count=>get .caps (present (putReg .saved (branchBit (put .temp true (go .count))
      (put .temp false (put .temp false (go .emit))))))
  | .emit=>get .temp (.branch Option.isSome (putReg .out (go .emit)) (go .next))
  | .restore=>get .saved (.branch Option.isSome (putReg .caps (go .restore)) (go .done))
  | .done | .error=>.halt

def owners (caps saved temp out : List Bool) : Bank→List Bool
  | .caps=>caps | .saved=>saved | .temp=>temp | .out=>out
def cfg (p : Phase) (r : Reg) (caps saved temp out : List Bool) : Cfg := ⟨some p,r,owners caps saved temp out⟩
def capRecord (c : ℕ) : List Bool := true::(List.replicate c true++[false])
def capsWire (caps : Degree) : List Bool := caps.flatMap capRecord++[false]
def input (caps : Degree) : Cfg := cfg .next none (capsWire caps) [] [] [false]
def output (caps : Degree) : Cfg := ⟨none,none,owners (capsWire caps) [] [] (Odometer.wire (Odometer.initialDigits caps))⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem nextTrue (tail saved out : List Bool) (r : Reg) :
    TM2.step machine (cfg .next r (true::tail) saved [] out)=some (cfg .count (some true) tail (true::saved) [true] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,putReg,go,present,branchBit,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem nextFalse (tail saved out : List Bool) (r : Reg) :
    TM2.step machine (cfg .next r (false::tail) saved [] out)=some (cfg .restore (some false) tail (false::saved) [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,putReg,go,present,branchBit,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem countTrue (tail saved temp out : List Bool) (r : Reg) :
    TM2.step machine (cfg .count r (true::tail) saved temp out)=some (cfg .count (some true) tail (true::saved) (true::temp) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,putReg,go,present,branchBit,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem countFalse (tail saved temp out : List Bool) (r : Reg) :
    TM2.step machine (cfg .count r (false::tail) saved temp out)=some (cfg .emit (some false) tail (false::saved) (false::false::temp) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,putReg,go,present,branchBit,Function.update]
  funext k;cases k <;> rfl

private theorem countOnes (n : ℕ) (tail saved temp out : List Bool) (r : Reg) :
    ∃ r',Ticks (TM2.step machine) n (cfg .count r (List.replicate n true++tail) saved temp out)
      (cfg .count r' tail (List.replicate n true++saved) (List.replicate n true++temp) out) := by
  induction n generalizing saved temp r with
  | zero=>exact ⟨r,by simpa using Ticks.nil (cfg .count r tail saved temp out)⟩
  | succ n ih=>
    obtain ⟨r',hr⟩:=ih (true::saved) (true::temp) (some true)
    have ht:=Ticks.cons (countTrue (List.replicate n true++tail) saved temp out r) hr
    have he (s : List Bool) : List.replicate n true++true::s=List.replicate (n+1) true++s := by
      rw [List.replicate_succ',List.append_assoc];rfl
    rw [he saved,he temp] at ht
    exact ⟨r',by simpa [List.replicate_succ] using ht⟩

set_option linter.unusedSimpArgs false in
private theorem emitStep (x : Bool) (caps saved temp out : List Bool) (r : Reg) :
    TM2.step machine (cfg .emit r caps saved (x::temp) out)=some (cfg .emit (some x) caps saved temp (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,putReg,go,Function.update]
  funext k;cases k <;> rfl

private theorem emitRun (caps saved temp out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (temp.length+1) (cfg .emit r caps saved temp out)
      (cfg .next none caps saved [] (temp.reverse++out)) := by
  induction temp generalizing out r with
  | nil=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,putReg,go]
  | cons x xs ih=>
    have ht:=Ticks.cons (emitStep x caps saved xs out r) (ih (x::out) (some x))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

set_option linter.unusedSimpArgs false in
private theorem restoreStep (x : Bool) (caps saved out : List Bool) (r : Reg) :
    TM2.step machine (cfg .restore r caps (x::saved) [] out)=some (cfg .restore (some x) (x::caps) saved [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,putReg,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreRun (caps saved out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (saved.length+2) (cfg .restore r caps saved [] out)
      ⟨none,none,owners (saved.reverse++caps) [] [] out⟩ := by
  induction saved generalizing caps r with
  | nil=>
    have h : TM2.step machine (cfg .restore r caps [] [] out)=some (cfg .done none caps [] [] out) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,go]
    have h' : TM2.step machine (cfg .done none caps [] [] out)=some ⟨none,none,owners caps [] [] out⟩ := rfl
    exact .cons h (.cons h' (.nil _))
  | cons x xs ih=>
    have ht:=Ticks.cons (restoreStep x caps xs out r) (ih (x::caps) (some x))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem one_cap (c : ℕ) (tail saved out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*c+6) (cfg .next r (capRecord c++tail) saved [] out)
      (cfg .next none tail ((capRecord c).reverse++saved) [] (Odometer.digitWire (c,0)++out)) := by
  let a:=List.replicate c true
  have h₁:=ticks_one (nextTrue (a++false::tail) saved out r)
  obtain ⟨r',h₂⟩:=countOnes c (false::tail) (true::saved) [true] out (some true)
  have h₃:=ticks_one (countFalse tail (a++true::saved) (a++[true]) out r')
  have h₄:=emitRun tail (false::(a++true::saved)) (false::false::(a++[true])) out (some false)
  have ht:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄
  simpa [a,capRecord,Odometer.digitWire,List.reverse_cons,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.two_mul] using ht

def initEmit (caps : Degree) (out : List Bool) : List Bool :=
  (caps.reverse.map (fun c=>(c,0))).flatMap Odometer.digitWire++out

theorem scan_caps (caps : Degree) (saved out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (2*caps.sum+6*caps.length+(capsWire caps).length+saved.length+3)
      (cfg .next r (capsWire caps) saved [] out)
      ⟨none,none,owners (saved.reverse++capsWire caps) [] [] (initEmit caps out)⟩ := by
  induction caps generalizing saved out r with
  | nil=>
    have h₁:=ticks_one (nextFalse [] saved out r)
    have h₂:=restoreRun [] (false::saved) out (some false)
    simpa [capsWire,initEmit,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join h₁ h₂
  | cons c cs ih=>
    have h₁:=one_cap c (capsWire cs) saved out r
    have h₂:=ih ((capRecord c).reverse++saved) (Odometer.digitWire (c,0)++out) none
    have ht:=ticks_join h₁ h₂
    have hs : capsWire (c::cs)=capRecord c++capsWire cs := by simp [capsWire,List.append_assoc]
    rw [hs]
    simpa [initEmit,List.reverse_cons,List.reverse_append,List.map_append,List.flatMap_append,List.append_assoc,
      List.length_reverse,List.length_append,List.length_cons,List.sum_cons,Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem encoded_init (caps : Degree) :
    Ticks (TM2.step machine) (2*caps.sum+6*caps.length+(capsWire caps).length+3)
      (input caps) (output caps) := by
  simpa [input,output,initEmit,Odometer.wire,Odometer.initialDigits] using scan_caps caps [] [false] none

end SharpSparseBases.Algorithm.Binary.OdometerInit
