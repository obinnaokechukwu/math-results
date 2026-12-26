module
public import SharpSparseBases.AlgorithmMachineCoeffLoopTail

/-! # Actual row-level template, result and stream framing.
Header bit is physically consumed. A true header copies the zero
template into a fresh running accumulator (restoring the template);
a false header reverses the accumulated output row. Each completed
coefficient is physically emitted into the reversed output row. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowBridge
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | core (b : CoeffLoop.Bank) | zero | temp | reverseRow | output
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | scan | takeZero | restoreZero | emit | drain | ready | finished | again | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def go (p : Phase) : Stmt := .goto fun _=>p
def running : Bank := .core (.core (.mulAdd .running))
def stream : Bank := .core .stream

def machine : Phase→Stmt
  | .scan=>.pop stream (fun _ x=>x) (.goto fun
      | some true=>.takeZero | some false=>.drain | none=>.error)
  | .takeZero=>.pop .zero (fun _ x=>x) (.branch Option.isSome
      (.push .temp (fun x=>x.getD false) (.push running (fun x=>x.getD false) (go .takeZero)))
      (go .restoreZero))
  | .restoreZero=>.pop .temp (fun _ x=>x) (.branch Option.isSome
      (.push .zero (fun x=>x.getD false) (go .restoreZero)) (go .ready))
  | .emit=>.pop running (fun _ x=>x) (.branch Option.isSome
      (.push .reverseRow (fun x=>x.getD false) (go .emit)) (go .again))
  | .drain=>.pop .reverseRow (fun _ x=>x) (.branch Option.isSome
      (.push .output (fun x=>x.getD false) (go .drain)) (go .finished))
  | .ready=>.load (fun _=>some true) .halt
  | .finished | .error=>.load (fun _=>some false) .halt
  | .again=>.load (fun _=>none) .halt

def owners (row run stream zero temp reverseRow output : List Bool) :
    ∀ b : Bank,List (Alphabet b)
  | .core b=>CoeffLoop.owners (CoeffLoad.coreOwners row run [] [] []) stream b
  | .zero=>zero | .temp=>temp | .reverseRow=>reverseRow | .output=>output

def cfg (p : Option Phase) (r : Register) (row run stream zero temp reverseRow output : List Bool) : Cfg :=
  ⟨p,r,owners row run stream zero temp reverseRow output⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide

-- Each step calculation is on literal finite-stack instructions.
set_option linter.unusedSimpArgs false in
private theorem scanTrue (row run stream zero temp rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .scan) r row run (true::stream) zero temp rev out)=
      some (cfg (some .takeZero) (some true) row run stream zero temp rev out) := by
  simp [TM2.step,TM2.stepAux,machine,RowBridge.stream,cfg,owners,CoeffLoop.owners,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i k;cases k <;> rfl)

set_option linter.unusedSimpArgs false in
private theorem scanFalse (row run stream zero temp rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .scan) r row run (false::stream) zero temp rev out)=
      some (cfg (some .drain) (some false) row run stream zero temp rev out) := by
  simp [TM2.step,TM2.stepAux,machine,RowBridge.stream,cfg,owners,CoeffLoop.owners,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i k;cases k <;> rfl)

set_option linter.unusedSimpArgs false in
private theorem takeStep (row run stream zero temp rev out : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .takeZero) r row run stream (a::zero) temp rev out)=
      some (cfg (some .takeZero) (some a) row (a::run) stream zero (a::temp) rev out) := by
  simp [TM2.step,TM2.stepAux,machine,running,cfg,owners,CoeffLoop.owners,CoeffLoad.coreOwners,go,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i b;cases b <;> first | rfl |
    (rename_i c;cases c <;> first | rfl | (rename_i d;cases d <;> first | rfl | (rename_i e;cases e <;> rfl))))

set_option linter.unusedSimpArgs false in
private theorem takeEnd (row run stream temp rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .takeZero) r row run stream [] temp rev out)=
      some (cfg (some .restoreZero) none row run stream [] temp rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem restoreStep (row run stream zero temp rev out : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .restoreZero) r row run stream zero (a::temp) rev out)=
      some (cfg (some .restoreZero) (some a) row run stream (a::zero) temp rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k
  cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem restoreEnd (row run stream zero rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .restoreZero) r row run stream zero [] rev out)=
      some (cfg (some .ready) none row run stream zero [] rev out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem emitStep (row run stream zero temp rev out : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .emit) r row (a::run) stream zero temp rev out)=
      some (cfg (some .emit) (some a) row run stream zero temp (a::rev) out) := by
  simp [TM2.step,TM2.stepAux,machine,running,cfg,owners,CoeffLoop.owners,CoeffLoad.coreOwners,go,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i b;cases b <;> first | rfl |
    (rename_i c;cases c <;> first | rfl | (rename_i d;cases d <;> first | rfl | (rename_i e;cases e <;> rfl))))

set_option linter.unusedSimpArgs false in
private theorem emitEnd (row stream zero temp rev out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .emit) r row [] stream zero temp rev out)=
      some (cfg (some .again) none row [] stream zero temp rev out) := by
  simp [TM2.step,TM2.stepAux,machine,running,cfg,owners,CoeffLoop.owners,CoeffLoad.coreOwners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem drainStep (row run stream zero temp rev out : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .drain) r row run stream zero temp (a::rev) out)=
      some (cfg (some .drain) (some a) row run stream zero temp rev (a::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k
  cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem drainEnd (row run stream zero temp out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .drain) r row run stream zero temp [] out)=
      some (cfg (some .finished) none row run stream zero temp [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

private theorem haltReady (row run stream zero temp rev out : List Bool) :
    TM2.step machine (cfg (some .ready) none row run stream zero temp rev out)=
      some (cfg none (some true) row run stream zero temp rev out) := rfl
private theorem haltAgain (row stream zero temp rev out : List Bool) :
    TM2.step machine (cfg (some .again) none row [] stream zero temp rev out)=
      some (cfg none none row [] stream zero temp rev out) := rfl
private theorem haltFinished (row run stream zero temp out : List Bool) :
    TM2.step machine (cfg (some .finished) none row run stream zero temp [] out)=
      some (cfg none (some false) row run stream zero temp [] out) := rfl

theorem takeRun (row run stream zero temp rev out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) zero.length
      (cfg (some .takeZero) r row run stream zero temp rev out)
      (cfg (some .takeZero) r' row (zero.reverse++run) stream [] (zero.reverse++temp) rev out) := by
  induction zero generalizing r run temp with
  | nil=>exact ⟨r,.nil _⟩
  | cons a zero ih=>
    obtain ⟨r',ht⟩:=ih (a::run) (a::temp) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using
      (Ticks.cons (takeStep row run stream zero temp rev out a r) ht)⟩

theorem restoreRun (row run stream zero temp rev out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) temp.length
      (cfg (some .restoreZero) r row run stream zero temp rev out)
      (cfg (some .restoreZero) r' row run stream (temp.reverse++zero) [] rev out) := by
  induction temp generalizing r zero with
  | nil=>exact ⟨r,.nil _⟩
  | cons a temp ih=>
    obtain ⟨r',ht⟩:=ih (a::zero) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using
      (Ticks.cons (restoreStep row run stream zero temp rev out a r) ht)⟩

theorem emitRun (row run stream zero temp rev out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) run.length
      (cfg (some .emit) r row run stream zero temp rev out)
      (cfg (some .emit) r' row [] stream zero temp (run.reverse++rev) out) := by
  induction run generalizing r rev with
  | nil=>exact ⟨r,.nil _⟩
  | cons a run ih=>
    obtain ⟨r',ht⟩:=ih (a::rev) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using
      (Ticks.cons (emitStep row run stream zero temp rev out a r) ht)⟩

theorem drainRun (row run stream zero temp rev out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) rev.length
      (cfg (some .drain) r row run stream zero temp rev out)
      (cfg (some .drain) r' row run stream zero temp [] (rev.reverse++out)) := by
  induction rev generalizing r out with
  | nil=>exact ⟨r,.nil _⟩
  | cons a rev ih=>
    obtain ⟨r',ht⟩:=ih (a::out) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using
      (Ticks.cons (drainStep row run stream zero temp rev out a r) ht)⟩

theorem prepare_entry (row stream zero rev out : List Bool) (r : Register) :
    Ticks (TM2.step machine) (2*zero.length+4)
      (cfg (some .scan) r row [] (true::stream) zero [] rev out)
      (cfg none (some true) row zero.reverse stream zero [] rev out) := by
  have h₁:=ticks_one (scanTrue row [] stream zero [] rev out r)
  obtain ⟨r₂,h₂⟩:=takeRun row [] stream zero [] rev out (some true)
  simp only [List.append_nil] at h₂
  have h₃:=ticks_one (takeEnd row zero.reverse stream zero.reverse rev out r₂)
  obtain ⟨r₄,h₄⟩:=restoreRun row zero.reverse stream [] zero.reverse rev out none
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at h₄
  have h₅:=ticks_one (restoreEnd row zero.reverse stream zero rev out r₄)
  have h₆:=ticks_one (haltReady row zero.reverse stream zero [] rev out)
  rw [show 2*zero.length+4=1+zero.length+1+zero.length+1+1 by omega]
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆

theorem emit_entry (row run stream zero rev out : List Bool) (r : Register) :
    Ticks (TM2.step machine) (run.length+2)
      (cfg (some .emit) r row run stream zero [] rev out)
      (cfg none none row [] stream zero [] (run.reverse++rev) out) := by
  obtain ⟨r₁,h₁⟩:=emitRun row run stream zero [] rev out r
  have h₂:=ticks_one (emitEnd row stream zero [] (run.reverse++rev) out r₁)
  have h₃:=ticks_one (haltAgain row stream zero [] (run.reverse++rev) out)
  rw [show run.length+2=run.length+1+1 by omega]
  exact ticks_join (ticks_join h₁ h₂) h₃

theorem finish_row (row stream zero rev : List Bool) (r : Register) :
    Ticks (TM2.step machine) (rev.length+3)
      (cfg (some .scan) r row [] (false::stream) zero [] rev [])
      (cfg none (some false) row [] stream zero [] [] rev.reverse) := by
  have h₁:=ticks_one (scanFalse row [] stream zero [] rev [] r)
  obtain ⟨r₂,h₂⟩:=drainRun row [] stream zero [] rev [] (some false)
  simp only [List.append_nil] at h₂
  have h₃:=ticks_one (drainEnd row [] stream zero [] rev.reverse r₂)
  have h₄:=ticks_one (haltFinished row [] stream zero [] rev.reverse)
  rw [show rev.length+3=1+rev.length+1+1 by omega]
  exact ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄

end SharpSparseBases.Algorithm.Binary.RowBridge
