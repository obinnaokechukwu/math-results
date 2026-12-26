module
public import SharpSparseBases.AlgorithmMachineRowLoopTail

/-! # Actual factor boundary: discard old row and move new row.
The old numeric table is drained by individual pops. The produced row
is moved twice through a physical scratch owner so bit order is unchanged.
The remaining factor stream and zero template are preserved exactly. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FactorBridge
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
abbrev Bank := RowBridge.Bank
abbrev Alphabet := RowBridge.Alphabet
abbrev Register := Option Bool
inductive Phase | scan | clear | take | restore | ready | done | again | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def rowBank : Bank := .core (.core .row)
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .scan=>.pop (.core .stream) (fun _ x=>x) (.goto fun
      | some true=>.ready | some false=>.done | none=>.error)
  | .clear=>.pop rowBank (fun _ x=>x) (.branch Option.isSome (go .clear) (go .take))
  | .take=>.pop .output (fun _ x=>x) (.branch Option.isSome
      (.push .temp (fun x=>x.getD false) (go .take)) (go .restore))
  | .restore=>.pop .temp (fun _ x=>x) (.branch Option.isSome
      (.push rowBank (fun x=>x.getD false) (go .restore)) (go .again))
  | .ready=>.load (fun _=>some true) .halt
  | .done | .error=>.load (fun _=>some false) .halt
  | .again=>.load (fun _=>none) .halt

def cfg (p : Option Phase) (r : Register) (row stream zero temp out : List Bool) : Cfg :=
  ⟨p,r,RowBridge.owners row [] stream zero temp [] out⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem scanTrue (row stream zero temp out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .scan) r row (true::stream) zero temp out)=
      some (cfg (some .ready) (some true) row stream zero temp out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,RowBridge.owners,CoeffLoop.owners,go,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i b;cases b <;> rfl)

set_option linter.unusedSimpArgs false in
private theorem scanFalse (row stream zero temp out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .scan) r row (false::stream) zero temp out)=
      some (cfg (some .done) (some false) row stream zero temp out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,RowBridge.owners,CoeffLoop.owners,go,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i b;cases b <;> rfl)

set_option linter.unusedSimpArgs false in
private theorem clearStep (row stream zero temp out : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .clear) r (a::row) stream zero temp out)=
      some (cfg (some .clear) (some a) row stream zero temp out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,rowBank,go,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i b;cases b <;> first | rfl |
    (rename_i c;cases c <;> first | rfl | (rename_i d;cases d <;> first | rfl | (rename_i e;cases e <;> rfl))))

set_option linter.unusedSimpArgs false in
private theorem clearEnd (stream zero temp out : List Bool) (r : Register) :
    TM2.step machine (cfg (some .clear) r [] stream zero temp out)=
      some (cfg (some .take) none [] stream zero temp out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,rowBank,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem takeStep (stream zero temp out : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .take) r [] stream zero temp (a::out))=
      some (cfg (some .take) (some a) [] stream zero (a::temp) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,RowBridge.owners,go,Function.update]
  funext k
  cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem takeEnd (stream zero temp : List Bool) (r : Register) :
    TM2.step machine (cfg (some .take) r [] stream zero temp [])=
      some (cfg (some .restore) none [] stream zero temp []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,RowBridge.owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem restoreStep (row stream zero temp : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .restore) r row stream zero (a::temp) [])=
      some (cfg (some .restore) (some a) (a::row) stream zero temp []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,RowBridge.owners,CoeffLoop.owners,CoeffLoad.coreOwners,rowBank,go,Function.update]
  funext k
  cases k <;> first | rfl | (rename_i b;cases b <;> first | rfl |
    (rename_i c;cases c <;> first | rfl | (rename_i d;cases d <;> first | rfl | (rename_i e;cases e <;> rfl))))

set_option linter.unusedSimpArgs false in
private theorem restoreEnd (row stream zero : List Bool) (r : Register) :
    TM2.step machine (cfg (some .restore) r row stream zero [] [])=
      some (cfg (some .again) none row stream zero [] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,RowBridge.owners,go,Function.update]

theorem scan_continue (row stream zero : List Bool) (r : Register) :
    Ticks (TM2.step machine) 2 (cfg (some .scan) r row (true::stream) zero [] [])
      (cfg none (some true) row stream zero [] []) := by
  exact Ticks.cons (scanTrue row stream zero [] [] r) (ticks_one rfl)

theorem scan_finish (row stream zero : List Bool) (r : Register) :
    Ticks (TM2.step machine) 2 (cfg (some .scan) r row (false::stream) zero [] [])
      (cfg none (some false) row stream zero [] []) := by
  exact Ticks.cons (scanFalse row stream zero [] [] r) (ticks_one rfl)

theorem clearRun (row stream zero temp out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) row.length
      (cfg (some .clear) r row stream zero temp out)
      (cfg (some .clear) r' [] stream zero temp out) := by
  induction row generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons a row ih=>
    obtain ⟨r',ht⟩:=ih (some a)
    exact ⟨r',Ticks.cons (clearStep row stream zero temp out a r) ht⟩

theorem takeRun (stream zero temp out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) out.length
      (cfg (some .take) r [] stream zero temp out)
      (cfg (some .take) r' [] stream zero (out.reverse++temp) []) := by
  induction out generalizing r temp with
  | nil=>exact ⟨r,.nil _⟩
  | cons a out ih=>
    obtain ⟨r',ht⟩:=ih (a::temp) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using
      (Ticks.cons (takeStep stream zero temp out a r) ht)⟩

theorem restoreRun (row stream zero temp : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) temp.length
      (cfg (some .restore) r row stream zero temp [])
      (cfg (some .restore) r' (temp.reverse++row) stream zero [] []) := by
  induction temp generalizing r row with
  | nil=>exact ⟨r,.nil _⟩
  | cons a temp ih=>
    obtain ⟨r',ht⟩:=ih (a::row) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using
      (Ticks.cons (restoreStep row stream zero temp a r) ht)⟩

theorem swap_rows (row newRow stream zero : List Bool) (r : Register) :
    Ticks (TM2.step machine) (row.length+2*newRow.length+4)
      (cfg (some .clear) r row stream zero [] newRow)
      (cfg none none newRow stream zero [] []) := by
  obtain ⟨r₁,h₁⟩:=clearRun row stream zero [] newRow r
  have h₂:=ticks_one (clearEnd stream zero [] newRow r₁)
  obtain ⟨r₃,h₃⟩:=takeRun stream zero [] newRow none
  simp only [List.append_nil] at h₃
  have h₄:=ticks_one (takeEnd stream zero newRow.reverse r₃)
  obtain ⟨r₅,h₅⟩:=restoreRun [] stream zero newRow.reverse none
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at h₅
  have h₆:=ticks_one (restoreEnd newRow stream zero r₅)
  have h₇ : Ticks (TM2.step machine) 1 (cfg (some .again) none newRow stream zero [] [])
      (cfg none none newRow stream zero [] []) := ticks_one rfl
  rw [show row.length+2*newRow.length+4=row.length+1+newRow.length+1+newRow.length+1+1 by omega]
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆) h₇

end SharpSparseBases.Algorithm.Binary.FactorBridge
