module
public import SharpSparseBases.AlgorithmMachineFieldEmit
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineBinaryWord
public import SharpSparseBases.AlgorithmMachineStackLinker
public import SharpSparseBases.AlgorithmMachineProductTape
import Mathlib.Tactic

/-! Repeated cost word for one actual unary axis. Each count token is
physically read, one preserved word copy is made and its literal
length-framed field prepended. All count tokens and the source weight
word are restored; only the emitted physical cost wire grows. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RepeatWeightField
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | count | savedCount | word | saved | rev | copy | emitRev | emitCount | out
deriving DecidableEq,Repr,Fintype
inductive Phase | next | copy (q:CopyWord.Phase) | emit (q:FieldEmit.Phase) | restore | done
deriving DecidableEq,Repr,Fintype
instance : Inhabited Phase:=⟨.next⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def copySlot:CopyWord.Bank→Bank
  | .source=>.word | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.copy
def emitSlot:FieldEmit.Bank→Bank
  | .word=>.copy | .rev=>.emitRev | .count=>.emitCount | .out=>.out
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitLayout:Layout FieldEmit.Alphabet Alphabet:=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (q:Phase):Stmt:=.goto fun _=>q
def machine:Phase→Stmt
  | .next=>.pop .count (fun _ b=>b) (.branch Option.isSome
      (.push .savedCount (fun b=>b.getD false) (.load (fun _=>none) (go (.copy (.read false))))) (go .restore))
  | .copy q=>relocate copyLayout Phase.copy (fun _=>.emit .read) (CopyWord.machine q)
  | .emit q=>relocate emitLayout Phase.emit (fun _=>.next) (FieldEmit.machine q)
  | .restore=>.pop .savedCount (fun _ b=>b) (.branch Option.isSome
      (.push .count (fun b=>b.getD false) (go .restore)) (go .done))
  | .done=>.halt

def owners (count savedCount word copy out:List Bool):Bank→List Bool
  | .count=>count | .savedCount=>savedCount | .word=>word | .copy=>copy | .out=>out | _=>[]
def cfg (q:Option Phase) (reg:Register) (count savedCount word copy out:List Bool):Cfg:=
  ⟨q,reg,owners count savedCount word copy out⟩
def clean (q:Option Phase) (reg:Register) (count savedCount word out:List Bool):Cfg:=cfg q reg count savedCount word [] out

set_option linter.unusedSimpArgs false in
theorem nextStep (count saved word out:List Bool) (reg:Register):
    TM2.step machine (clean (some .next) reg (true::count) saved word out)=
      some (clean (some (.copy (.read false))) none count (true::saved) word out):=by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem nextEnd (saved word out:List Bool) (reg:Register):
    TM2.step machine (clean (some .next) reg [] saved word out)=
      some (clean (some .restore) none [] saved word out):=by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,go,Function.update]

theorem liftExact {K P:Type} [DecidableEq K] (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register) (hcode:∀q,machine (tag q)=relocate e tag finish (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) P Register} {r:Register} {u:K→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,r,u⟩)
    {s t:Bank→List Bool} {q:P} (hs:Related e tag finish a ⟨some (tag q),a.var,s⟩)
    (hp:project e t=u) (hf:∀ j,(∀ k,j≠e.slot k)→t j=s j):
    Ticks (TM2.step machine) n ⟨some (tag q),a.var,s⟩ ⟨some (finish r),r,t⟩ := by
  obtain ⟨v,hv,hproj,hframe⟩:=halt_to_next e tag finish child machine hcode h hs
  have he:v=t:=by
    funext j
    by_cases hslot:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hslot
      have hh:List.map (e.symbols k).symm (v (e.slot k))=List.map (e.symbols k).symm (t (e.slot k)):=
        (congrFun hproj k).trans (congrFun hp k).symm
      have hm:=congrArg (List.map (e.symbols k)) hh
      simpa [List.map_map,Function.comp_def] using hm
    · have hn:∀k,j≠e.slot k:=fun k hk=>hslot ⟨k,hk⟩
      exact (hframe j hn).trans (hf j hn).symm
  rw [he] at hv
  exact hv

theorem copyRun (count saved word out:List Bool):
    Ticks (TM2.step machine) (3*word.length+4) (clean (some (.copy (.read false))) none count saved word out)
      (cfg (some (.emit .read)) none count saved word word out):=by
  apply liftExact copyLayout Phase.copy (fun _=>.emit .read) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy word none)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | copy=>exact False.elim (hj .forwardCopy rfl)
    | _=>rfl

theorem emitRun (count saved word out:List Bool):
    Ticks (TM2.step machine) (3*word.length+5) (cfg (some (.emit .read)) none count saved word word out)
      (clean (some .next) none count saved word (FieldParse.wire word++out)):=by
  apply liftExact emitLayout Phase.emit (fun _=>.next) FieldEmit.machine (fun _=>rfl) (FieldEmit.encoded_field word out none)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | out=>exact False.elim (hj .out rfl)
    | copy=>exact False.elim (hj .word rfl)
    | _=>rfl

theorem one (count saved word out:List Bool) (reg:Register):
    Ticks (TM2.step machine) (6*word.length+10) (clean (some .next) reg (true::count) saved word out)
      (clean (some .next) none count (true::saved) word (FieldParse.wire word++out)):=by
  have H:=ticks_join (ticks_join (ticks_one (nextStep count saved word out reg)) (copyRun count (true::saved) word out))
    (emitRun count (true::saved) word out)
  convert H using 1
  omega

def repeated (n:ℕ) (word:List Bool):List Bool:=(List.replicate n word).flatMap FieldParse.wire
theorem repeat_step (n:ℕ) (word out:List Bool):
    repeated n word++(FieldParse.wire word++out)=repeated (n+1) word++out:=by
  rw [repeated,repeated,List.replicate_succ',List.flatMap_append,List.flatMap_singleton,List.append_assoc]
theorem readRun (n:ℕ) (saved word out:List Bool) (reg:Register):
    Ticks (TM2.step machine) (n*(6*word.length+10)+1)
      (clean (some .next) reg (List.replicate n true) saved word out)
      (clean (some .restore) none [] (List.replicate n true++saved) word (repeated n word++out)):=by
  induction n generalizing saved out reg with
  | zero=>simpa [repeated] using ticks_one (nextEnd saved word out reg)
  | succ n ih=>
    have h1:=one (List.replicate n true) saved word out reg
    have h2:=ih (true::saved) (FieldParse.wire word++out) none
    have e:List.replicate n true++true::saved=List.replicate (n+1) true++saved:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [e,repeat_step] at h2
    have H:=ticks_join h1 h2
    simpa only [List.replicate_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H
set_option linter.unusedSimpArgs false in
theorem restoreStep (count saved word out:List Bool) (reg:Register):
    TM2.step machine (clean (some .restore) reg count (true::saved) word out)=
      some (clean (some .restore) (some true) (true::count) saved word out):=by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem restoreEnd (count word out:List Bool) (reg:Register):
    TM2.step machine (clean (some .restore) reg count [] word out)=
      some (clean (some .done) none count [] word out):=by
  simp [TM2.step,TM2.stepAux,machine,clean,cfg,owners,go,Function.update]
theorem restoreRun (n:ℕ) (count word out:List Bool) (reg:Register):
    Ticks (TM2.step machine) (n+1) (clean (some .restore) reg count (List.replicate n true) word out)
      (clean (some .done) none (List.replicate n true++count) [] word out):=by
  induction n generalizing count reg with
  | zero=>exact ticks_one (restoreEnd count word out reg)
  | succ n ih=>
    have H:=ticks_join (ticks_one (restoreStep count (List.replicate n true) word out reg)) (ih (true::count) (some true))
    have e:List.replicate n true++true::count=List.replicate (n+1) true++count:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [e] at H
    simpa only [List.replicate_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

def price (n w:ℕ):ℕ:=n*(6*w+11)+3
theorem encoded (n:ℕ) (word out:List Bool):
    Ticks (TM2.step machine) (price n word.length)
      (clean (some .next) none (List.replicate n true) [] word out)
      (clean none none (List.replicate n true) [] word (repeated n word++out)):=by
  have h1:=readRun n [] word out none
  simp only [List.append_nil] at h1
  have h2:=restoreRun n [] word (repeated n word++out) none
  simp only [List.append_nil] at h2
  have h3:Ticks (TM2.step machine) 1 (clean (some .done) none (List.replicate n true) [] word (repeated n word++out))
      (clean none none (List.replicate n true) [] word (repeated n word++out)):=ticks_one rfl
  have H:=ticks_join (ticks_join h1 h2) h3
  convert H using 1
  unfold price
  rw [show 6*word.length+11=(6*word.length+10)+1 by omega,Nat.mul_add,Nat.mul_one]
  omega

theorem stack_calls (q:Phase):stackCalls (machine q)≤3:=by
  cases q with
  | copy q=>rw [machine,relocate_calls];exact CopyWord.stack_calls q
  | emit q=>rw [machine,relocate_calls];exact FieldEmit.stack_calls q
  | _=>decide
end SharpSparseBases.Algorithm.Binary.RepeatWeightField
