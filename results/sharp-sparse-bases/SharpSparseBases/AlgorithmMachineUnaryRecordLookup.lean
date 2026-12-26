module
public import SharpSparseBases.AlgorithmMachineRecount

/-! Physical lookup of a chosen grid value from one literal axis list.
Each original rank is a unary address record. The unary record index
counts actual record delimiters, not absolute bit offsets. Original
axis list and index are restored, and the actual chosen value rank
is emitted on a separate owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryRecordLookup
open Turing ConditionalTM2 CountedStackCompiler
abbrev tokens:=RowLookup.tokens
inductive Bank | index | used | stream | saved | out deriving DecidableEq, Repr, Fintype
inductive Phase | skip | skipHeader | skipBody | takeHeader | takeBody | restoreStream | restoreIndex | done | error deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def pop (k:Bank) (p:Stmt):Stmt:=.pop k (fun _ x=>x) p
def put (k:Bank) (p:Stmt):Stmt:=.push k (fun r=>r.getD false) p
def go (p:Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
 | .skip=>pop .index (.branch Option.isSome (put .used (go .skipHeader)) (go .takeHeader))
 | .skipHeader=>pop .stream (.branch (·=some true) (put .saved (go .skipBody)) (go .error))
 | .skipBody=>pop .stream (.branch Option.isSome (put .saved (.goto fun r=>if r.getD false then .skip else .skipBody)) (go .error))
 | .takeHeader=>pop .stream (.branch (·=some true) (put .saved (go .takeBody)) (go .error))
 | .takeBody=>pop .stream (.branch Option.isSome (put .saved (.branch (·=some true) (go .restoreStream) (put .out (go .takeBody)))) (go .error))
 | .restoreStream=>pop .saved (.branch Option.isSome (put .stream (go .restoreStream)) (go .restoreIndex))
 | .restoreIndex=>pop .used (.branch Option.isSome (put .index (go .restoreIndex)) (go .done))
 | .done | .error=>.halt
def owners (idx used stream saved out:List Bool):Bank→List Bool
 | .index=>idx | .used=>used | .stream=>stream | .saved=>saved | .out=>out
def cfg (p:Phase) (r:Reg) (idx used stream saved out:List Bool):Cfg:=⟨some p,r,owners idx used stream saved out⟩
def wire (xs:List ℕ):List Bool:=xs.flatMap Recount.addrWire++[false]
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> decide

set_option linter.unusedSimpArgs false in
theorem skip_body (n:ℕ) (idx used s saved out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (n+1)
      (cfg .skipBody r idx used (tokens n++true::s) saved out)
      (cfg .skip (some true) idx used s (true::(tokens n++saved)) out) := by
  induction n generalizing saved r with
  | zero=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,RowLookup.tokens,Function.update];funext k;cases k <;> rfl
  | succ n ih=>
    have h:TM2.step machine (cfg .skipBody r idx used (tokens (n+1)++true::s) saved out)=
      some (cfg .skipBody (some false) idx used (tokens n++true::s) (false::saved) out):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,RowLookup.tokens,List.replicate_succ,Function.update];funext k;cases k <;> rfl
    simpa [RowLookup.tokens,List.replicate_succ',List.append_assoc] using Ticks.cons h (ih (false::saved) (some false))

set_option linter.unusedSimpArgs false in
theorem skip_one (n:ℕ) (idx used s saved out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (n+3)
      (cfg .skip r (false::idx) used (Recount.addrWire n++s) saved out)
      (cfg .skip (some true) idx (false::used) s ((Recount.addrWire n).reverse++saved) out) := by
  have h1:TM2.step machine (cfg .skip r (false::idx) used (Recount.addrWire n++s) saved out)=
    some (cfg .skipHeader (some false) idx (false::used) (Recount.addrWire n++s) saved out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
  have h2:TM2.step machine (cfg .skipHeader (some false) idx (false::used) (Recount.addrWire n++s) saved out)=
    some (cfg .skipBody (some true) idx (false::used) (tokens n++true::s) (true::saved) out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Recount.addrWire,RowLookup.tokens,List.append_assoc,Function.update];funext k;cases k <;> rfl
  have h3:=skip_body n idx (false::used) s (true::saved) out (some true)
  have hh:=ticks_join (ticks_join (ticks_one h1) (ticks_one h2)) h3
  simpa [Recount.addrWire,RowLookup.tokens,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,Nat.add_comm,Nat.add_assoc] using hh

def skipPrice (xs:List ℕ):ℕ:=(xs.map (fun n=>n+3)).sum

theorem skip_all (xs:List ℕ) (idx used s saved out:List Bool) (r:Reg):
    ∃ v,Ticks (TM2.step machine) (skipPrice xs)
      (cfg .skip r (tokens xs.length++idx) used (xs.flatMap Recount.addrWire++s) saved out)
      (cfg .skip v idx (tokens xs.length++used) s ((xs.flatMap Recount.addrWire).reverse++saved) out) := by
  induction xs generalizing used saved r with
  | nil=>exact ⟨r,by simp [skipPrice,RowLookup.tokens];exact .nil _⟩
  | cons n xs ih=>
    have h1:=skip_one n (tokens xs.length++idx) used (xs.flatMap Recount.addrWire++s) saved out r
    obtain ⟨v,h2⟩:=ih (false::used) ((Recount.addrWire n).reverse++saved) (some true)
    have he:tokens xs.length++false::used=tokens (xs.length+1)++used:=by simp [RowLookup.tokens,List.replicate_succ',List.append_assoc]
    rw [he] at h2
    refine ⟨v,?_⟩
    simpa [skipPrice,RowLookup.tokens,List.replicate_succ,List.flatMap_cons,List.reverse_append,List.append_assoc] using ticks_join h1 h2

set_option linter.unusedSimpArgs false in
theorem take_body (n:ℕ) (used s saved out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (n+1)
      (cfg .takeBody r [] used (tokens n++true::s) saved out)
      (cfg .restoreStream (some true) [] used s (true::(tokens n++saved)) (tokens n++out)) := by
  induction n generalizing saved out r with
  | zero=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,RowLookup.tokens,Function.update];funext k;cases k <;> rfl
  | succ n ih=>
    have h:TM2.step machine (cfg .takeBody r [] used (tokens (n+1)++true::s) saved out)=
      some (cfg .takeBody (some false) [] used (tokens n++true::s) (false::saved) (false::out)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,RowLookup.tokens,List.replicate_succ,Function.update];funext k;cases k <;> rfl
    simpa [RowLookup.tokens,List.replicate_succ',List.append_assoc] using Ticks.cons h (ih (false::saved) (false::out) (some false))

set_option linter.unusedSimpArgs false in
theorem restore_stream (used s saved out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (saved.length+1)
      (cfg .restoreStream r [] used s saved out)
      (cfg .restoreIndex none [] used (saved.reverse++s) [] out) := by
  induction saved generalizing s r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
  | cons x xs ih=>
    have h:TM2.step machine (cfg .restoreStream r [] used s (x::xs) out)=some (cfg .restoreStream (some x) [] used (x::s) xs out):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_assoc] using Ticks.cons h (ih (x::s) (some x))
set_option linter.unusedSimpArgs false in
theorem restore_index (idx used s out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (used.length+2)
      (cfg .restoreIndex r idx used s [] out)
      ⟨none,none,owners (used.reverse++idx) [] s [] out⟩ := by
  induction used generalizing idx r with
  | nil=>
    have h:TM2.step machine (cfg .restoreIndex r idx [] s [] out)=some (cfg .done none idx [] s [] out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
    exact .cons h (.cons rfl (.nil _))
  | cons x xs ih=>
    have h:TM2.step machine (cfg .restoreIndex r idx (x::xs) s [] out)=some (cfg .restoreIndex (some x) (x::idx) xs s [] out):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (x::idx) (some x))

def price (pre : List ℕ) (y : ℕ):ℕ:=skipPrice pre+(y+3)+((pre.flatMap Recount.addrWire).length+(Recount.addrWire y).length+1)+pre.length+2
set_option linter.unusedSimpArgs false in
theorem encoded (pre:List ℕ) (y:ℕ) (tail:List ℕ) (r:Reg):
    Ticks (TM2.step machine) (price pre y)
      (cfg .skip r (tokens pre.length) [] (wire (pre++y::tail)) [] [])
      ⟨none,none,owners (tokens pre.length) [] (wire (pre++y::tail)) [] (tokens y)⟩ := by
  let s:=wire tail
  let saved:=(pre.flatMap Recount.addrWire).reverse
  obtain ⟨v,h1⟩:=skip_all pre [] [] (Recount.addrWire y++s) [] [] r
  simp only [List.append_nil] at h1
  have h2:TM2.step machine (cfg .skip v [] (tokens pre.length) (Recount.addrWire y++s) saved [])=
      some (cfg .takeHeader none [] (tokens pre.length) (Recount.addrWire y++s) saved []):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
  have h3:TM2.step machine (cfg .takeHeader none [] (tokens pre.length) (Recount.addrWire y++s) saved [])=
      some (cfg .takeBody (some true) [] (tokens pre.length) (tokens y++true::s) (true::saved) []):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Recount.addrWire,RowLookup.tokens,List.append_assoc,Function.update];funext k;cases k <;> rfl
  have h4:=take_body y (tokens pre.length) s (true::saved) [] (some true)
  simp only [List.append_nil] at h4
  have h5:=restore_stream (tokens pre.length) s (true::(tokens y++true::saved)) (tokens y) (some true)
  have h6:=restore_index [] (tokens pre.length) (wire (pre++y::tail)) (tokens y) none
  have he:(true::(tokens y++true::saved)).reverse++s=wire (pre++y::tail):=by
    simp [saved,s,wire,Recount.addrWire,RowLookup.tokens,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  rw [he] at h5
  simp only [RowLookup.tokens,List.reverse_replicate,List.length_replicate,List.append_nil] at h6
  have h1':Ticks (TM2.step machine) (skipPrice pre) (cfg .skip r (tokens pre.length) [] (wire (pre++y::tail)) [] [])
    (cfg .skip v [] (tokens pre.length) (Recount.addrWire y++s) saved []):=by simpa [wire,s,saved,List.flatMap_append,List.flatMap_cons,List.append_assoc] using h1
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1' (ticks_one h2)) (ticks_one h3)) h4) h5) h6
  convert h using 1 <;> simp [price,RowLookup.tokens,Recount.addrWire,saved];omega
end SharpSparseBases.Algorithm.Binary.UnaryRecordLookup
