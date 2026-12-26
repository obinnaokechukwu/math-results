module
public import SharpSparseBases.AlgorithmMachineUnaryRecordLookup
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSupportReplace
open Turing ConditionalTM2 CountedStackCompiler
abbrev tokens:=RowLookup.tokens
inductive Bank | index | used | source | saved | fresh deriving DecidableEq,Fintype,Repr
inductive Phase | skip | skipHeader | skipBody | dropHeader | dropBody | newEnd | newBody | restore | restoreIndex | done | error
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def pop (k:Bank) (p:Stmt):Stmt:=.pop k (fun _ x=>x) p
def put (k:Bank) (p:Stmt):Stmt:=.push k (fun r=>r.getD false) p
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .skip=>pop .index (.branch Option.isSome (put .used (go .skipHeader)) (go .dropHeader))
  | .skipHeader=>pop .source (.branch (·=some true) (put .saved (go .skipBody)) (go .error))
  | .skipBody=>pop .source (.branch Option.isSome (put .saved (.goto fun r=>if r.getD false then .skip else .skipBody)) (go .error))
  | .dropHeader=>pop .source (.branch (·=some true) (go .dropBody) (go .error))
  | .dropBody=>pop .source (.branch Option.isSome (.goto fun r=>if r.getD false then .newEnd else .dropBody) (go .error))
  | .newEnd=>.push .source (fun _=>true) (go .newBody)
  | .newBody=>pop .fresh (.branch Option.isSome (put .source (go .newBody))
      (.push .source (fun _=>true) (go .restore)))
  | .restore=>pop .saved (.branch Option.isSome (put .source (go .restore)) (go .restoreIndex))
  | .restoreIndex=>pop .used (.branch Option.isSome (put .index (go .restoreIndex)) (go .done))
  | .done | .error=>.halt

def owners (idx used source saved fresh:List Bool):Bank→List Bool
  | .index=>idx | .used=>used | .source=>source | .saved=>saved | .fresh=>fresh
def cfg (p:Option Phase) (r:Reg) (idx used source saved fresh:List Bool):Cfg:=⟨p,r,owners idx used source saved fresh⟩

theorem skip_body (n:ℕ) (idx used source saved fresh:List Bool) (r:Reg):
    Ticks (TM2.step machine) (n+1)
      (cfg (some .skipBody) r idx used (tokens n++true::source) saved fresh)
      (cfg (some .skip) (some true) idx used source (true::(tokens n++saved)) fresh):=by
  induction n generalizing saved r with
  | zero=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,RowLookup.tokens]
    funext k;cases k <;> rfl
  | succ n ih=>
    have h:TM2.step machine (cfg (some .skipBody) r idx used (tokens (n+1)++true::source) saved fresh)=
        some (cfg (some .skipBody) (some false) idx used (tokens n++true::source) (false::saved) fresh):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,RowLookup.tokens,List.replicate_succ]
      funext k;cases k <;> rfl
    simpa [RowLookup.tokens,List.replicate_succ',List.append_assoc] using Ticks.cons h (ih (false::saved) (some false))

theorem skip_one (n:ℕ) (idx used source saved fresh:List Bool) (r:Reg):
    Ticks (TM2.step machine) (n+3)
      (cfg (some .skip) r (false::idx) used (Recount.addrWire n++source) saved fresh)
      (cfg (some .skip) (some true) idx (false::used) source ((Recount.addrWire n).reverse++saved) fresh):=by
  have h₁:TM2.step machine (cfg (some .skip) r (false::idx) used (Recount.addrWire n++source) saved fresh)=
      some (cfg (some .skipHeader) (some false) idx (false::used) (Recount.addrWire n++source) saved fresh):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go];funext k;cases k <;> rfl
  have h₂:TM2.step machine (cfg (some .skipHeader) (some false) idx (false::used) (Recount.addrWire n++source) saved fresh)=
      some (cfg (some .skipBody) (some true) idx (false::used) (tokens n++true::source) (true::saved) fresh):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Recount.addrWire,RowLookup.tokens,List.append_assoc];funext k;cases k <;> rfl
  have h₃:=skip_body n idx (false::used) source (true::saved) fresh (some true)
  have hh:=ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) h₃
  simpa [Recount.addrWire,RowLookup.tokens,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,Nat.add_comm,Nat.add_assoc] using hh

theorem skip_all (xs:List ℕ) (idx used source saved fresh:List Bool) (r:Reg):
    ∃ v,Ticks (TM2.step machine) (UnaryRecordLookup.skipPrice xs)
      (cfg (some .skip) r (tokens xs.length++idx) used (xs.flatMap Recount.addrWire++source) saved fresh)
      (cfg (some .skip) v idx (tokens xs.length++used) source ((xs.flatMap Recount.addrWire).reverse++saved) fresh):=by
  induction xs generalizing used saved r with
  | nil=>exact ⟨r,by simp [UnaryRecordLookup.skipPrice,RowLookup.tokens];exact .nil _⟩
  | cons n xs ih=>
    have h₁:=skip_one n (tokens xs.length++idx) used (xs.flatMap Recount.addrWire++source) saved fresh r
    obtain ⟨v,h₂⟩:=ih (false::used) ((Recount.addrWire n).reverse++saved) (some true)
    have he:tokens xs.length++false::used=tokens (xs.length+1)++used:=by simp [RowLookup.tokens,List.replicate_succ',List.append_assoc]
    rw [he] at h₂
    exact ⟨v,by simpa [UnaryRecordLookup.skipPrice,RowLookup.tokens,List.replicate_succ,List.flatMap_cons,List.reverse_append,List.append_assoc] using ticks_join h₁ h₂⟩

theorem drop_run (n:ℕ) (used source saved fresh:List Bool) (r:Reg):
    Ticks (TM2.step machine) (n+1)
      (cfg (some .dropBody) r [] used (tokens n++true::source) saved fresh)
      (cfg (some .newEnd) (some true) [] used source saved fresh):=by
  induction n generalizing r with
  | zero=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,go,RowLookup.tokens];funext k;cases k <;> rfl
  | succ n ih=>
    have h:TM2.step machine (cfg (some .dropBody) r [] used (tokens (n+1)++true::source) saved fresh)=
      some (cfg (some .dropBody) (some false) [] used (tokens n++true::source) saved fresh):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,go,RowLookup.tokens,List.replicate_succ];funext k;cases k <;> rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (some false))

theorem build_run (n:ℕ) (used source saved:List Bool) (r:Reg):
    Ticks (TM2.step machine) (n+1)
      (cfg (some .newBody) r [] used source saved (tokens n))
      (cfg (some .restore) none [] used (true::tokens n++source) saved []):=by
  induction n generalizing source r with
  | zero=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,RowLookup.tokens];funext k;cases k <;> rfl
  | succ n ih=>
    have h:TM2.step machine (cfg (some .newBody) r [] used source saved (tokens (n+1)))=
      some (cfg (some .newBody) (some false) [] used (false::source) saved (tokens n)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,RowLookup.tokens,List.replicate_succ];funext k;cases k <;> rfl
    simpa [RowLookup.tokens,List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (false::source) (some false))

theorem restore_run (used source saved:List Bool) (r:Reg):
    Ticks (TM2.step machine) (saved.length+1)
      (cfg (some .restore) r [] used source saved [])
      (cfg (some .restoreIndex) none [] used (saved.reverse++source) [] []):=by
  induction saved generalizing source r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
  | cons v vs ih=>
    have hs:TM2.step machine (cfg (some .restore) r [] used source (v::vs) [])=
      some (cfg (some .restore) (some v) [] used (v::source) vs []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one hs) (ih (v::source) (some v))

theorem restore_idx (idx used source:List Bool) (r:Reg):
    Ticks (TM2.step machine) (used.length+2)
      (cfg (some .restoreIndex) r idx used source [] [])
      (cfg none none (used.reverse++idx) [] source [] []):=by
  induction used generalizing idx r with
  | nil=>
    have h₁:TM2.step machine (cfg (some .restoreIndex) r idx [] source [] [])=
      some (cfg (some .done) none idx [] source [] []):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
    have h₂:TM2.step machine (cfg (some .done) none idx [] source [] [])=some (cfg none none idx [] source [] []):=rfl
    simpa using ticks_join (ticks_one h₁) (ticks_one h₂)
  | cons v vs ih=>
    have hs:TM2.step machine (cfg (some .restoreIndex) r idx (v::vs) source [] [])=
      some (cfg (some .restoreIndex) (some v) (v::idx) vs source [] []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one hs) (ih (v::idx) (some v))

def price (pre:List ℕ) (old new:ℕ):ℕ:=
  UnaryRecordLookup.skipPrice pre+(pre.flatMap Recount.addrWire).length+pre.length+old+new+8

theorem encoded (pre tail:List ℕ) (old new:ℕ) (r:Reg):
    Ticks (TM2.step machine) (price pre old new)
      (cfg (some .skip) r (tokens pre.length) [] (UnaryRecordLookup.wire (pre++old::tail)) [] (tokens new))
      (cfg none none (tokens pre.length) [] (UnaryRecordLookup.wire (pre++new::tail)) [] []) := by
  let source:=UnaryRecordLookup.wire tail
  let saved:=(pre.flatMap Recount.addrWire).reverse
  obtain ⟨v,h₁⟩:=skip_all pre [] [] (Recount.addrWire old++source) [] (tokens new) r
  simp only [List.append_nil] at h₁
  have h₂:TM2.step machine (cfg (some .skip) v [] (tokens pre.length) (Recount.addrWire old++source) saved (tokens new))=
      some (cfg (some .dropHeader) none [] (tokens pre.length) (Recount.addrWire old++source) saved (tokens new)):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
  have h₃:TM2.step machine (cfg (some .dropHeader) none [] (tokens pre.length) (Recount.addrWire old++source) saved (tokens new))=
      some (cfg (some .dropBody) (some true) [] (tokens pre.length) (tokens old++true::source) saved (tokens new)):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,go,Recount.addrWire,RowLookup.tokens,List.append_assoc];funext k;cases k <;> rfl
  have h₄:=drop_run old (tokens pre.length) source saved (tokens new) (some true)
  have h₅:TM2.step machine (cfg (some .newEnd) (some true) [] (tokens pre.length) source saved (tokens new))=
      some (cfg (some .newBody) (some true) [] (tokens pre.length) (true::source) saved (tokens new)):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go];funext k;cases k <;> rfl
  have h₆:=build_run new (tokens pre.length) (true::source) saved (some true)
  have h₇:=restore_run (tokens pre.length) (true::tokens new++true::source) saved none
  have h₈:=restore_idx [] (tokens pre.length) (saved.reverse++(true::tokens new++true::source)) none
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) (ticks_one h₃)) h₄) (ticks_one h₅)) h₆) h₇) h₈
  convert ht using 1 <;> simp [price,source,saved,UnaryRecordLookup.wire,Recount.addrWire,RowLookup.tokens,List.flatMap_append,List.flatMap_cons,List.append_assoc];omega

end SharpSparseBases.Algorithm.Binary.GridSupportReplace
