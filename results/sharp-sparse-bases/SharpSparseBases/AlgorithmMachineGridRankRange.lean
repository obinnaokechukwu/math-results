module
public import SharpSparseBases.AlgorithmMachineUnaryRecordLookup
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankRange
open Turing ConditionalTM2 CountedStackCompiler
inductive Bank | remaining | current | work | rev | out deriving DecidableEq,Fintype
inductive Phase | next | scan | restore | reverse | done deriving DecidableEq,Fintype,Inhabited
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def tokens (n:ℕ):List Bool:=List.replicate n false
def machine :Phase→Stmt
 | .next=>.pop .remaining (fun _ x=>x) (.branch Option.isSome (.push .rev (fun _=>true) (.goto fun _=>.scan))
   (.push .rev (fun _=>false) (.goto fun _=>.reverse)))
 | .scan=>.pop .current (fun _ x=>x) (.branch Option.isSome
   (.push .work (fun _=>false) (.push .rev (fun _=>false) (.goto fun _=>.scan)))
   (.goto fun _=>.restore))
 | .restore=>.pop .work (fun _ x=>x) (.branch Option.isSome
   (.push .current (fun _=>false) (.goto fun _=>.restore))
   (.push .rev (fun _=>true) (.push .current (fun _=>false) (.goto fun _=>.next))))
 | .reverse=>.pop .rev (fun _ x=>x) (.branch Option.isSome (.push .out (fun x=>x.getD false) (.goto fun _=>.reverse)) (.goto fun _=>.done))
 | .done=>.halt
def owners (remaining current work rev out:List Bool):Bank→List Bool
 | .remaining=>remaining | .current=>current | .work=>work | .rev=>rev | .out=>out
def cfg (p:Option Phase) (v:Reg) (remaining current work rev out:List Bool):Cfg:=⟨p,v,owners remaining current work rev out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> decide
set_option linter.unusedSimpArgs false in
theorem scan_run (n a w:ℕ) (rev out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (a+1) (cfg (some .scan) v (tokens n) (tokens a) (tokens w) rev out)
      (cfg (some .restore) none (tokens n) [] (tokens (a+w)) (tokens a++rev) out):=by
  induction a generalizing w rev v with
  | zero=>exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens])
  | succ a ih=>
    have h:TM2.step machine (cfg (some .scan) v (tokens n) (tokens (a+1)) (tokens w) rev out)=some (cfg (some .scan) (some false) (tokens n) (tokens a) (tokens (w+1)) (false::rev) out):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,List.replicate_succ,Function.update]
      funext k;cases k <;> rfl
    have he:tokens a++false::rev=tokens (a+1)++rev:=by
      change List.replicate a false++([false]++rev)=List.replicate (a+1) false++rev
      rw [←List.append_assoc,←show List.replicate 1 false=[false] from rfl,←List.replicate_add]
    simpa [he,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (w+1) (false::rev) (some false))
set_option linter.unusedSimpArgs false in
theorem restore_run (n a w:ℕ) (rev out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (w+1) (cfg (some .restore) v (tokens n) (tokens a) (tokens w) rev out)
      (cfg (some .next) none (tokens n) (tokens (a+w+1)) [] (true::rev) out):=by
  induction w generalizing a v with
  | zero=>exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,List.replicate_succ,Function.update];funext k;cases k <;> rfl)
  | succ w ih=>
    have h:TM2.step machine (cfg (some .restore) v (tokens n) (tokens a) (tokens (w+1)) rev out)=some (cfg (some .restore) (some false) (tokens n) (tokens (a+1)) (tokens w) rev out):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,List.replicate_succ,Function.update];funext k;cases k <;> rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (a+1) (some false))
theorem one_record (n a:ℕ) (rev out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (2*a+3) (cfg (some .next) v (tokens (n+1)) (tokens a) [] rev out)
      (cfg (some .next) none (tokens n) (tokens (a+1)) [] (Recount.addrWire a++rev) out):=by
  have h:TM2.step machine (cfg (some .next) v (tokens (n+1)) (tokens a) [] rev out)=some (cfg (some .scan) (some false) (tokens n) (tokens a) [] (true::rev) out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,List.replicate_succ,Function.update]
    funext k;cases k <;> rfl
  have hs:=scan_run n a 0 (true::rev) out (some false)
  have hr:=restore_run n 0 a (tokens a++true::rev) out none
  simp only [Nat.add_zero,Nat.zero_add] at hs hr
  have ht:=ticks_join (ticks_join (ticks_one h) hs) hr
  simpa [Recount.addrWire,tokens,List.append_assoc,show 1+(a+1)+(a+1)=2*a+3 by omega] using ht
def records (a:ℕ):ℕ→List ℕ
 | 0=>[] | n+1=>a::records (a+1) n
theorem records_range (a n:ℕ):records a n=(List.range n).map (a+·):=by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>rw [records,ih,List.range_succ_eq_map,List.map_cons,List.map_map];simp [Function.comp_def,Nat.add_comm,Nat.add_left_comm]
theorem records_len (a n:ℕ):(records a n).length=n:=by rw [records_range];simp
theorem addr_reverse (a:ℕ):(Recount.addrWire a).reverse=Recount.addrWire a:=by simp [Recount.addrWire,List.reverse_append,List.reverse_cons]
def price (a:ℕ):ℕ→ℕ | 0=>0 | n+1=>2*a+3+price (a+1) n
theorem collect (n a:ℕ) (rev out:List Bool) (v:Reg):
    ∃ z,Ticks (TM2.step machine) (price a n) (cfg (some .next) v (tokens n) (tokens a) [] rev out)
      (cfg (some .next) z [] (tokens (a+n)) [] (((records a n).flatMap Recount.addrWire).reverse++rev) out):=by
  induction n generalizing a rev v with
  | zero=>exact ⟨v,.nil _⟩
  | succ n ih=>
    obtain ⟨z,hz⟩:=ih (a+1) (Recount.addrWire a++rev) none
    refine ⟨z,?_⟩
    simpa [price,records,List.reverse_append,addr_reverse,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (one_record n a rev out v) hz
set_option linter.unusedSimpArgs false in
theorem reverse_run (a:ℕ) (rev out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (rev.length+2) (cfg (some .reverse) v [] (tokens a) [] rev out)
      (cfg none none [] (tokens a) [] [] (rev.reverse++out)):=by
  induction rev generalizing out v with
  | nil=>
    have h:TM2.step machine (cfg (some .reverse) v [] (tokens a) [] [] out)=some (cfg (some .done) none [] (tokens a) [] [] out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    exact .cons h (.cons rfl (.nil _))
  | cons x xs ih=>
    have h:TM2.step machine (cfg (some .reverse) v [] (tokens a) [] (x::xs) out)=some (cfg (some .reverse) (some x) [] (tokens a) [] xs (x::out)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (x::out) (some x))
theorem encoded_range (n:ℕ) (v:Reg):
    Ticks (TM2.step machine) (price 0 n+(UnaryRecordLookup.wire (List.range n)).length+3)
      (cfg (some .next) v (tokens n) [] [] [] []) (cfg none none [] (tokens n) [] [] (UnaryRecordLookup.wire (List.range n))) :=by
  obtain ⟨z,h⟩:=collect n 0 [] [] v
  simp [records_range] at h
  have h0:TM2.step machine (cfg (some .next) z [] (tokens n) [] ((List.range n).flatMap Recount.addrWire).reverse [])=some (cfg (some .reverse) none [] (tokens n) [] (false::((List.range n).flatMap Recount.addrWire).reverse) []):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
    funext k;cases k <;> rfl
  have h1:=reverse_run n (false::((List.range n).flatMap Recount.addrWire).reverse) [] none
  simp only [List.length_cons,List.length_reverse,List.reverse_cons,List.reverse_reverse,List.append_nil] at h1
  have ht:=ticks_join (ticks_join h (ticks_one h0)) h1
  convert ht using 1 <;> simp [tokens,UnaryRecordLookup.wire,List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] ; omega
end SharpSparseBases.Algorithm.Binary.GridRankRange
