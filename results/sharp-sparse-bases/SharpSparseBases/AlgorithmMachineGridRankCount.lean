module
public import SharpSparseBases.AlgorithmMachineUnaryRecordLookup
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankCount
open Turing ConditionalTM2 CountedStackCompiler
inductive Bank | source | saved | count deriving DecidableEq,Fintype
inductive Phase | marker | body | restore | done deriving DecidableEq,Fintype,Inhabited
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def tokens (n:ℕ):List Bool:=List.replicate n false
def machine :Phase→Stmt
 | .marker=>.pop .source (fun _ x=>x) (.push .saved (fun x=>x.getD false)
    (.branch (fun x=>x.getD false) (.goto fun _=>.body) (.goto fun _=>.restore)))
 | .body=>.pop .source (fun _ x=>x) (.push .saved (fun x=>x.getD false)
    (.branch (fun x=>x.getD false) (.push .count (fun _=>false) (.goto fun _=>.marker)) (.goto fun _=>.body)))
 | .restore=>.pop .saved (fun _ x=>x) (.branch Option.isSome (.push .source (fun x=>x.getD false) (.goto fun _=>.restore)) (.goto fun _=>.done))
 | .done=>.halt
def owners (s save count:List Bool):Bank→List Bool | .source=>s | .saved=>save | .count=>count
def cfg (q:Option Phase) (v:Reg) (s save count:List Bool):Cfg:=⟨q,v,owners s save count⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> decide
set_option linter.unusedSimpArgs false in
theorem body_run (a:ℕ) (tail save count:List Bool) (v:Reg):
    Ticks (TM2.step machine) (a+1) (cfg (some .body) v (tokens a++true::tail) save count)
      (cfg (some .marker) (some true) tail (true::tokens a++save) (false::count)):=by
  induction a generalizing save v with
  | zero=>
    exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,Function.update];funext k;cases k <;> rfl)
  | succ a ih=>
    have h:TM2.step machine (cfg (some .body) v (tokens (a+1)++true::tail) save count)=some (cfg (some .body) (some false) (tokens a++true::tail) (false::save) count):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,List.replicate_succ,Function.update]
      funext k;cases k <;> rfl
    have he:tokens a++false::save=tokens (a+1)++save:=by
      change List.replicate a false++([false]++save)=List.replicate (a+1) false++save
      rw [←List.append_assoc,←show List.replicate 1 false=[false] from rfl,←List.replicate_add]
    simpa [he,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (false::save) (some false))
set_option linter.unusedSimpArgs false in
theorem one_record (a:ℕ) (tail save count:List Bool) (v:Reg):
    Ticks (TM2.step machine) (a+2) (cfg (some .marker) v (Recount.addrWire a++tail) save count)
      (cfg (some .marker) (some true) tail ((Recount.addrWire a).reverse++save) (false::count)):=by
  have h:TM2.step machine (cfg (some .marker) v (Recount.addrWire a++tail) save count)=some (cfg (some .body) (some true) (tokens a++true::tail) (true::save) count):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,Recount.addrWire,Function.update,List.append_assoc]
    funext k;cases k <;> rfl
  have hh:=ticks_join (ticks_one h) (body_run a tail (true::save) count (some true))
  simpa [Recount.addrWire,tokens,List.reverse_append,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
theorem collect (xs tail:List ℕ) (save count:List Bool) (v:Reg):
    ∃ z,Ticks (TM2.step machine) (xs.flatMap Recount.addrWire).length
      (cfg (some .marker) v (xs.flatMap Recount.addrWire++UnaryRecordLookup.wire tail) save count)
      (cfg (some .marker) z (UnaryRecordLookup.wire tail) ((xs.flatMap Recount.addrWire).reverse++save) (tokens xs.length++count)):=by
  induction xs generalizing save count v with
  | nil=>exact ⟨v,.nil _⟩
  | cons a xs ih=>
    obtain ⟨z,h⟩:=ih ((Recount.addrWire a).reverse++save) (false::count) (some true)
    have hp:tokens xs.length++false::count=tokens (a::xs).length++count:=by
      change List.replicate xs.length false++([false]++count)=List.replicate (xs.length+1) false++count
      rw [←List.append_assoc,←show List.replicate 1 false=[false] from rfl,←List.replicate_add]
    refine ⟨z,?_⟩
    have hh:=ticks_join (one_record a (xs.flatMap Recount.addrWire++UnaryRecordLookup.wire tail) save count v) h
    convert hh using 1 <;> simp [hp,List.flatMap_cons,List.reverse_append,List.append_assoc,Recount.addrWire,List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] ; omega
set_option linter.unusedSimpArgs false in
theorem restore_run (s save count:List Bool) (v:Reg):
    Ticks (TM2.step machine) (save.length+2) (cfg (some .restore) v s save count)
      (cfg none none (save.reverse++s) [] count):=by
  induction save generalizing s v with
  | nil=>
    have h:TM2.step machine (cfg (some .restore) v s [] count)=some (cfg (some .done) none s [] count):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    exact .cons h (.cons rfl (.nil _))
  | cons a xs ih=>
    have h:TM2.step machine (cfg (some .restore) v s (a::xs) count)=some (cfg (some .restore) (some a) (a::s) xs count):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (a::s) (some a))
theorem encoded_count (xs:List ℕ) (v:Reg):
    Ticks (TM2.step machine) (2*(UnaryRecordLookup.wire xs).length+2)
      (cfg (some .marker) v (UnaryRecordLookup.wire xs) [] [])
      (cfg none none (UnaryRecordLookup.wire xs) [] (tokens xs.length)):=by
  obtain ⟨z,h⟩:=collect xs [] [] [] v
  simp only [UnaryRecordLookup.wire,List.flatMap_nil,List.nil_append,List.append_nil] at h
  have h0:TM2.step machine (cfg (some .marker) z [false] (xs.flatMap Recount.addrWire).reverse (tokens xs.length))=some (cfg (some .restore) (some false) [] (false::(xs.flatMap Recount.addrWire).reverse) (tokens xs.length)):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update];funext k;cases k <;> rfl
  have h1:=restore_run [] (false::(xs.flatMap Recount.addrWire).reverse) (tokens xs.length) (some false)
  simp only [List.length_cons,List.length_reverse,List.reverse_cons,List.reverse_reverse,List.append_nil] at h1
  have ht:=ticks_join (ticks_join h (ticks_one h0)) h1
  convert ht using 1 <;> simp [UnaryRecordLookup.wire,List.length_append,Nat.add_comm,Nat.add_left_comm] ; omega
end SharpSparseBases.Algorithm.Binary.GridRankCount
