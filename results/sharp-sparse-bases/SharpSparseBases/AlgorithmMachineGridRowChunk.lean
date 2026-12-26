module
public import SharpSparseBases.AlgorithmMachineStackLinker
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRowChunk
open Turing ConditionalTM2 CountedStackCompiler
inductive Bank | source | count | used | rev | out deriving DecidableEq,Fintype
inductive Phase | take | restore | done deriving DecidableEq,Fintype,Inhabited
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def machine : Phase→Stmt
 | .take=>.pop .count (fun _ x=>x) (.branch Option.isSome
   (.push .used (fun _=>false) (.pop .source (fun _ x=>x) (.push .rev (fun x=>x.getD false) (.goto fun _=>.take))))
   (.goto fun _=>.restore))
 | .restore=>.pop .rev (fun _ x=>x) (.branch Option.isSome
   (.push .out (fun x=>x.getD false) (.pop .used (fun r _=>r) (.push .count (fun _=>false) (.goto fun _=>.restore))))
   (.goto fun _=>.done))
 | .done=>.halt
def tokens (n:ℕ):List Bool:=List.replicate n false
def owners (s count used rev out:List Bool):Bank→List Bool
 | .source=>s | .count=>count | .used=>used | .rev=>rev | .out=>out
def cfg (p:Option Phase) (v:Reg) (s count used rev out:List Bool):Cfg:=⟨p,v,owners s count used rev out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by cases p <;> decide
set_option linter.unusedSimpArgs false in
theorem take_step (a:Bool) (s count used rev out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .take) v (a::s) (false::count) used rev out)=some (cfg (some .take) (some a) s count (false::used) (a::rev) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl
theorem take_run (xs tail used rev out:List Bool) (v:Reg):
    ∃ z,Ticks (TM2.step machine) xs.length (cfg (some .take) v (xs++tail) (tokens xs.length) used rev out)
      (cfg (some .take) z tail [] (tokens xs.length++used) (xs.reverse++rev) out):=by
  induction xs generalizing v used rev with
  | nil=>exact ⟨v,by simp [tokens];exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (false::used) (x::rev) (some x)
    have he:tokens (List.length (x::xs))=false::tokens xs.length:=by simp [tokens,List.replicate_succ]
    have he':tokens xs.length++false::used=tokens (List.length (x::xs))++used:=by
      change List.replicate xs.length false++([false]++_)=(List.replicate (xs.length+1) false)++_
      rw [←List.append_assoc,←show List.replicate 1 false=[false] from rfl,←List.replicate_add]
    rw [he'] at h
    exact ⟨z,by rw [he];simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,tokens,List.replicate_succ] using ticks_join (ticks_one (take_step x (xs++tail) (tokens xs.length) used rev out v)) h⟩
set_option linter.unusedSimpArgs false in
theorem restore_step (a:Bool) (s count used rev out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .restore) v s count (false::used) (a::rev) out)=some (cfg (some .restore) (some a) s (false::count) used rev (a::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl
theorem restore_run (s count rev out:List Bool) (v:Reg):
    ∃ z,Ticks (TM2.step machine) rev.length (cfg (some .restore) v s count (tokens rev.length) rev out)
      (cfg (some .restore) z s (tokens rev.length++count) [] [] (rev.reverse++out)):=by
  induction rev generalizing v count out with
  | nil=>exact ⟨v,by simp [tokens];exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,h⟩:=ih (false::count) (x::out) (some x)
    have he:tokens (List.length (x::xs))=false::tokens xs.length:=by simp [tokens,List.replicate_succ]
    have he':tokens xs.length++false::count=tokens (List.length (x::xs))++count:=by
      change List.replicate xs.length false++([false]++_)=(List.replicate (xs.length+1) false)++_
      rw [←List.append_assoc,←show List.replicate 1 false=[false] from rfl,←List.replicate_add]
    rw [he'] at h
    exact ⟨z,by rw [he];simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,tokens,List.replicate_succ] using ticks_join (ticks_one (restore_step x s count (tokens xs.length) xs out v)) h⟩
set_option linter.unusedSimpArgs false in
theorem encoded (xs tail out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (2*xs.length+3) (cfg (some .take) v (xs++tail) (tokens xs.length) [] [] out)
       (cfg none none tail (tokens xs.length) [] [] (xs++out)):=by
  obtain ⟨z,h⟩:=take_run xs tail [] [] out v
  simp only [List.append_nil] at h
  have h1:TM2.step machine (cfg (some .take) z tail [] (tokens xs.length) xs.reverse out)=some (cfg (some .restore) none tail [] (tokens xs.length) xs.reverse out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  obtain ⟨z',h'⟩:=restore_run tail [] xs.reverse out none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h'
  have h2:TM2.step machine (cfg (some .restore) z' tail (tokens xs.length) [] [] (xs++out))=some (cfg (some .done) none tail (tokens xs.length) [] [] (xs++out)):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  have h3:TM2.step machine (cfg (some .done) none tail (tokens xs.length) [] [] (xs++out))=some (cfg none none tail (tokens xs.length) [] [] (xs++out)):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  have he:=ticks_join (ticks_join (ticks_join (ticks_join h (ticks_one h1)) h') (ticks_one h2)) (ticks_one h3)
  convert he using 1;omega
end SharpSparseBases.Algorithm.Binary.GridRowChunk
