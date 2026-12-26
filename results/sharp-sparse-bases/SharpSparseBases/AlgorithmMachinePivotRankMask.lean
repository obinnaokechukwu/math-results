module
public import SharpSparseBases.AlgorithmMachineAxisOneHot
public import SharpSparseBases.AlgorithmMachinePivotColumnMarkSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRankMask
open Turing CountedStackCompiler ConditionalTM2
inductive Bank | rank | cap | rev | out
deriving DecidableEq,Repr,Fintype
inductive Phase | low | high | drain | done
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine (invert:Bool):Phase→Stmt
 | .low=>.pop .rank (fun _ b=>b) (.branch Option.isSome
      (.pop .cap (fun _ b=>b) (.push .rev (fun _=>invert) (go .low)))
      (.push .rev (fun _=>!invert) (go .high)))
 | .high=>.pop .cap (fun _ b=>b) (.branch Option.isSome
      (.push .rev (fun _=>invert) (go .high)) (go .drain))
 | .drain=>.pop .rev (fun _ b=>b) (.branch Option.isSome (.push .out (fun b=>b.getD false) (go .drain)) (go .done))
 | .done=>.load (fun _=>none) .halt
def cfg (p:Option Phase) (v:Register) (rank cap rev out:List Bool):Cfg:=⟨p,v,fun
 | .rank=>rank | .cap=>cap | .rev=>rev | .out=>out⟩
def word (invert:Bool) (lo hi:ℕ):List Bool:=List.replicate lo invert++[!invert]++List.replicate hi invert
theorem stack_calls (b:Bool) (p:Phase):stackCalls (machine b p)≤3:=by cases p <;> cases b <;> decide
set_option linter.unusedSimpArgs false in
theorem lowRun (b:Bool) (n m:ℕ) (rev out:List Bool) (v:Register):
 ∃r,Ticks (TM2.step (machine b)) n
 (cfg (some .low) v (List.replicate n false) (List.replicate (n+m) false) rev out)
 (cfg (some .low) r [] (List.replicate m false) (List.replicate n b++rev) out):=by
 induction n generalizing rev v with
 | zero=>exact ⟨v,by simpa using (Ticks.nil (cfg (some .low) v [] (List.replicate m false) rev out))⟩
 | succ n ih=>
   have h: TM2.step (machine b) (cfg (some .low) v (false::List.replicate n false) (false::List.replicate (n+m) false) rev out)=
    some (cfg (some .low) (some false) (List.replicate n false) (List.replicate (n+m) false) (b::rev) out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,go,Function.update];funext j;cases j <;> rfl
   obtain ⟨r,hr⟩:=ih (b::rev) (some false)
   have he:List.replicate n b++b::rev=List.replicate (n+1) b++rev:=by rw [List.replicate_succ',List.append_assoc];rfl
   rw [he] at hr
   exact ⟨r,by simpa [Nat.succ_add,List.replicate_succ,Nat.add_comm] using Ticks.cons h hr⟩
set_option linter.unusedSimpArgs false in
theorem highRun (b:Bool) (m:ℕ) (rev out:List Bool) (v:Register):
 ∃r,Ticks (TM2.step (machine b)) m
 (cfg (some .high) v [] (List.replicate m false) rev out)
 (cfg (some .high) r [] [] (List.replicate m b++rev) out):=by
 induction m generalizing rev v with
 | zero=>exact ⟨v,.nil _⟩
 | succ m ih=>
   have h:TM2.step (machine b) (cfg (some .high) v [] (false::List.replicate m false) rev out)=
    some (cfg (some .high) (some false) [] (List.replicate m false) (b::rev) out):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,go,Function.update];funext j;cases j <;> rfl
   obtain ⟨r,hr⟩:=ih (b::rev) (some false)
   have he:List.replicate m b++b::rev=List.replicate (m+1) b++rev:=by rw [List.replicate_succ',List.append_assoc];rfl
   rw [he] at hr
   exact ⟨r,by simpa [List.replicate_succ,Nat.add_comm] using Ticks.cons h hr⟩
set_option linter.unusedSimpArgs false in
theorem drainRun (b:Bool) (rev out:List Bool) (v:Register):
 ∃r,Ticks (TM2.step (machine b)) rev.length (cfg (some .drain) v [] [] rev out)
 (cfg (some .drain) r [] [] [] (rev.reverse++out)):=by
 induction rev generalizing out v with
 | nil=>exact ⟨v,.nil _⟩
 | cons x xs ih=>
   have h:TM2.step (machine b) (cfg (some .drain) v [] [] (x::xs) out)=some (cfg (some .drain) (some x) [] [] xs (x::out)):=by
     simp [TM2.step,TM2.stepAux,machine,cfg,go,Function.update];funext j;cases j <;> rfl
   obtain ⟨r,hr⟩:=ih (x::out) (some x)
   exact ⟨r,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h hr⟩
set_option linter.unusedSimpArgs false in
theorem encoded (b:Bool) (lo hi:ℕ) (out:List Bool) (v:Register):
 Ticks (TM2.step (machine b)) (2*(lo+hi)+5)
  (cfg (some .low) v (List.replicate lo false) (List.replicate (lo+hi) false) [] out)
  (cfg none none [] [] [] (word b lo hi++out)):=by
 obtain ⟨r,h1⟩:=lowRun b lo hi [] out v
 simp only [List.append_nil] at h1
 have h2:TM2.step (machine b) (cfg (some .low) r [] (List.replicate hi false) (List.replicate lo b) out)=
   some (cfg (some .high) none [] (List.replicate hi false) ((!b)::List.replicate lo b) out):=by
   simp [TM2.step,TM2.stepAux,machine,cfg,go,Function.update];funext j;cases j <;> rfl
 obtain ⟨s,h3⟩:=highRun b hi ((!b)::List.replicate lo b) out none
 let rev:=List.replicate hi b++(!b)::List.replicate lo b
 have h4:TM2.step (machine b) (cfg (some .high) s [] [] rev out)=
   some (cfg (some .drain) none [] [] rev out):=by simp [TM2.step,TM2.stepAux,machine,cfg,go,Function.update]
 obtain ⟨t,h5⟩:=drainRun b rev out none
 have h6:TM2.step (machine b) (cfg (some .drain) t [] [] [] (rev.reverse++out))=
   some (cfg (some .done) none [] [] [] (rev.reverse++out)):=by simp [TM2.step,TM2.stepAux,machine,cfg,go,Function.update]
 have h7:TM2.step (machine b) (cfg (some .done) none [] [] [] (rev.reverse++out))=
   some (cfg none none [] [] [] (rev.reverse++out)):=rfl
 have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 (ticks_one h2)) h3) (ticks_one h4)) h5) (ticks_one h6)) (ticks_one h7)
 have hl:rev.length=hi+1+lo:=by simp [rev];omega
 have hw:rev.reverse=word b lo hi:=by simp [rev,word,List.reverse_append,List.append_assoc]
 rw [hl,hw] at h
 convert h using 1; omega

theorem encoded_rank {N:ℕ} (p:Fin N) (b:Bool) (out:List Bool) (v:Register):
 Ticks (TM2.step (machine b)) (2*(N-1)+5)
  (cfg (some .low) v (List.replicate p.val false) (List.replicate (N-1) false) [] out)
  (cfg none none [] [] [] (word b p.val (N-p.val-1)++out)):=by
 have he:p.val+(N-p.val-1)=N-1:=by have :=p.isLt;omega
 simpa only [he] using encoded b p.val (N-p.val-1) out v
theorem onehot {N:ℕ} (p:Fin N):
 word false p.val (N-p.val-1)=Bitmap.mask ({p}:Finset (Fin N)):=PivotColumnMarkLoop.onehot_exact p
theorem eligible {N:ℕ} (p:Fin N):
 word true p.val (N-p.val-1)=List.ofFn (fun x:Fin N=>decide (x≠p)):=by
 have h:word true p.val (N-p.val-1)=(word false p.val (N-p.val-1)).map (!·):=by simp [word]
 rw [h,onehot]
 simp [Bitmap.mask,List.map_ofFn,Function.comp_def]
end SharpSparseBases.Algorithm.Binary.PivotRankMask
