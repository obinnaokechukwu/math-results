module
public import SharpSparseBases.AlgorithmMachineStackLinker
public import SharpSparseBases.AlgorithmRowTrim
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridTrimMask
open Turing CountedStackCompiler ConditionalTM2
inductive Bank | input | quota | spent | saved | temp | out
deriving DecidableEq, Fintype, Repr
inductive Phase | scan | quota (ok:Bool) | restore (ok:Bool) | emit (ok:Bool) | done
deriving DecidableEq, Fintype, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg

def go (p:Phase):Stmt:=.goto fun _=>p
def pop (b:Bank) (q:Stmt):Stmt:=.pop b (fun _ x=>x) q
def put (b:Bank) (q:Stmt):Stmt:=.push b (fun r=>r.getD false) q
def putBit (b:Bank) (v:Bool) (q:Stmt):Stmt:=.push b (fun _=>v) q

def machine : Phase→Stmt
  | .scan=>pop .input (.branch Option.isSome
      (put .saved (.branch (fun r=>r.getD false)
        (pop .quota (.branch Option.isSome
          (put .spent (putBit .temp true (go .scan)))
          (putBit .temp false (go .scan))))
        (putBit .temp false (go .scan))))
      (.peek .quota (fun _ v=>v) (.goto fun r=>.quota (!r.isSome))))
  | .quota ok=>pop .spent (.branch Option.isSome (put .quota (go (.quota ok))) (go (.restore ok)))
  | .restore ok=>pop .saved (.branch Option.isSome (put .input (go (.restore ok))) (go (.emit ok)))
  | .emit ok=>pop .temp (.branch Option.isSome
      (.push .out (fun r=>ok && r.getD false) (go (.emit ok))) (go .done))
  | .done=>.halt

def owners (input quota spent saved temp out:List Bool):Bank→List Bool
  | .input=>input | .quota=>quota | .spent=>spent | .saved=>saved | .temp=>temp | .out=>out
def cfg (q:Option Phase) (v:Reg) (input quota spent saved temp out:List Bool):Cfg:=
  ⟨q,v,owners input quota spent saved temp out⟩
abbrev tokens (n:ℕ):=List.replicate n false

def takeMask : ℕ→List Bool→List Bool
  | _,[]=>[]
  | n,false::xs=>false::takeMask n xs
  | 0,true::xs=>false::takeMask 0 xs
  | n+1,true::xs=>true::takeMask n xs

def remaining : ℕ→List Bool→ℕ
  | n,[]=>n
  | n,false::xs=>remaining n xs
  | n,true::xs=>remaining (n-1) xs

def mask (n:ℕ) (xs:List Bool):List Bool :=
  (takeMask n xs).map (fun b=>decide (remaining n xs=0) && b)

theorem remaining_eq (n:ℕ) (xs:List Bool):remaining n xs=n-xs.count true:=by
  induction xs generalizing n with
  | nil=>simp [remaining]
  | cons x xs ih=>
    cases x <;> simp [remaining,ih,Nat.sub_sub,Nat.add_comm]
theorem mask_length (n:ℕ) (xs:List Bool):(takeMask n xs).length=xs.length:=by
  induction xs generalizing n with
  | nil=>rfl
  | cons x xs ih=>cases x <;> cases n <;> simp [takeMask,ih]

theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p <;> simp [machine,pop,put,putBit,go,stackCalls]

set_option linter.unusedSimpArgs false in
theorem scan_false (xs quota spent saved temp out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .scan) v (false::xs) quota spent saved temp out)=
      some (cfg (some .scan) (some false) xs quota spent (false::saved) (false::temp) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,putBit,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem scan_true_empty (xs spent saved temp out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .scan) v (true::xs) [] spent saved temp out)=
      some (cfg (some .scan) none xs [] spent (true::saved) (false::temp) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,putBit,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem scan_true_some (xs quota spent saved temp out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .scan) v (true::xs) (false::quota) spent saved temp out)=
      some (cfg (some .scan) (some false) xs quota (false::spent) (true::saved) (true::temp) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,putBit,Function.update]
  funext k;cases k <;> rfl

theorem scan_run (xs:List Bool) (n:ℕ) (spent saved temp out:List Bool) (v:Reg):
    ∃ r,Ticks (TM2.step machine) xs.length
      (cfg (some .scan) v xs (tokens n) spent saved temp out)
      (cfg (some .scan) r [] (tokens (remaining n xs)) (tokens (n-remaining n xs)++spent)
        (xs.reverse++saved) ((takeMask n xs).reverse++temp) out) := by
  induction xs generalizing n spent saved temp v with
  | nil=>exact ⟨v,by simp [remaining,takeMask];exact .nil _⟩
  | cons x xs ih=>
    cases x with
    | false=>
      obtain ⟨r,hr⟩:=ih n spent (false::saved) (false::temp) (some false)
      exact ⟨r,by simpa [remaining,takeMask,List.reverse_cons,List.append_assoc] using
        Ticks.cons (scan_false xs (tokens n) spent saved temp out v) hr⟩
    | true=>
      cases n with
      | zero=>
        obtain ⟨r,hr⟩:=ih 0 spent (true::saved) (false::temp) none
        exact ⟨r,by simpa [remaining,takeMask,List.reverse_cons,List.append_assoc] using
          Ticks.cons (scan_true_empty xs spent saved temp out v) hr⟩
      | succ n=>
        obtain ⟨r,hr⟩:=ih n (false::spent) (true::saved) (true::temp) (some false)
        have hn:remaining n xs≤n:=by rw [remaining_eq];omega
        have he:n+1-remaining n xs=(n-remaining n xs)+1:=by omega
        have hsp:tokens (n-remaining n xs)++false::spent=tokens ((n-remaining n xs)+1)++spent:=by
          rw [←show ([false]:List Bool)++spent=false::spent from rfl,←List.append_assoc]
          change List.replicate (n-remaining n xs) false++List.replicate 1 false++spent=_
          rw [List.replicate_append_replicate]
        rw [hsp] at hr
        refine ⟨r,?_⟩
        simpa [remaining,takeMask,List.reverse_cons,List.append_assoc,he,tokens,List.replicate_succ] using
          Ticks.cons (scan_true_some xs (tokens n) spent saved temp out v) hr

theorem scan_end (quota spent saved temp out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .scan) v [] quota spent saved temp out)=
      some (cfg (some (.quota quota.isEmpty)) quota.head? [] quota spent saved temp out):=by
  cases quota <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,putBit]

set_option linter.unusedSimpArgs false in
theorem quota_step (x:Bool) (quota spent saved temp out:List Bool) (ok:Bool) (v:Reg):
    TM2.step machine (cfg (some (.quota ok)) v [] quota (x::spent) saved temp out)=
      some (cfg (some (.quota ok)) (some x) [] (x::quota) spent saved temp out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,Function.update]
  funext k;cases k <;> rfl

theorem quota_run (quota spent saved temp out:List Bool) (ok:Bool) (v:Reg):
    Ticks (TM2.step machine) (spent.length+1)
      (cfg (some (.quota ok)) v [] quota spent saved temp out)
      (cfg (some (.restore ok)) none [] (spent.reverse++quota) [] saved temp out) := by
  induction spent generalizing quota v with
  | nil=>simp only [List.length_nil,List.reverse_nil,List.nil_append];exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put])
  | cons x xs ih=>
    have ht:=ih (x::quota) (some x)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons (quota_step x quota xs saved temp out ok v) ht

set_option linter.unusedSimpArgs false in
theorem row_step (x:Bool) (input quota saved temp out:List Bool) (ok:Bool) (v:Reg):
    TM2.step machine (cfg (some (.restore ok)) v input quota [] (x::saved) temp out)=
      some (cfg (some (.restore ok)) (some x) (x::input) quota [] saved temp out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,Function.update]
  funext k;cases k <;> rfl

theorem row_run (input quota saved temp out:List Bool) (ok:Bool) (v:Reg):
    Ticks (TM2.step machine) (saved.length+1)
      (cfg (some (.restore ok)) v input quota [] saved temp out)
      (cfg (some (.emit ok)) none (saved.reverse++input) quota [] [] temp out) := by
  induction saved generalizing input v with
  | nil=>simp only [List.length_nil,List.reverse_nil,List.nil_append];exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put])
  | cons x xs ih=>
    have ht:=ih (x::input) (some x)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons (row_step x input quota xs temp out ok v) ht

set_option linter.unusedSimpArgs false in
theorem emit_step (x:Bool) (input quota temp out:List Bool) (ok:Bool) (v:Reg):
    TM2.step machine (cfg (some (.emit ok)) v input quota [] [] (x::temp) out)=
      some (cfg (some (.emit ok)) (some x) input quota [] [] temp ((ok&&x)::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,Function.update]
  funext k;cases k <;> rfl

theorem emit_run (input quota temp out:List Bool) (ok:Bool) (v:Reg):
    Ticks (TM2.step machine) (temp.length+2)
      (cfg (some (.emit ok)) v input quota [] [] temp out)
      (cfg none none input quota [] [] [] (temp.reverse.map (fun b=>ok&&b)++out)) := by
  induction temp generalizing out v with
  | nil=>
    have h₁:TM2.step machine (cfg (some (.emit ok)) v input quota [] [] [] out)=
        some (cfg (some .done) none input quota [] [] [] out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop]
    have h₂:TM2.step machine (cfg (some .done) none input quota [] [] [] out)=
        some (cfg none none input quota [] [] [] out):=rfl
    simpa using ticks_join (ticks_one h₁) (ticks_one h₂)
  | cons x xs ih=>
    have hh:=ih ((ok&&x)::out) (some x)
    simpa [List.reverse_cons,List.map_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons (emit_step x input quota xs out ok v) hh

theorem encoded_trim (n:ℕ) (xs:List Bool):
    Ticks (TM2.step machine) (3*xs.length+(n-remaining n xs)+5)
      (cfg (some .scan) none xs (tokens n) [] [] [] [])
      (cfg none none xs (tokens n) [] [] [] (mask n xs)) := by
  obtain ⟨r,h₁⟩:=scan_run xs n [] [] [] [] none
  simp only [List.append_nil] at h₁
  let left:=remaining n xs
  let ok:=decide (left=0)
  have hb:(tokens left).isEmpty=ok:=by
    change (tokens (remaining n xs)).isEmpty=decide (remaining n xs=0)
    generalize remaining n xs=k
    cases k <;> rfl
  have h₂:=ticks_one (scan_end (tokens left) (tokens (n-left)) xs.reverse (takeMask n xs).reverse [] r)
  rw [hb] at h₂
  have h₃:=quota_run (tokens left) (tokens (n-left)) xs.reverse (takeMask n xs).reverse [] ok (tokens left).head?
  have hleft:left≤n:=by dsimp [left];rw [remaining_eq];omega
  have hquota:(tokens (n-left)).reverse++tokens left=tokens n:=by
    simp only [tokens,List.reverse_replicate,List.replicate_append_replicate]
    rw [Nat.sub_add_cancel hleft]
  rw [hquota] at h₃
  have h₄:=row_run [] (tokens n) xs.reverse (takeMask n xs).reverse [] ok none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₄
  have h₅:=emit_run xs (tokens n) (takeMask n xs).reverse [] ok none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,mask_length] at h₅
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅
  simp only [tokens,List.length_replicate] at ht
  convert ht using 1
  · omega
  · rfl

end SharpSparseBases.Algorithm.Binary.GridTrimMask
