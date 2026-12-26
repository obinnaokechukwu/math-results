module
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRetainMask
open Turing CountedStackCompiler ConditionalTM2
inductive Bank | input | front | back | saved | revMask | reset | out
deriving DecidableEq,Fintype,Repr
inductive Phase | scan | cell (seen:Bool) | cycle | resetFront | resetBack | resetMove | restore | emit | done | error
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def go (q:Phase):Stmt:=.goto fun _=>q
def pop (b:Bank) (q:Stmt):Stmt:=.pop b (fun _ x=>x) q
def put (b:Bank) (q:Stmt):Stmt:=.push b (fun r=>r.getD false) q
def putBit (b:Bank) (v:Bool) (q:Stmt):Stmt:=.push b (fun _=>v) q
def machine:Phase→Stmt
  | .scan=>.peek .input (fun _ x=>x) (.branch Option.isSome
      (pop .front (.branch Option.isSome (.goto fun r=>.cell (r.getD false)) (go .cycle)))
      (go .resetFront))
  | .cell seen=>pop .input (.branch Option.isSome
      (put .saved (.push .back (fun r=>seen||r.getD false)
        (.push .revMask (fun r=> !seen&&r.getD false) (go .scan)))) (go .error))
  | .cycle=>pop .back (.branch Option.isSome (put .front (go .cycle)) (go .scan))
  | .resetFront=>pop .front (.branch Option.isSome (putBit .reset false (go .resetFront)) (go .resetBack))
  | .resetBack=>pop .back (.branch Option.isSome (putBit .reset false (go .resetBack)) (go .resetMove))
  | .resetMove=>pop .reset (.branch Option.isSome (put .front (go .resetMove)) (go .restore))
  | .restore=>pop .saved (.branch Option.isSome (put .input (go .restore)) (go .emit))
  | .emit=>pop .revMask (.branch Option.isSome (put .out (go .emit)) (go .done))
  | .done|.error=>.halt
def owners (input front back saved revMask reset out:List Bool):Bank→List Bool
  | .input=>input | .front=>front | .back=>back | .saved=>saved | .revMask=>revMask
  | .reset=>reset | .out=>out
def cfg (q:Option Phase) (r:Reg) (input front back saved revMask reset out:List Bool):Cfg:=
  ⟨q,r,owners input front back saved revMask reset out⟩

def retained (seen raw:List Bool):List Bool:=List.zipWith (fun b x=> !b&&x) seen raw
def covered (seen raw:List Bool):List Bool:=List.zipWith (·||·) seen raw
def retainBlocks (seen:List Bool):List (List Bool)→List Bool
  | []=>[]
  | row::rows=>retained seen row++retainBlocks (covered seen row) rows

theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p <;> simp [machine,stackCalls,go,pop,put,putBit]

set_option linter.unusedSimpArgs false in
theorem scan_step (v:Reg) (x b:Bool) (xs front back saved revMask reset out:List Bool):
    TM2.step machine (cfg (some .scan) v (x::xs) (b::front) back saved revMask reset out)=
      some (cfg (some (.cell b)) (some b) (x::xs) front back saved revMask reset out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,putBit,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem cell_step (x b:Bool) (xs front back saved revMask reset out:List Bool):
    TM2.step machine (cfg (some (.cell b)) (some b) (x::xs) front back saved revMask reset out)=
      some (cfg (some .scan) (some x) xs front ((b||x)::back) (x::saved) ((!b&&x)::revMask) reset out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,putBit,Function.update]
  funext k;cases k <;> rfl

theorem block_run (raw seen tail back saved revMask reset out:List Bool) (h:raw.length=seen.length) (v:Reg):
    ∃ r,Ticks (TM2.step machine) (2*raw.length)
      (cfg (some .scan) v (raw++tail) seen back saved revMask reset out)
      (cfg (some .scan) r tail [] ((covered seen raw).reverse++back) (raw.reverse++saved)
        ((retained seen raw).reverse++revMask) reset out) := by
  induction raw generalizing seen back saved revMask v with
  | nil=>
    have he:seen=[]:=List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst seen
    exact ⟨v,by simp [covered,retained];exact .nil _⟩
  | cons x xs ih=>
    cases seen with
    | nil=>simp at h
    | cons b bs=>
      have hh:xs.length=bs.length:=by simpa using h
      obtain ⟨r,hr⟩:=ih bs ((b||x)::back) (x::saved) ((!b&&x)::revMask) hh (some x)
      have h₁:=ticks_one (scan_step v x b (xs++tail) bs back saved revMask reset out)
      have h₂:=ticks_one (cell_step x b (xs++tail) bs back saved revMask reset out)
      refine ⟨r,?_⟩
      simpa [covered,retained,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_join h₁ h₂) hr

set_option linter.unusedSimpArgs false in
theorem cycle_step (x:Bool) (input front back saved revMask reset out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .cycle) v input front (x::back) saved revMask reset out)=
      some (cfg (some .cycle) (some x) input (x::front) back saved revMask reset out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,Function.update]
  funext k;cases k <;> rfl

theorem cycle_run (input front back saved revMask reset out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (back.length+1) (cfg (some .cycle) v input front back saved revMask reset out)
      (cfg (some .scan) none input (back.reverse++front) [] saved revMask reset out) := by
  induction back generalizing front v with
  | nil=>simp only [List.length_nil,List.reverse_nil,List.nil_append];exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put])
  | cons x xs ih=>
    have hh:=ih (x::front) (some x)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons (cycle_step x input front xs saved revMask reset out v) hh

theorem covered_length (seen raw:List Bool) (h:seen.length=raw.length):
    (covered seen raw).length=seen.length:=by
  simp [covered,List.length_zipWith,h]

theorem scan_cycle (x:Bool) (xs back saved revMask reset out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .scan) v (x::xs) [] back saved revMask reset out)=
      some (cfg (some .cycle) none (x::xs) [] back saved revMask reset out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop]

theorem scan_end (front back saved revMask reset out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .scan) v [] front back saved revMask reset out)=
      some (cfg (some .resetFront) none [] front back saved revMask reset out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop]

def finalSeen (seen:List Bool) (rows:List (List Bool)):List Bool:=rows.foldl covered seen

theorem finalSeen_length (seen:List Bool) (rows:List (List Bool)) (h:∀r∈rows,r.length=seen.length):
    (finalSeen seen rows).length=seen.length:=by
  induction rows generalizing seen with
  | nil=>rfl
  | cons row rows ih=>
    change (finalSeen (covered seen row) rows).length=seen.length
    have he:=covered_length seen row (h row (by simp)).symm
    rw [ih,he]
    intro r hr
    rw [he];exact h r (by simp [hr])

theorem blocks_run (seen:List Bool) (rows:List (List Bool)) (n:ℕ)
    (hN:0<n) (hseen:seen.length=n) (hrow:∀r∈rows,r.length=n) (hne:rows≠[])
    (saved revMask reset out:List Bool) (v:Reg):
    ∃ r,Ticks (TM2.step machine) (2*rows.flatten.length+(rows.length-1)*(n+2))
      (cfg (some .scan) v rows.flatten seen [] saved revMask reset out)
      (cfg (some .scan) r [] [] (finalSeen seen rows).reverse
        (rows.flatten.reverse++saved) ((retainBlocks seen rows).reverse++revMask) reset out) := by
  induction rows generalizing seen saved revMask v with
  | nil=>nomatch hne rfl
  | cons row rows ih=>
    have hlen:row.length=n:=hrow row (by simp)
    obtain ⟨r,h₁⟩:=block_run row seen rows.flatten [] saved revMask reset out (hlen.trans hseen.symm) v
    simp only [List.append_nil] at h₁
    cases rows with
    | nil=>
      refine ⟨r,?_⟩
      simpa [finalSeen,retainBlocks] using h₁
    | cons next rest=>
      have hnext:next.length=n:=hrow next (by simp)
      have htail:∀r∈next::rest,r.length=n:=fun u hu=>hrow u (by simp [hu])
      have he:(covered seen row).length=n:=(covered_length seen row (hseen.trans hlen.symm)).trans hseen
      have hflat:(next::rest).flatten≠[]:=by
        intro hh
        have hlen' : (next::rest).flatten.length=next.length+rest.flatten.length:=by simp
        rw [hh,List.length_nil,hnext] at hlen'
        omega
      cases hT:(next::rest).flatten with
      | nil=>exact False.elim (hflat hT)
      | cons x xs=>
        have h₂:=ticks_one (scan_cycle x xs (covered seen row).reverse (row.reverse++saved)
          ((retained seen row).reverse++revMask) reset out r)
        rw [←hT] at h₂
        have h₃:=cycle_run (next::rest).flatten [] (covered seen row).reverse (row.reverse++saved)
          ((retained seen row).reverse++revMask) reset out none
        simp only [List.reverse_reverse,List.append_nil,List.length_reverse,he] at h₃
        obtain ⟨z,h₄⟩:=ih (covered seen row) he htail (List.cons_ne_nil _ _) (row.reverse++saved)
          ((retained seen row).reverse++revMask) none
        have ht:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄
        refine ⟨z,?_⟩
        simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.add_sub_cancel_right,retainBlocks,
          List.reverse_append,List.append_assoc,finalSeen,List.foldl_cons] at ht ⊢
        convert ht using 1
        simp [Nat.add_mul,Nat.mul_add]
        omega

def tokens (n:ℕ):List Bool:=List.replicate n false

set_option linter.unusedSimpArgs false in
theorem resetFront_step (x:Bool) (front back saved revMask reset out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .resetFront) v [] (x::front) back saved revMask reset out)=
      some (cfg (some .resetFront) (some x) [] front back saved revMask (false::reset) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,putBit,Function.update]
  funext k;cases k <;> rfl

theorem resetFront_run (front back saved revMask reset out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (front.length+1) (cfg (some .resetFront) v [] front back saved revMask reset out)
      (cfg (some .resetBack) none [] [] back saved revMask (tokens front.length++reset) out) := by
  induction front generalizing reset v with
  | nil=>simp only [List.length_nil,tokens,List.replicate_zero,List.nil_append];exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop])
  | cons x xs ih=>
    have hh:=ih (false::reset) (some x)
    have he:tokens xs.length++false::reset=tokens (xs.length+1)++reset:=by
      rw [←show ([false]:List Bool)++reset=false::reset from rfl,←List.append_assoc]
      change List.replicate xs.length false++List.replicate 1 false++reset=_
      rw [List.replicate_append_replicate]
      rfl
    rw [he] at hh
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons (resetFront_step x xs back saved revMask reset out v) hh

set_option linter.unusedSimpArgs false in
theorem resetBack_step (x:Bool) (back saved revMask reset out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .resetBack) v [] [] (x::back) saved revMask reset out)=
      some (cfg (some .resetBack) (some x) [] [] back saved revMask (false::reset) out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,putBit,Function.update]
  funext k;cases k <;> rfl

theorem resetBack_run (back saved revMask reset out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (back.length+1) (cfg (some .resetBack) v [] [] back saved revMask reset out)
      (cfg (some .resetMove) none [] [] [] saved revMask (tokens back.length++reset) out) := by
  induction back generalizing reset v with
  | nil=>simp only [List.length_nil,tokens,List.replicate_zero,List.nil_append];exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop])
  | cons x xs ih=>
    have hh:=ih (false::reset) (some x)
    have he:tokens xs.length++false::reset=tokens (xs.length+1)++reset:=by
      rw [←show ([false]:List Bool)++reset=false::reset from rfl,←List.append_assoc]
      change List.replicate xs.length false++List.replicate 1 false++reset=_
      rw [List.replicate_append_replicate]
      rfl
    rw [he] at hh
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons (resetBack_step x xs saved revMask reset out v) hh

set_option linter.unusedSimpArgs false in
theorem resetMove_step (x:Bool) (front saved revMask reset out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .resetMove) v [] front [] saved revMask (x::reset) out)=
      some (cfg (some .resetMove) (some x) [] (x::front) [] saved revMask reset out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,Function.update]
  funext k;cases k <;> rfl

theorem resetMove_run (front saved revMask reset out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (reset.length+1) (cfg (some .resetMove) v [] front [] saved revMask reset out)
      (cfg (some .restore) none [] (reset.reverse++front) [] saved revMask [] out) := by
  induction reset generalizing front v with
  | nil=>simp only [List.length_nil,List.reverse_nil,List.nil_append];exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop])
  | cons x xs ih=>
    have hh:=ih (x::front) (some x)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons (resetMove_step x front saved revMask xs out v) hh

set_option linter.unusedSimpArgs false in
theorem restore_step (x:Bool) (input front saved revMask out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .restore) v input front [] (x::saved) revMask [] out)=
      some (cfg (some .restore) (some x) (x::input) front [] saved revMask [] out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,Function.update]
  funext k;cases k <;> rfl

theorem restore_run (input front saved revMask out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (saved.length+1) (cfg (some .restore) v input front [] saved revMask [] out)
      (cfg (some .emit) none (saved.reverse++input) front [] [] revMask [] out) := by
  induction saved generalizing input v with
  | nil=>simp only [List.length_nil,List.reverse_nil,List.nil_append];exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop])
  | cons x xs ih=>
    have hh:=ih (x::input) (some x)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons (restore_step x input front xs revMask out v) hh

set_option linter.unusedSimpArgs false in
theorem emit_step (x:Bool) (input front revMask out:List Bool) (v:Reg):
    TM2.step machine (cfg (some .emit) v input front [] [] (x::revMask) [] out)=
      some (cfg (some .emit) (some x) input front [] [] revMask [] (x::out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop,put,Function.update]
  funext k;cases k <;> rfl

theorem emit_run (input front revMask out:List Bool) (v:Reg):
    Ticks (TM2.step machine) (revMask.length+2) (cfg (some .emit) v input front [] [] revMask [] out)
      (cfg none none input front [] [] [] [] (revMask.reverse++out)) := by
  induction revMask generalizing out v with
  | nil=>
    have h₁:TM2.step machine (cfg (some .emit) v input front [] [] [] [] out)=some (cfg (some .done) none input front [] [] [] [] out):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,pop]
    have h₂:TM2.step machine (cfg (some .done) none input front [] [] [] [] out)=some (cfg none none input front [] [] [] [] out):=rfl
    simpa using ticks_join (ticks_one h₁) (ticks_one h₂)
  | cons x xs ih=>
    have hh:=ih (x::out) (some x)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons (emit_step x input front xs out v) hh

theorem retainBlocks_length (seen:List Bool) (rows:List (List Bool)) (h:∀r∈rows,r.length=seen.length):
    (retainBlocks seen rows).length=rows.flatten.length:=by
  induction rows generalizing seen with
  | nil=>rfl
  | cons row rows ih=>
    have he:=covered_length seen row (h row (by simp)).symm
    simp only [retainBlocks,List.length_append,List.flatten_cons]
    rw [ih (covered seen row) (fun r hr=>by rw [he];exact h r (by simp [hr]))]
    simp [retained,List.length_zipWith,h row (by simp)]

theorem encoded_retain (n:ℕ) (hn:0<n) (rows:List (List Bool)) (hrow:∀r∈rows,r.length=n) (hne:rows≠[]):
    Ticks (TM2.step machine) (4*rows.flatten.length+(rows.length-1)*(n+2)+2*n+7)
      (cfg (some .scan) none rows.flatten (tokens n) [] [] [] [] [])
      (cfg none none rows.flatten (tokens n) [] [] [] [] (retainBlocks (tokens n) rows)) := by
  obtain ⟨r,h₁⟩:=blocks_run (tokens n) rows n hn (by simp [tokens]) hrow hne [] [] [] [] none
  simp only [List.append_nil] at h₁
  let seen:=finalSeen (tokens n) rows
  let mask:=retainBlocks (tokens n) rows
  have hlen:seen.length=n:=by
    dsimp [seen]
    rw [finalSeen_length]
    · simp [tokens]
    · simpa [tokens] using hrow
  have hm:mask.length=rows.flatten.length:=retainBlocks_length _ _ (by simpa [tokens] using hrow)
  have h₂:=ticks_one (scan_end [] seen.reverse rows.flatten.reverse mask.reverse [] [] r)
  have h₃:=resetFront_run [] seen.reverse rows.flatten.reverse mask.reverse [] [] none
  simp only [List.length_nil,tokens,List.replicate_zero,List.nil_append] at h₃
  have h₄:=resetBack_run seen.reverse rows.flatten.reverse mask.reverse [] [] none
  simp only [List.length_reverse,List.append_nil,hlen] at h₄
  have h₅:=resetMove_run [] rows.flatten.reverse mask.reverse (tokens n) [] none
  simp only [tokens,List.length_replicate,List.reverse_replicate,List.append_nil] at h₅
  have h₆:=restore_run [] (tokens n) rows.flatten.reverse mask.reverse [] none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₆
  have h₇:=emit_run rows.flatten (tokens n) mask.reverse [] none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,hm] at h₇
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅) h₆) h₇
  convert ht using 1
  omega

end SharpSparseBases.Algorithm.Binary.GridRetainMask
