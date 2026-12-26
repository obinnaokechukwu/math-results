module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic
/-! Actual unary floor division: quotient increments only after an entire divisor block has been consumed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.UnaryFloorDiv
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | numerator | divisor | saved | out deriving DecidableEq, Repr, Fintype
inductive Phase | start | den | num | restore (last:Bool) | done deriving DecidableEq, Repr, Fintype
instance:Inhabited Phase:=⟨.start⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .start=>.pop .numerator (fun _ b=>b) (.branch Option.isSome
      (.push .numerator (fun _=>true) (go .den)) (go .done))
  | .den=>.pop .divisor (fun _ b=>b) (.branch Option.isSome (.push .saved (fun _=>true) (go .num)) (.push .out (fun _=>true) (go (.restore false))))
  | .num=>.pop .numerator (fun _ b=>b) (.branch Option.isSome (go .den) (go (.restore true)))
  | .restore last=>.pop .saved (fun _ b=>b) (.branch Option.isSome (.push .divisor (fun _=>true) (go (.restore last))) (go (if last then .done else .start)))
  | .done=>.halt
def tok (n:ℕ):List Bool:=List.replicate n true
def owners (a b c q:ℕ):Bank→List Bool
  | .numerator=>tok a | .divisor=>tok b | .saved=>tok c | .out=>tok q
def cfg (p:Option Phase) (v:Register) (a b c q:ℕ):Cfg:=⟨p,v,owners a b c q⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> decide +revert
set_option linter.unusedSimpArgs false in
theorem startStep (v:Register) (a:ℕ) (b:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .start) v (a+1) b c q)=
      some (cfg (some .den) (some true) (a+1) b c q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]

set_option linter.unusedSimpArgs false in
theorem startEnd (v:Register) (b:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .start) v 0 b c q)=
      some (cfg (some .done) none 0 b c q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]

set_option linter.unusedSimpArgs false in
theorem denStep (v:Register) (a:ℕ) (b:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .den) v a (b+1) c q)=
      some (cfg (some .num) (some true) a b (c+1) q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem denEnd (v:Register) (a:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .den) v a 0 c q)=
      some (cfg (some (.restore false)) none a 0 c (q+1)):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem numStep (v:Register) (a:ℕ) (b:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .num) v (a+1) b c q)=
      some (cfg (some .den) (some true) a b c q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem numEnd (v:Register) (b:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some .num) v 0 b c q)=
      some (cfg (some (.restore true)) none 0 b c q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]

set_option linter.unusedSimpArgs false in
theorem restoreStep (last:Bool) (v:Register) (a:ℕ) (b:ℕ) (c:ℕ) (q:ℕ):
    TM2.step machine (cfg (some (.restore last)) v a b (c+1) q)=
      some (cfg (some (.restore last)) (some true) a (b+1) c q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem restoreEnd (last:Bool) (v:Register) (a:ℕ) (b:ℕ) (q:ℕ):
    TM2.step machine (cfg (some (.restore last)) v a b 0 q)=
      some (cfg (some (if last then .done else .start)) none a b 0 q):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,tok,List.replicate_succ,Function.update]


theorem restoreRun (last:Bool) (v:Register) (a b c q:ℕ):
    Ticks (TM2.step machine) (c+1) (cfg (some (.restore last)) v a b c q)
      (cfg (some (if last then .done else .start)) none a (b+c) 0 q):=by
  induction c generalizing v b with
  | zero=>simpa using ticks_one (restoreEnd last v a b q)
  | succ c ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (restoreStep last v a b c q)) (ih (some true) (b+1)))

theorem consumeBlock (v:Register) (a b c q:ℕ):
    ∃ n≤2*b+2,∃last:Bool,
      Ticks (TM2.step machine) n (cfg (some .den) v a b c q)
        (cfg (some (.restore last)) none (a-b) (b-min b (a+1)) (c+min b (a+1)) (if last then q else q+1))
      ∧ last=decide (a<b) :=by
  induction b generalizing v a c with
  | zero=>exact ⟨1,by omega,false,by simpa using ticks_one (denEnd v a c q),by simp⟩
  | succ b ih=>
    have h1:=ticks_one (denStep v a b c q)
    cases a with
    | zero=>
      refine ⟨2,by omega,true,?_,by simp⟩
      simp
      exact ticks_join h1 (ticks_one (numEnd (some true) b (c+1) q))
    | succ a=>
      have h2:=ticks_one (numStep (some true) a b (c+1) q)
      obtain ⟨n,hn,last,h3,hl⟩:=ih (some true) a (c+1)
      refine ⟨n+2,by omega,last,?_,?_⟩
      · have he:min (b+1) (a+1+1)=min b (a+1)+1:=by omega
        have H:b+1-(min b (a+1)+1)=b-min b (a+1):=by omega
        rw [he,H]
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_join h1 h2) h3
      · rw [hl];apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega


theorem blockRun (a b q:ℕ) (ha:0<a) (v:Register):
    ∃n≤3*b+4,∃last:Bool,
      Ticks (TM2.step machine) n (cfg (some .start) v a b 0 q)
        (cfg (some (if last then .done else .start)) none (a-b) b 0 (if last then q else q+1)) ∧ last=decide (a<b):=by
  cases a with
  | zero=>omega
  | succ a=>
    have h1:=ticks_one (startStep v a b 0 q)
    obtain ⟨n,hn,last,h2,hl⟩:=consumeBlock (some true) (a+1) b 0 q
    simp only [Nat.zero_add] at h2
    have h3:=restoreRun last none (a+1-b) (b-min b (a+1+1)) (min b (a+1+1)) (if last then q else q+1)
    have hmin:min b (a+1+1)≤b:=Nat.min_le_left _ _
    have H:b-min b (a+1+1)+min b (a+1+1)=b:=by omega
    rw [H] at h3
    exact ⟨1+n+(min b (a+1+1)+1),by omega,last,ticks_join (ticks_join h1 h2) h3,hl⟩

theorem runFloor (a b q:ℕ) (hb:0<b) (v:Register):
    ∃n≤(a+1)*(3*b+5),Ticks (TM2.step machine) n (cfg (some .start) v a b 0 q)
      (cfg (some .done) none 0 b 0 (q+a/b)):=by
  by_cases ha:a=0
  · subst a
    exact ⟨1,by simp,by simpa using ticks_one (startEnd v b 0 q)⟩
  · have hp:0<a:=by omega
    obtain ⟨n,hn,last,h1,hl⟩:=blockRun a b q hp v
    rw [hl] at h1
    by_cases h:a<b
    · have hsub:a-b=0:=by omega
      rw [ite_eq_left (by simp [h] : decide (a<b)=true),hsub] at h1
      refine ⟨n,?_,?_⟩
      · calc n≤3*b+5:=by omega
             _≤(a+1)*(3*b+5):=by simp
      · rw [Nat.div_eq_of_lt h,Nat.add_zero]
        simpa [h] using h1
    · simp [h] at h1
      obtain ⟨m,hm,h2⟩:=runFloor (a-b) b (q+1) hb none
      refine ⟨n+m,?_,?_⟩
      · have H:((a-b)+1)+1≤a+1:=by omega
        have H2:=Nat.mul_le_mul_right (3*b+5) H
        rw [Nat.add_mul,one_mul] at H2
        omega
      · have he:a=(a-b)+b:=by omega
        have hd:a/b=(a-b)/b+1:=by
          conv_lhs=>rw [he]
          rw [Nat.add_div_of_dvd_left (dvd_refl b),Nat.div_self hb]
        rw [hd]
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join h1 h2
termination_by a
decreasing_by omega

theorem encoded_floor (a b:ℕ) (hb:0<b):
    ∃n≤(a+1)*(3*b+5)+1,Ticks (TM2.step machine) n
      (cfg (some .start) none a b 0 0) (cfg none none 0 b 0 (a/b)):=by
  obtain ⟨n,hn,h⟩:=runFloor a b 0 hb none
  simp only [Nat.zero_add] at h
  have h2:TM2.step machine (cfg (some .done) none 0 b 0 (a/b))=
    some (cfg none none 0 b 0 (a/b)):=rfl
  exact ⟨n+1,by omega,ticks_join h (ticks_one h2)⟩
end SharpSparseBases.Algorithm.Binary.UnaryFloorDiv
