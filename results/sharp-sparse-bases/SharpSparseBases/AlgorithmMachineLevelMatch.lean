module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler
import Mathlib.Tactic
/-! Actual unary dyadic-level equality. Consumes the positive flag and
computed level tokens, compares against a retained unary target level
by paired pops, restores every target token, drains leftovers and emits
the exact class membership bit. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LevelMatch
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | flag | level | target | saved | out deriving DecidableEq, Repr, Fintype
inductive Phase | start | target | level | endLevel | restore (ok:Bool) | drain (ok:Bool) | emit (ok:Bool) | done
deriving DecidableEq, Repr, Fintype
instance : Inhabited Phase:=⟨.start⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .start=>.pop .flag (fun _ b=>b) (.branch (·=some true) (go .target) (go (.drain false)))
  | .target=>.pop .target (fun _ b=>b) (.branch Option.isSome (.push .saved (fun _=>true) (go .level)) (go .endLevel))
  | .level=>.pop .level (fun _ b=>b) (.branch Option.isSome (go .target) (go (.restore false)))
  | .endLevel=>.pop .level (fun _ b=>b) (.branch Option.isSome (go (.restore false)) (go (.restore true)))
  | .restore ok=>.pop .saved (fun _ b=>b) (.branch Option.isSome (.push .target (fun _=>true) (go (.restore ok))) (go (.drain ok)))
  | .drain ok=>.pop .level (fun _ b=>b) (.branch Option.isSome (go (.drain ok)) (go (.emit ok)))
  | .emit ok=>.push .out (fun _=>ok) (go .done)
  | .done=>.halt

def tok (n:ℕ):List Bool:=List.replicate n true
def owners (flag:List Bool) (a b s:ℕ) (out:List Bool):Bank→List Bool
  | .flag=>flag | .level=>tok a | .target=>tok b | .saved=>tok s | .out=>out
def cfg (p:Option Phase) (r:Register) (flag:List Bool) (a b s:ℕ) (out:List Bool):Cfg:=⟨p,r,owners flag a b s out⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
theorem startStep (flag:Bool) (a b:ℕ):
    TM2.step machine (cfg (some .start) none [flag] a b 0 [])=
      some (cfg (some (if flag then .target else .drain false)) (some flag) [] a b 0 []) := by
  cases flag <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem targetStep (a b s:ℕ) (r:Register):
    TM2.step machine (cfg (some .target) r [] a (b+1) s [])=
      some (cfg (some .level) (some true) [] a b (s+1) []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem levelStep (a b s:ℕ):
    TM2.step machine (cfg (some .level) (some true) [] (a+1) b s [])=
      some (cfg (some .target) (some true) [] a b s []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem targetEnd (a s:ℕ) (r:Register):
    TM2.step machine (cfg (some .target) r [] a 0 s [])=
      some (cfg (some .endLevel) none [] a 0 s []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update]
set_option linter.unusedSimpArgs false in
theorem levelEnd (b s:ℕ):
    TM2.step machine (cfg (some .level) (some true) [] 0 b s [])=
      some (cfg (some (.restore false)) none [] 0 b s []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update]
set_option linter.unusedSimpArgs false in
theorem endLevelEmpty (s:ℕ):
    TM2.step machine (cfg (some .endLevel) none [] 0 0 s [])=
      some (cfg (some (.restore true)) none [] 0 0 s []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update]
set_option linter.unusedSimpArgs false in
theorem endLevelSome (a s:ℕ):
    TM2.step machine (cfg (some .endLevel) none [] (a+1) 0 s [])=
      some (cfg (some (.restore false)) (some true) [] a 0 s []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem restoreStep (ok:Bool) (a b s:ℕ) (r:Register):
    TM2.step machine (cfg (some (.restore ok)) r [] a b (s+1) [])=
      some (cfg (some (.restore ok)) (some true) [] a (b+1) s []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem restoreEnd (ok:Bool) (a b:ℕ) (r:Register):
    TM2.step machine (cfg (some (.restore ok)) r [] a b 0 [])=
      some (cfg (some (.drain ok)) none [] a b 0 []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update]

theorem restoreRun (ok:Bool) (a b s:ℕ) (r:Register):
    Ticks (TM2.step machine) (s+1) (cfg (some (.restore ok)) r [] a b s [])
      (cfg (some (.drain ok)) none [] a (b+s) 0 []) := by
  induction s generalizing b r with
  | zero=>simpa using ticks_one (restoreEnd ok a b r)
  | succ s ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (restoreStep ok a b s r)) (ih (b+1) (some true)))

set_option linter.unusedSimpArgs false in
theorem drainStep (ok:Bool) (a b:ℕ) (r:Register):
    TM2.step machine (cfg (some (.drain ok)) r [] (a+1) b 0 [])=
      some (cfg (some (.drain ok)) (some true) [] a b 0 []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem drainEnd (ok:Bool) (b:ℕ) (r:Register):
    TM2.step machine (cfg (some (.drain ok)) r [] 0 b 0 [])=
      some (cfg (some (.emit ok)) none [] 0 b 0 []):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update]
theorem drainRun (ok:Bool) (a b:ℕ) (r:Register):
    Ticks (TM2.step machine) (a+1) (cfg (some (.drain ok)) r [] a b 0 [])
      (cfg (some (.emit ok)) none [] 0 b 0 []) := by
  induction a generalizing r with
  | zero=>exact ticks_one (drainEnd ok b r)
  | succ a ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (drainStep ok a b r)) (ih (some true)))
set_option linter.unusedSimpArgs false in
theorem emitStep (ok:Bool) (b:ℕ):
    TM2.step machine (cfg (some (.emit ok)) none [] 0 b 0 [])=
      some (cfg (some .done) none [] 0 b 0 [ok]):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,tok,go,Function.update]
  funext k;cases k <;> rfl

theorem pairRun (a b s:ℕ) (r:Register):
    ∃n≤3*a+3*b+s+5,Ticks (TM2.step machine) n
      (cfg (some .target) r [] a b s [])
      (cfg (some (.emit (decide (a=b)))) none [] 0 (b+s) 0 []) := by
  induction b generalizing a s r with
  | zero=>
    have h1:=ticks_one (targetEnd a s r)
    cases a with
    | zero=>
      have h2:=ticks_one (endLevelEmpty s)
      have h3:=restoreRun true 0 0 s none
      simp only [Nat.zero_add] at h3
      have h4:=drainRun true 0 s none
      refine ⟨1+1+(s+1)+(0+1),?_,?_⟩
      · omega
      · simpa using ticks_join (ticks_join (ticks_join h1 h2) h3) h4
    | succ a=>
      have h2:=ticks_one (endLevelSome a s)
      have h3:=restoreRun false a 0 s (some true)
      simp only [Nat.zero_add] at h3
      have h4:=drainRun false a s none
      refine ⟨1+1+(s+1)+(a+1),?_,?_⟩
      · omega
      · simpa using ticks_join (ticks_join (ticks_join h1 h2) h3) h4
  | succ b ih=>
    have h1:=ticks_one (targetStep a b s r)
    cases a with
    | zero=>
      have h2:=ticks_one (levelEnd b (s+1))
      have h3:=restoreRun false 0 b (s+1) none
      have h4:=drainRun false 0 (b+(s+1)) none
      refine ⟨1+1+(s+1+1)+(0+1),?_,?_⟩
      · omega
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_join (ticks_join h1 h2) h3) h4
    | succ a=>
      have h2:=ticks_one (levelStep a b (s+1))
      obtain ⟨n,hn,h3⟩:=ih a (s+1) (some true)
      refine ⟨n+2,by omega,?_⟩
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_join h1 h2) h3

def clock (a b:ℕ):ℕ:=3*a+3*b+8

theorem encoded_match (flag:Bool) (a b:ℕ):
    ∃n≤clock a b,Ticks (TM2.step machine) n
      (cfg (some .start) none [flag] a b 0 [])
      (cfg none none [] 0 b 0 [flag&&decide (a=b)]) := by
  have h1:=ticks_one (startStep flag a b)
  cases flag with
  | false=>
    have h2:=drainRun false a b (some false)
    have h3:=ticks_one (emitStep false b)
    have h4:TM2.step machine (cfg (some .done) none [] 0 b 0 [false])=some (cfg none none [] 0 b 0 [false]):=rfl
    refine ⟨1+(a+1)+1+1,?_,?_⟩
    · unfold clock;omega
    · exact ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)
  | true=>
    obtain ⟨n,hn,h2⟩:=pairRun a b 0 (some true)
    have h3:=ticks_one (emitStep (decide (a=b)) b)
    have h4:TM2.step machine (cfg (some .done) none [] 0 b 0 [decide (a=b)])=some (cfg none none [] 0 b 0 [decide (a=b)]):=rfl
    simp only [Nat.add_zero] at h2
    refine ⟨1+n+1+1,?_,?_⟩
    · unfold clock;omega
    · simpa using ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)


theorem class_bit_exact (flag:Bool) (v target c:ℕ)
    (h:flag=true→2^v≤c ∧ c<2^(v+1)) (hz:flag=false→c=0) :
    (flag&&decide (v=target))=decide (2^target≤c ∧ c<2^(target+1)) := by
  cases flag with
  | false=>
    rw [hz rfl]
    have hp:0<2^target:=by positivity
    simp [show ¬2^target≤0 by omega]
  | true=>
    simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro rfl;exact h rfl
    · intro ht
      obtain ⟨hv1,hv2⟩:=h rfl
      by_contra he
      rcases lt_or_gt_of_ne he with hv|hv
      · have H:2^(v+1)≤2^target:=Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have H:2^(target+1)≤2^v:=Nat.pow_le_pow_right (by decide) (by omega)
        omega

end SharpSparseBases.Algorithm.Binary.LevelMatch
