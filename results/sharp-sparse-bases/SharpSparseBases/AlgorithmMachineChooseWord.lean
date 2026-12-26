module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler

/-! Actual selection and destructive transfer of either of two owned
records. The decision bit is popped from its physical owner, and the
unselected record is drained; selected bits are reversed twice. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ChooseWord
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | flag | old | fresh | reverse | out
deriving DecidableEq, Repr, Fintype
inductive Phase | choose | read (keepOld:Bool) | discard (keepOld:Bool) | drain | done | error
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def go (p:Phase):Stmt:=.goto fun _=>p
def chosen (b:Bool):Bank:=if b then .old else .fresh
def other (b:Bool):Bank:=if b then .fresh else .old
def machine : Phase→Stmt
  | .choose=>.pop .flag (fun _ b=>b) (.goto fun | none=>.error | some b=>.read b)
  | .read b=>.pop (chosen b) (fun _ x=>x) (.branch Option.isSome
      (.push .reverse (fun x=>x.getD false) (go (.read b))) (go (.discard b)))
  | .discard b=>.pop (other b) (fun _ x=>x) (.branch Option.isSome (go (.discard b)) (go .drain))
  | .drain=>.pop .reverse (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun x=>x.getD false) (go .drain)) (go .done))
  | .done|.error=>.halt

def owners (flag old fresh rev out:List Bool):∀k:Bank,List (Alphabet k)
  | .flag=>flag | .old=>old | .fresh=>fresh | .reverse=>rev | .out=>out
def cfg (p:Option Phase) (r:Register) (flag old fresh rev out:List Bool):Cfg:=⟨p,r,owners flag old fresh rev out⟩

def state (p:Option Phase) (r:Register) (keepOld:Bool) (sel rem rev out:List Bool):Cfg :=
  if keepOld then cfg p r [] sel rem rev out else cfg p r [] rem sel rev out

theorem stack_calls (p:Phase):stackCalls (machine p)≤2 := by
  cases p with
  | choose=>decide
  | read b=>cases b <;> decide
  | discard b=>cases b <;> decide
  | drain=>decide
  | done=>decide
  | error=>decide

set_option linter.unusedSimpArgs false in
private theorem chooseStep (b:Bool) (old fresh:List Bool) (r:Register) :
    TM2.step machine (cfg (some .choose) r [b] old fresh [] [])=
      some (state (some (.read b)) (some b) b (if b then old else fresh) (if b then fresh else old) [] []) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,state,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem readStep (b x:Bool) (sel rem rev out:List Bool) (r:Register) :
    TM2.step machine (state (some (.read b)) r b (x::sel) rem rev out)=
      some (state (some (.read b)) (some x) b sel rem (x::rev) out) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,state,chosen,go,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem readEnd (b:Bool) (rem rev out:List Bool) (r:Register) :
    TM2.step machine (state (some (.read b)) r b [] rem rev out)=
      some (state (some (.discard b)) none b [] rem rev out) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,state,chosen,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem discardStep (b x:Bool) (rem rev out:List Bool) (r:Register) :
    TM2.step machine (state (some (.discard b)) r b [] (x::rem) rev out)=
      some (state (some (.discard b)) (some x) b [] rem rev out) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,state,other,go,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem discardEnd (b:Bool) (rev out:List Bool) (r:Register) :
    TM2.step machine (state (some (.discard b)) r b [] [] rev out)=
      some (cfg (some .drain) none [] [] [] rev out) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,state,other,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem drainStep (x:Bool) (rev out:List Bool) (r:Register) :
    TM2.step machine (cfg (some .drain) r [] [] [] (x::rev) out)=
      some (cfg (some .drain) (some x) [] [] [] rev (x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem drainEnd (out:List Bool) (r:Register) :
    TM2.step machine (cfg (some .drain) r [] [] [] [] out)=
      some (cfg (some .done) none [] [] [] [] out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

private theorem haltStep (out:List Bool) :
    TM2.step machine (cfg (some .done) none [] [] [] [] out)=some (cfg none none [] [] [] [] out) := rfl

theorem readRun (b:Bool) (sel rem rev out:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) sel.length (state (some (.read b)) r b sel rem rev out)
      (state (some (.read b)) z b [] rem (sel.reverse++rev) out) := by
  induction sel generalizing rev r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x sel ih=>
    obtain ⟨z,hz⟩:=ih (x::rev) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (readStep b x sel rem rev out r) hz⟩

theorem discardRun (b:Bool) (rem rev out:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) rem.length (state (some (.discard b)) r b [] rem rev out)
      (state (some (.discard b)) z b [] [] rev out) := by
  induction rem generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x rem ih=>
    obtain ⟨z,hz⟩:=ih (some x)
    exact ⟨z,Ticks.cons (discardStep b x rem rev out r) hz⟩

theorem drainRun (rev out:List Bool) (r:Register) :
    ∃ z,Ticks (TM2.step machine) rev.length (cfg (some .drain) r [] [] [] rev out)
      (cfg (some .drain) z [] [] [] [] (rev.reverse++out)) := by
  induction rev generalizing out r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x rev ih=>
    obtain ⟨z,hz⟩:=ih (x::out) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (drainStep x rev out r) hz⟩

theorem encoded_choose (b:Bool) (old fresh:List Bool) (r:Register) :
    ∃ n≤2*(old.length+fresh.length)+5,
      Ticks (TM2.step machine) n (cfg (some .choose) r [b] old fresh [] [])
        (cfg none none [] [] [] [] (if b then old else fresh)) := by
  let sel:=if b then old else fresh
  let rem:=if b then fresh else old
  have h1:=ticks_one (chooseStep b old fresh r)
  obtain ⟨r2,h2⟩:=readRun b sel rem [] [] (some b)
  simp only [List.append_nil] at h2
  have h3:=ticks_one (readEnd b rem sel.reverse [] r2)
  obtain ⟨r4,h4⟩:=discardRun b rem sel.reverse [] none
  have h5:=ticks_one (discardEnd b sel.reverse [] r4)
  obtain ⟨r6,h6⟩:=drainRun sel.reverse [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h6
  have h7:=ticks_one (drainEnd sel r6)
  have h8:=ticks_one (haltStep sel)
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7) h8
  refine ⟨_,?_,ht⟩
  cases b <;> simp [sel,rem] <;> omega

end SharpSparseBases.Algorithm.Binary.ChooseWord
