module
public import SharpSparseBases.AlgorithmMachineOnesWireSource
public import SharpSparseBases.AlgorithmMachineCopyWord

/-! Physically derive repeated-bit, forward unit and reverse unit
template words from a retained unary width. Every input symbol is
popped and restored. Width and parameter owners are never reset. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTemplateBits
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | source | saved | out deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Mode | zeros | ones | unit | unitRev deriving DecidableEq,Fintype
inductive Phase | init | body | restore | last | done deriving DecidableEq,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine (m:Mode):Phase→Stmt
  | .init=>match m with
      | .unit | .unitRev=>.pop .source (fun _ x=>x) (.branch Option.isSome
          (.push .saved (fun x=>x.getD false)
            (if m=.unitRev then .push .out (fun _=>true) (go .body) else go .body)) (go .done))
      | _=>go .body
  | .body=>.pop .source (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun x=>x.getD false) (.push .out (fun _=>m=.ones) (go .body)))
      (go .restore))
  | .restore=>.pop .saved (fun _ x=>x) (.branch Option.isSome
      (.push .source (fun x=>x.getD false) (go .restore)) (go .last))
  | .last=>if m=.unit then .push .out (fun _=>true) (go .done) else go .done
  | .done=>.halt
def owners (src saved out:List Bool):Bank→List Bool
  | .source=>src | .saved=>saved | .out=>out
def cfg (p:Option Phase) (r:Register) (src saved out:List Bool):Cfg:=⟨p,r,owners src saved out⟩
theorem stack_calls (m:Mode) (p:Phase):stackCalls (machine m p)≤3:=by cases m <;> cases p <;> decide
theorem body_run (m:Mode) (xs saved out:List Bool) (r:Register):
    Ticks (TM2.step (machine m)) (xs.length+1) (cfg (some .body) r xs saved out)
      (cfg (some .restore) none [] (xs.reverse++saved) (List.replicate xs.length (decide (m=.ones))++out)):=by
  induction xs generalizing saved out r with
  | nil=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
  | cons x xs ih=>
    have h:TM2.step (machine m) (cfg (some .body) r (x::xs) saved out)=
      some (cfg (some .body) (some x) xs (x::saved) (decide (m=.ones)::out)):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
        funext j;cases j <;> rfl
    have hh:=Ticks.cons h (ih (x::saved) (decide (m=.ones)::out) (some x))
    simpa [List.reverse_cons,List.replicate_succ',List.append_assoc] using hh
theorem restore_run (m:Mode) (xs saved out:List Bool) (r:Register):
    Ticks (TM2.step (machine m)) (saved.length+1) (cfg (some .restore) r xs saved out)
      (cfg (some .last) none (saved.reverse++xs) [] out):=by
  induction saved generalizing xs r with
  | nil=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
  | cons x saved ih=>
    have h:TM2.step (machine m) (cfg (some .restore) r xs (x::saved) out)=
      some (cfg (some .restore) (some x) (x::xs) saved out):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
        funext j;cases j <;> rfl
    simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (x::xs) (some x))
theorem tail_run (m:Mode) (xs out:List Bool):
    Ticks (TM2.step (machine m)) 2 (cfg (some .last) none xs [] out)
      (cfg none none xs [] (if m=.unit then true::out else out)):=by
  let tail:=if m=.unit then true::out else out
  have h:TM2.step (machine m) (cfg (some .last) none xs [] out)=some (cfg (some .done) none xs [] tail):=by
    cases m <;> simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,tail]
    funext j;cases j <;> rfl
  have h':TM2.step (machine m) (cfg (some .done) none xs [] tail)=some (cfg none none xs [] tail):=rfl
  exact ticks_join (ticks_one h) (ticks_one h')
theorem repeat_run (m:Mode) (hm:m=.zeros ∨ m=.ones) (xs out:List Bool) (r:Register):
    Ticks (TM2.step (machine m)) (2*xs.length+5) (cfg (some .init) r xs [] out)
      (cfg none none xs [] (List.replicate xs.length (decide (m=.ones))++out)):=by
  have h₁:TM2.step (machine m) (cfg (some .init) r xs [] out)=some (cfg (some .body) r xs [] out):=by rcases hm with rfl|rfl <;> rfl
  have h₂:=body_run m xs [] out r
  simp only [List.append_nil] at h₂
  have h₃:=restore_run m [] xs.reverse (List.replicate xs.length (decide (m=.ones))++out) none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₃
  have h₄:=tail_run m xs (List.replicate xs.length (decide (m=.ones))++out)
  have he:m≠.unit:=by rcases hm with rfl|rfl <;> decide
  rw [ite_eq_right he] at h₄
  have h:=ticks_join (ticks_join (ticks_join (ticks_one h₁) h₂) h₃) h₄
  convert h using 1;omega
theorem unit_run (m:Mode) (hm:m=.unit ∨ m=.unitRev) (x:Bool) (xs out:List Bool) (r:Register):
    Ticks (TM2.step (machine m)) (2*xs.length+6) (cfg (some .init) r (x::xs) [] out)
      (cfg none none (x::xs) [] ((if m=.unit then true::List.replicate xs.length false else List.replicate xs.length false++[true])++out)):=by
  let seed:=if m=.unit then out else true::out
  have h₁:TM2.step (machine m) (cfg (some .init) r (x::xs) [] out)=some (cfg (some .body) (some x) xs [x] seed):=by
    rcases hm with rfl|rfl <;> simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,seed] <;> (funext j;cases j <;> rfl)
  have h₂:=body_run m xs [x] seed (some x)
  have he:decide (m=.ones)=false:=by rcases hm with rfl|rfl <;> decide
  rw [he] at h₂
  have h₃:=restore_run m [] (xs.reverse++[x]) (List.replicate xs.length false++seed) none
  simp only [List.length_append,List.length_reverse,List.length_singleton,List.reverse_append,List.reverse_singleton,List.reverse_reverse,List.append_nil,List.singleton_append] at h₃
  have h₄:=tail_run m (x::xs) (List.replicate xs.length false++seed)
  have h:=ticks_join (ticks_join (ticks_join (ticks_one h₁) h₂) h₃) h₄
  rcases hm with rfl|rfl <;> simp [seed,List.append_assoc] at h ⊢ <;> convert h using 1 <;> omega
end SharpSparseBases.Algorithm.Binary.TwoTemplateBits
