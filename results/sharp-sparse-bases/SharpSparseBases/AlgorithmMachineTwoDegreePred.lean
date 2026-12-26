module
public import SharpSparseBases.AlgorithmMachineAddressPair
public import SharpSparseBases.AlgorithmMachineReverseMove
import Mathlib.Tactic

/-! Physically decrement the first marked binary degree without
altering the remaining coordinate records. Borrow scans LSB-first;
each transformed marker/bit is pushed to scratch, restored by actual
paid reverse move. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDegreePred
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | source | saved deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | header | mark | bit | restore (p:ReverseMove.Phase) | done | error deriving DecidableEq,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def slot:ReverseMove.Bank→Bank | .word=>.saved | .out=>.source
def layout:Layout ReverseMove.Alphabet Alphabet:=⟨⟨slot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .header=>.pop .source (fun _ x=>x) (.branch (fun x=>x=some true)
      (.push .saved (fun _=>true) (go .mark)) (go .error))
  | .mark=>.pop .source (fun _ x=>x) (.goto fun | some true=>.bit | _=>.error)
  | .bit=>.pop .source (fun _ x=>x) (.branch (fun x=>x=some true)
      (.push .saved (fun _=>true) (.push .saved (fun _=>false) (go (.restore .move))))
      (.branch (fun x=>x=some false) (.push .saved (fun _=>true) (.push .saved (fun _=>true) (go .mark))) (go .error)))
  | .restore p=>relocate layout Phase.restore (fun _=>.done) (ReverseMove.machine p)
  | .done | .error=>.halt
def owners (src save:List Bool):Bank→List Bool | .source=>src | .saved=>save
def cfg (p:Phase) (r:Reg) (src save:List Bool):Cfg:=⟨some p,r,owners src save⟩
def input (w n:ℕ) (rest:Degree):Cfg:=cfg .header none (AddressPair.degreeSingle w (n::rest)) []
def output (w n:ℕ) (rest:Degree):Cfg:=⟨none,none,owners (AddressPair.degreeSingle w (n::rest)) []⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | restore p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | _=>decide

set_option linter.unusedSimpArgs false in
theorem pair_step (b:Bool) (tail save:List Bool) (r:Reg):
    Ticks (TM2.step machine) 2
      (cfg .mark r (true::b::tail) save)
      (cfg (if b then .restore .move else .mark) (some b) tail ((!b)::true::save)):=by
  have h1:TM2.step machine (cfg .mark r (true::b::tail) save)=some (cfg .bit (some true) (b::tail) save):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext j;cases j <;> rfl
  have h2:TM2.step machine (cfg .bit (some true) (b::tail) save)=
      some (cfg (if b then .restore .move else .mark) (some b) tail ((!b)::true::save)):=by
    cases b <;> simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,go] <;> (funext j;cases j <;> rfl)
  exact ticks_join (ticks_one h1) (ticks_one h2)

theorem restore_run (tail save:List Bool) (r:Reg):
    Ticks (TM2.step machine) (save.length+3) (cfg (.restore .move) r tail save)
      ⟨none,none,owners (save.reverse++tail) []⟩:=by
  have hr:Related layout Phase.restore (fun _=>.done) (ReverseMove.cfg (some .move) r save tail)
    (cfg (.restore .move) r tail save):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,layout,slot,ReverseMove.cfg,ReverseMove.owners,cfg,owners]
  obtain ⟨u,hu,hp,_⟩:=halt_to_next layout Phase.restore (fun _=>.done) ReverseMove.machine machine (fun _=>rfl)
    (ReverseMove.encoded save tail r) hr
  have he:u=owners (save.reverse++tail) []:=by
    funext j;cases j
    · have h:=congrFun hp ReverseMove.Bank.out;change (u .source).map id=_ at h;rw [List.map_id] at h;exact h
    · have h:=congrFun hp ReverseMove.Bank.word;change (u .saved).map id=_ at h;rw [List.map_id] at h;exact h
  subst u
  rw [show save.length+3=(save.length+2)+1 by omega]
  exact ticks_join hu (ticks_one rfl)

theorem borrow_run (w n:ℕ) (tail save:List Bool) (r:Reg) (hn:0<n) (hw:n<2^w):
    ∃ t≤4*w+save.length+3,Ticks (TM2.step machine) t
      (cfg .mark r (CoeffLoad.bitField (bits w n)++tail) save)
      ⟨none,none,owners (save.reverse++CoeffLoad.bitField (bits w (n-1))++tail) []⟩:=by
  induction w generalizing n save r with
  | zero=>simp at hw;omega
  | succ w ih=>
    by_cases h:n%2=1
    · have h1:n/2=(n-1)/2:=by omega
      have h2:(n-1)%2=0:=by omega
      have hp:=pair_step true (CoeffLoad.bitField (bits w (n/2))++tail) save r
      have hr:=restore_run (CoeffLoad.bitField (bits w (n/2))++tail) (false::true::save) (some true)
      have hjoin:=ticks_join hp hr
      refine ⟨2+((false::true::save).length+3),by simp;omega,?_⟩
      simpa [bits,CoeffLoad.bitField,h,h1,h2,List.reverse_cons,List.append_assoc] using hjoin
    · have he:n%2=0:=by omega
      have hpos:0<n/2:=by omega
      have hfit:n/2<2^w:=by rw [pow_succ] at hw;omega
      have h1:(n-1)/2=n/2-1:=by omega
      have h2:(n-1)%2=1:=by omega
      have hp:=pair_step false (CoeffLoad.bitField (bits w (n/2))++tail) save r
      obtain ⟨t,ht,hr⟩:=ih (n/2) (true::true::save) (some false) hpos hfit
      refine ⟨2+t,by simp at ht;omega,?_⟩
      simpa [bits,CoeffLoad.bitField,he,h1,h2,List.reverse_cons,List.append_assoc] using ticks_join hp hr

theorem encoded (w n:ℕ) (rest:Degree) (hn:0<n) (hw:n<2^w):
    ∃ t≤4*w+5,Ticks (TM2.step machine) t (input w n rest) (output w (n-1) rest):=by
  let tail:=AddressPair.degreeSingle w rest
  have h1:TM2.step machine (input w n rest)=some (cfg .mark (some true) (CoeffLoad.bitField (bits w n)++tail) [true]):=by
    simp [input,AddressPair.degreeSingle,tail,machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,List.append_assoc]
    funext j;cases j <;> rfl
  obtain ⟨t,ht,h⟩:=borrow_run w n tail [true] (some true) hn hw
  refine ⟨1+t,by simp at ht;omega,?_⟩
  simpa [output,tail,AddressPair.degreeSingle,List.append_assoc] using ticks_join (ticks_one h1) h
end SharpSparseBases.Algorithm.Binary.TwoDegreePred
