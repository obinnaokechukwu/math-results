module
public import SharpSparseBases.AlgorithmMachineMultiplicationTM2
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic

/-! Actual repeated schoolbook multiplication with a retained raw factor
and a physical unary exponent. The initial word is also a raw operand;
no list of precomputed powers or cloned factor words is supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FixedPower
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler
abbrev Bank:=MultiplicationTM2.Bank ⊕ Bool
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
inductive Phase | initial | next | reset | mul (p:MultiplicationTM2.Phase) | reverse | finish | done
deriving DecidableEq, Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def count:Bank:=.inr false
def result:Bank:=.inr true
def layout:Layout MultiplicationTM2.Alphabet Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .initial=>.pop result (fun _ b=>b) (.branch Option.isSome
      (.push (.inl .multiplier) (fun b=>b.getD false) (go .initial)) (go .next))
  | .next=>.pop count (fun _ b=>b) (.branch Option.isSome (go .reset) (go .finish))
  | .reset=>.load (fun _=>none) (go (.mul (.initRead,.done)))
  | .mul p=>relocate layout Phase.mul (fun _=>.reverse) (MultiplicationTM2.machine p)
  | .reverse=>.pop (.inl .accumulator) (fun _ b=>b) (.branch Option.isSome
      (.push (.inl .multiplier) (fun b=>b.getD false) (go .reverse))
      (.load (fun _=>none) (go .next)))
  | .finish=>.pop (.inl .multiplier) (fun _ b=>b) (.branch Option.isSome
      (.push result (fun b=>b.getD false) (go .finish)) (go .done))
  | .done=>.halt

def owners (x y a c o:List Bool):Bank→List Bool
  | .inl .multiplier=>x | .inl .factor=>y | .inl .accumulator=>a
  | .inl _=>[] | .inr false=>c | .inr true=>o

def cfg (p:Option Phase) (r:Register) (x y a c o:List Bool):Cfg :=
  ⟨p,r,owners x y a c o⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤2 := by
  cases p with
  | mul p=>rw [machine,relocate_calls];exact (MultiplicationTM2.stack_calls p).trans (by decide)
  | _=>decide

set_option linter.unusedSimpArgs false in
private theorem initialStep (b:Bool) (x y c o:List Bool) (r:Register) :
    TM2.step machine (cfg (some .initial) r x y [] c (b::o))=
      some (cfg (some .initial) (some b) (b::x) y [] c o) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,result,go,Function.update]
  funext k
  cases k with | inl k=>cases k <;> rfl | inr k=>cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem initialEnd (x y c:List Bool) (r:Register) :
    TM2.step machine (cfg (some .initial) r x y [] c [])=
      some (cfg (some .next) none x y [] c []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,result,go,Function.update]

theorem initialRun (x y c o:List Bool) (r:Register) :
    Ticks (TM2.step machine) (o.length+1)
      (cfg (some .initial) r x y [] c o)
      (cfg (some .next) none (o.reverse++x) y [] c []) := by
  induction o generalizing x r with
  | nil=>exact ticks_one (initialEnd x y c r)
  | cons b o ih=>simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using (Ticks.cons (initialStep b x y c o r) (ih (b::x) (some b)))

set_option linter.unusedSimpArgs false in
private theorem nextStep (x y c:List Bool) (b:Bool) :
    TM2.step machine (cfg (some .next) none x y [] (b::c) [])=
      some (cfg (some .reset) (some b) x y [] c []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,count,go,Function.update]
  funext k
  cases k with | inl k=>cases k <;> rfl | inr k=>cases k <;> rfl

private theorem resetStep (x y c:List Bool) (r:Register) :
    TM2.step machine (cfg (some .reset) r x y [] c [])=
      some (cfg (some (.mul (.initRead,.done))) none x y [] c []) := rfl

set_option linter.unusedSimpArgs false in
private theorem reverseStep (b:Bool) (x y a c:List Bool) (r:Register) :
    TM2.step machine (cfg (some .reverse) r x y (b::a) c [])=
      some (cfg (some .reverse) (some b) (b::x) y a c []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k
  cases k with | inl k=>cases k <;> rfl | inr k=>cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem reverseEnd (x y c:List Bool) (r:Register):
    TM2.step machine (cfg (some .reverse) r x y [] c [])=
      some (cfg (some .next) none x y [] c []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem reverseRun (x y a c:List Bool) (r:Register) :
    Ticks (TM2.step machine) (a.length+1)
      (cfg (some .reverse) r x y a c [])
      (cfg (some .next) none (a.reverse++x) y [] c []) := by
  induction a generalizing x r with
  | nil=>exact ticks_one (reverseEnd x y c r)
  | cons b a ih=>simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using (Ticks.cons (reverseStep b x y a c r) (ih (b::x) (some b)))

theorem mulRun (w x y:ℕ) (hx:x<2^w) (hy:y<2^w) (hxy:x*y<2^w) (c:List Bool):
    ∃ t≤20*w^2+17*w+4,∃ r,
      Ticks (TM2.step machine) t (cfg (some (.mul (.initRead,.done))) none (bits w x).reverse (bits w y) [] c [])
        (cfg (some .reverse) r [] (bits w y) (bits w (x*y)) c []) := by
  obtain ⟨t,ht,r,h⟩:=MultiplicationTM2.encoded_product w x y hx hy hxy none
  have hr:Related layout Phase.mul (fun _=>.reverse)
      (MultiplicationTM2.active (MultiplicationMachine.start (bits w x).reverse (bits w y)) none)
      (cfg (some (.mul (.initRead,.done))) none (bits w x).reverse (bits w y) [] c []) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change List.map id _ = _
    rw [List.map_id]
    cases k <;> first | rfl | (rename_i j;cases j <;> rfl)
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next layout Phase.mul (fun _=>.reverse) MultiplicationTM2.machine machine (fun _=>rfl) h hr
  have he:u=owners [] (bits w y) (bits w (x*y)) c [] := by
    funext k
    cases k with
    | inl k=>
      have hh:=congrFun hp k
      change List.map id (u (.inl k))=_ at hh
      rw [List.map_id] at hh
      cases k <;> first | exact hh | (rename_i j;cases j <;> exact hh)
    | inr k=>
      have hh:=hf (.inr k) (fun j h=>by change Sum.inr k=Sum.inl j at h;cases h)
      cases k <;> exact hh
  rw [he] at hu
  exact ⟨t,ht,r,hu⟩

def roundClock (w:ℕ):ℕ:=20*w^2+18*w+7

theorem oneRound (w x y:ℕ) (hx:x<2^w) (hy:y<2^w) (hxy:x*y<2^w)
    (b:Bool) (c:List Bool):
    ∃ n≤roundClock w,Ticks (TM2.step machine) n
      (cfg (some .next) none (bits w x).reverse (bits w y) [] (b::c) [])
      (cfg (some .next) none (bits w (x*y)).reverse (bits w y) [] c []) := by
  have h1:=ticks_one (nextStep (bits w x).reverse (bits w y) c b)
  have h2:=ticks_one (resetStep (bits w x).reverse (bits w y) c (some b))
  obtain ⟨t,ht,r,h3⟩:=mulRun w x y hx hy hxy c
  have h4:=reverseRun [] (bits w y) (bits w (x*y)) c r
  simp only [List.append_nil,bits_length] at h4
  exact ⟨1+1+t+(w+1),by unfold roundClock;omega,ticks_join (ticks_join (ticks_join h1 h2) h3) h4⟩

theorem rounds (w x y n:ℕ) (hx:x<2^w) (hy:y<2^w) (hpos:0<y) (hfit:x*y^n<2^w):
    ∃ t≤n*roundClock w,Ticks (TM2.step machine) t
      (cfg (some .next) none (bits w x).reverse (bits w y) [] (List.replicate n false) [])
      (cfg (some .next) none (bits w (x*y^n)).reverse (bits w y) [] [] []) := by
  induction n generalizing x with
  | zero=>exact ⟨0,by simp,by simpa [pow_zero] using (Ticks.nil (cfg (some .next) none (bits w x).reverse (bits w y) [] [] []))⟩
  | succ n ih=>
    have hf:x*y*y^n<2^w:=by simpa [pow_succ',Nat.mul_assoc] using hfit
    have hxy:x*y<2^w:=(Nat.le_mul_of_pos_right (x*y) (pow_pos hpos _)).trans_lt hf
    obtain ⟨a,ha,h1⟩:=oneRound w x y hx hy hxy false (List.replicate n false)
    obtain ⟨b,hb,h2⟩:=ih (x*y) hxy hf
    refine ⟨a+b,by rw [Nat.succ_mul];omega,?_⟩
    simpa [List.replicate_succ,pow_succ',Nat.mul_assoc] using ticks_join h1 h2

set_option linter.unusedSimpArgs false in
private theorem finishStart (x y:List Bool) :
    TM2.step machine (cfg (some .next) none x y [] [] [])=
      some (cfg (some .finish) none x y [] [] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,count,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem finishStep (b:Bool) (x y o:List Bool) (r:Register):
    TM2.step machine (cfg (some .finish) r (b::x) y [] [] o)=
      some (cfg (some .finish) (some b) x y [] [] (b::o)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,result,go,Function.update]
  funext k
  cases k with | inl k=>cases k <;> rfl | inr k=>cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem finishEnd (y o:List Bool) (r:Register):
    TM2.step machine (cfg (some .finish) r [] y [] [] o)=
      some (cfg (some .done) none [] y [] [] o) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,result,go,Function.update]

theorem finishRun (x y o:List Bool) (r:Register) :
    Ticks (TM2.step machine) (x.length+2)
      (cfg (some .finish) r x y [] [] o)
      (cfg none none [] y [] [] (x.reverse++o)) := by
  induction x generalizing o r with
  | nil=>exact Ticks.cons (finishEnd y o r) (ticks_one rfl)
  | cons b x ih=>simpa [List.reverse_cons,List.append_assoc,show 1+(x.length+2)=x.length+3 by omega,Nat.add_assoc,Nat.add_comm] using (Ticks.cons (finishStep b x y o r) (ih (b::o) (some b)))

def input (w x y n:ℕ):Cfg:=cfg (some .initial) none [] (bits w y) [] (List.replicate n false) (bits w x)
def output (w x y:ℕ):Cfg:=cfg none none [] (bits w y) [] [] (bits w x)
def clock (w n:ℕ):ℕ:=n*roundClock w+2*w+4

theorem encoded_power (w x y n:ℕ) (hx:x<2^w) (hy:y<2^w) (hpos:0<y) (hfit:x*y^n<2^w):
    ∃ t≤clock w n,Ticks (TM2.step machine) t (input w x y n) (output w (x*y^n) y) := by
  have h1:=initialRun [] (bits w y) (List.replicate n false) (bits w x) none
  simp only [List.append_nil,bits_length] at h1
  obtain ⟨t,ht,h2⟩:=rounds w x y n hx hy hpos hfit
  have h3:=ticks_one (finishStart (bits w (x*y^n)).reverse (bits w y))
  have h4:=finishRun (bits w (x*y^n)).reverse (bits w y) [] none
  simp only [List.append_nil,List.length_reverse,bits_length,List.reverse_reverse] at h4
  exact ⟨w+1+t+1+(w+2),by unfold clock;omega,ticks_join (ticks_join (ticks_join h1 h2) h3) h4⟩

end SharpSparseBases.Algorithm.Binary.FixedPower
