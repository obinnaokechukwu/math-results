module
public import SharpSparseBases.AlgorithmMachineUnaryEqual

/-! Actual pair-penalty forced-token tests. Four physical unary
comparisons test p=i, p=j, y=a, y=d. Both operands of every test are
retained, and only two Boolean answers (must-hit and eligible-column)
are emitted. No supplied positional/equality predicates. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PairForce
open Turing ConditionalTM2 CountedStackCompiler StackLinker
abbrev tokens:=RowLookup.tokens
inductive Bank | pos | col | i | j | a | d | sx | sy | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | compare (k : Fin 4) (f : Fin 4→Bool) (p : UnaryEqual.Phase)
 | next (k : Fin 4) (f : Fin 4→Bool) | emit (f : Fin 4→Bool) | done
deriving DecidableEq, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def left (k : Fin 4):Bank:=if k.val<2 then .pos else .col
def right (k : Fin 4):Bank:=![.i,.j,.a,.d] k
def slot (k : Fin 4):UnaryEqual.Bank→Bank
 | .x=>left k | .y=>right k | .sx=>.sx | .sy=>.sy
def layout (k : Fin 4):Layout UnaryEqual.Alphabet Alphabet:=
 ⟨⟨slot k,by intro u v h;fin_cases k <;> cases u <;> cases v <;> simp_all [slot,left,right]⟩,fun _=>Equiv.refl Bool⟩
def must (f : Fin 4→Bool):Bool:=f 0 || f 1
def allowed (f : Fin 4→Bool):Bool:=(!f 0 || f 2) && (!f 1 || f 3)
def next (k : Fin 4) (f : Fin 4→Bool) (x : Bool):Phase:=
 if h:k.val+1<4 then .compare ⟨k.val+1,h⟩ (Function.update f k x) .left else .emit (Function.update f k x)
def machine : Phase→Stmt
 | .compare k f p=>relocate (layout k) (Phase.compare k f) (fun _=>.next k f) (UnaryEqual.machine p)
 | .next k f=>.goto fun r=>next k f (r.getD false)
 | .emit f=>.push .out (fun _=>allowed f) (.push .out (fun _=>must f) (.load (fun _=>none) (.goto fun _=>.done)))
 | .done=>.halt
def owners (p y i j a d : ℕ) (out : List Bool):Bank→List Bool
 | .pos=>tokens p | .col=>tokens y | .i=>tokens i | .j=>tokens j | .a=>tokens a | .d=>tokens d
 | .sx | .sy=>[] | .out=>out
def cfg (q : Phase) (r : Reg) (p y i j a d : ℕ) (out : List Bool):Cfg:=
 ⟨some q,r,owners p y i j a d out⟩
def lval (k : Fin 4) (p y : ℕ):ℕ:=if k.val<2 then p else y
def rval (k : Fin 4) (i j a d : ℕ):ℕ:=![i,j,a,d] k
def test (k : Fin 4) (p y i j a d : ℕ):Bool:=decide (lval k p y=rval k i j a d)
theorem stack_calls (q : Phase):stackCalls (machine q)≤2:=by
  cases q with
  | compare k f p=>rw [machine,relocate_calls];exact UnaryEqual.stack_calls p
  | next k f | emit f | done=>decide +revert

theorem one_test (k : Fin 4) (f : Fin 4→Bool) (p y i j a d : ℕ) (out : List Bool) (r : Reg):
    ∃ n≤2*(lval k p y+rval k i j a d)+6,
      Ticks (TM2.step machine) n
        (cfg (.compare k f .left) r p y i j a d out)
        (cfg (next k f (test k p y i j a d)) (some (test k p y i j a d)) p y i j a d out) := by
  obtain ⟨n,hn,h⟩:=UnaryEqual.encoded (lval k p y) (rval k i j a d) r
  have hr : Related (layout k) (Phase.compare k f) (fun _=>.next k f)
    (UnaryEqual.cfg .left r (tokens (lval k p y)) (tokens (rval k i j a d)) [] [])
    (cfg (.compare k f .left) r p y i j a d out):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    fin_cases k <;> cases j <;> simp [project,layout,slot,left,right,cfg,owners,UnaryEqual.cfg,UnaryEqual.owners,lval,rval]
  obtain ⟨s,hs,hv,hf⟩:=halt_to_next (layout k) (Phase.compare k f) (fun _=>.next k f)
    UnaryEqual.machine machine (fun _=>rfl) h hr
  have he:s=owners p y i j a d out:=by
    funext b
    have hg (j' : UnaryEqual.Bank):s (slot k j')=UnaryEqual.owners (tokens (lval k p y)) (tokens (rval k i j a d)) [] [] j':=by
      have hh:=congrFun hv j';change (s (slot k j')).map id=_ at hh;simpa using hh
    fin_cases k <;> cases b <;> first
      | exact hg .x
      | exact hg .y
      | exact hg .sx
      | exact hg .sy
      | apply hf;intro j';cases j' <;> simp [layout,slot,left,right]
  subst s
  have hEnd : TM2.step machine (cfg (.next k f) (some (test k p y i j a d)) p y i j a d out)=
      some (cfg (next k f (test k p y i j a d)) (some (test k p y i j a d)) p y i j a d out):=rfl
  exact ⟨n+1,by omega,ticks_join hs (ticks_one hEnd)⟩

def initial (p y i j a d : ℕ):Cfg:=cfg (.compare 0 (fun _=>false) .left) none p y i j a d []
def final (p y i j a d : ℕ):Cfg:=
  ⟨none,none,owners p y i j a d [decide (p=i∨p=j),decide ((p=i→y=a)∧(p=j→y=d))]⟩
theorem encoded (p y i j a d : ℕ):
    ∃ n≤2*(p+p+y+y+i+j+a+d)+26,
      Ticks (TM2.step machine) n (initial p y i j a d) (final p y i j a d) := by
  let f0:Fin 4→Bool:=fun _=>false
  let f1:=Function.update f0 0 (test 0 p y i j a d)
  let f2:=Function.update f1 1 (test 1 p y i j a d)
  let f3:=Function.update f2 2 (test 2 p y i j a d)
  let f4:=Function.update f3 3 (test 3 p y i j a d)
  obtain ⟨n0,hn0,h0⟩:=one_test 0 f0 p y i j a d [] none
  have e0 : next 0 f0 (test 0 p y i j a d)=.compare 1 f1 .left:=rfl
  rw [e0] at h0
  obtain ⟨n1,hn1,h1⟩:=one_test 1 f1 p y i j a d [] (some (test 0 p y i j a d))
  have e1 : next 1 f1 (test 1 p y i j a d)=.compare 2 f2 .left:=rfl
  rw [e1] at h1
  obtain ⟨n2,hn2,h2⟩:=one_test 2 f2 p y i j a d [] (some (test 1 p y i j a d))
  have e2 : next 2 f2 (test 2 p y i j a d)=.compare 3 f3 .left:=rfl
  rw [e2] at h2
  obtain ⟨n3,hn3,h3⟩:=one_test 3 f3 p y i j a d [] (some (test 2 p y i j a d))
  have e3 : next 3 f3 (test 3 p y i j a d)=.emit f4:=rfl
  rw [e3] at h3
  have hm:must f4=decide (p=i∨p=j):=by simp [must,f4,f3,f2,f1,f0,test,lval,rval,Function.update]
  have ha:allowed f4=decide ((p=i→y=a)∧(p=j→y=d)):=by
    by_cases hpi:p=i <;> by_cases hpj:p=j <;> by_cases hya:y=a <;> by_cases hyd:y=d <;>
      simp [allowed,f4,f3,f2,f1,f0,test,lval,rval,Function.update,hpi,hpj,hya,hyd]
  have h4 : TM2.step machine (cfg (.emit f4) (some (test 3 p y i j a d)) p y i j a d [])=
      some (cfg .done none p y i j a d [must f4,allowed f4]) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update];funext k;cases k <;> rfl
  have h5 : TM2.step machine (cfg .done none p y i j a d [must f4,allowed f4])=some (final p y i j a d) := by
    rw [hm,ha];rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h0 h1) h2) h3) (ticks_one h4)) (ticks_one h5)
  refine ⟨n0+n1+n2+n3+1+1,?_,h⟩
  simp [lval,rval] at hn0 hn1 hn2 hn3;omega
end SharpSparseBases.Algorithm.Binary.PairForce
