module
public import SharpSparseBases.AlgorithmMachineFieldParse
public import SharpSparseBases.AlgorithmMachineStackLinker

/-! Actual three-field record loader for the repeated best-trial scan.
The record comprises fixed-width numerator and denominator words, plus its
physical payload. Each field is length-delimited; all following stream
bits remain physically owned. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BestLoad
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Field | num | den | payload
deriving DecidableEq, Repr, Fintype
structure Record where
  num : ℕ
  den : ℕ
  payload : List Bool

def word (w:ℕ) (a:Record):Field→List Bool
  | .num=>bits w a.num
  | .den=>bits w a.den
  | .payload=>a.payload

def wire (w:ℕ) (a:Record):List Bool:=
  FieldParse.wire (word w a .num)++FieldParse.wire (word w a .den)++FieldParse.wire (word w a .payload)

inductive Bank | stream | count | scratch | record (f:Field)
deriving DecidableEq, Repr, Fintype
inductive Phase | parse (f:Field) (p:FieldParse.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def next (f:Field) (_:Register):Phase :=
  match f with | .num=>.parse .den (.length false) | .den=>.parse .payload (.length false) | .payload=>.done
def slot (f:Field):FieldParse.Bank→Bank
  | .stream=>.stream | .count=>.count | .rev=>.scratch | .out=>.record f
def layout (f:Field):Layout FieldParse.Alphabet Alphabet :=
  ⟨⟨slot f,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .parse f p=>relocate (layout f) (Phase.parse f) (next f) (FieldParse.machine p)
  | .done=>.halt

def owners (stream count scratch:List Bool) (words:Field→List Bool):∀k:Bank,List (Alphabet k)
  | .stream=>stream | .count=>count | .scratch=>scratch | .record f=>words f
def cfg (p:Option Phase) (r:Register) (stream count scratch:List Bool) (words:Field→List Bool):Cfg :=
  ⟨p,r,owners stream count scratch words⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤2 := by
  cases p with
  | parse f p=>rw [machine,relocate_calls];exact FieldParse.stack_calls p
  | done=>decide

theorem parse_field (f:Field) (xs tail:List Bool) (words:Field→List Bool) (r:Register) (hb:words f=[]) :
    Ticks (TM2.step machine) (4*xs.length+4)
      (cfg (some (.parse f (.length false))) r (FieldParse.wire xs++tail) [] [] words)
      (cfg (some (next f none)) none tail [] [] (Function.update words f xs)) := by
  have h:=FieldParse.encoded_forward_field xs tail r
  have rel:Related (layout f) (Phase.parse f) (next f)
    (FieldParse.cfg (some (.length false)) r (FieldParse.wire xs++tail) [] [] [])
    (cfg (some (.parse f (.length false))) r (FieldParse.wire xs++tail) [] [] words) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    cases j <;> simp [project,layout,slot,FieldParse.cfg,FieldParse.owners,cfg,owners,hb]
  obtain ⟨s,hs,hv,hframe⟩:=halt_to_next (layout f) (Phase.parse f) (next f) FieldParse.machine machine (fun _=>rfl) h rel
  have he:s=owners tail [] [] (Function.update words f xs) := by
    funext k
    cases k with
    | stream=>have hh:=congrFun hv FieldParse.Bank.stream;simpa [project,layout,slot,FieldParse.cfg,FieldParse.owners,owners] using hh
    | count=>have hh:=congrFun hv FieldParse.Bank.count;simpa [project,layout,slot,FieldParse.cfg,FieldParse.owners,owners] using hh
    | scratch=>have hh:=congrFun hv FieldParse.Bank.rev;simpa [project,layout,slot,FieldParse.cfg,FieldParse.owners,owners] using hh
    | record j=>
      by_cases hj:j=f
      · subst j
        have hh:=congrFun hv FieldParse.Bank.out
        simpa [project,layout,slot,FieldParse.cfg,FieldParse.owners,owners] using hh
      · have hh:=hframe (.record j) (by intro k;cases k <;> simp [layout,slot,hj])
        simpa [cfg,owners,Function.update_of_ne hj] using hh
  rw [he] at hs
  exact hs

theorem encoded_load (w:ℕ) (a:Record) (tail:List Bool) (r:Register) :
    Ticks (TM2.step machine) (8*w+4*a.payload.length+13)
      (cfg (some (.parse .num (.length false))) r (wire w a++tail) [] [] (fun _=>[]))
      (cfg none none tail [] [] (word w a)) := by
  let t2:=FieldParse.wire (word w a .payload)++tail
  let t1:=FieldParse.wire (word w a .den)++t2
  let W0 : Field→List Bool:=fun _=>[]
  let W1:=Function.update W0 .num (word w a .num)
  let W2:=Function.update W1 .den (word w a .den)
  let W3:=Function.update W2 .payload (word w a .payload)
  have h1:=parse_field .num (word w a .num) t1 W0 r rfl
  have h2:=parse_field .den (word w a .den) t2 W1 none rfl
  have h3:=parse_field .payload (word w a .payload) tail W2 none rfl
  have he:W3=word w a:=by funext j;cases j <;> rfl
  have hhalt:TM2.step machine (cfg (some .done) none tail [] [] W3)=some (cfg none none tail [] [] W3):=rfl
  have ht:=ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one hhalt)
  rw [he] at ht
  simp only [word,bits_length] at ht
  have htlen:8*w+4*a.payload.length+13=(4*w+4)+(4*w+4)+(4*a.payload.length+4)+1:=by omega
  rw [htlen]
  simpa [word,wire,t1,t2,W0,List.append_assoc] using ht

end SharpSparseBases.Algorithm.Binary.BestLoad
