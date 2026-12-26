module
public import SharpSparseBases.AlgorithmMachineCompactPadSource
public import SharpSparseBases.AlgorithmMachineBinaryUnaryCount
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectFieldNat
open Turing StackLinker CountedStackCompiler ConditionalTM2
inductive Bank | field (k:FieldParse.Bank) | unary (k:BinaryUnaryCount.Bank)
 deriving DecidableEq,Repr,Fintype
inductive Phase | field (p:FieldParse.Phase) | unary (p:BinaryUnaryCount.Phase) | done
 deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
def fieldLayout:Layout FieldParse.Alphabet Alphabet:=⟨⟨Bank.field,fun _ _ h=>Bank.field.inj h⟩,fun _=>Equiv.refl Bool⟩
def unarySlot:BinaryUnaryCount.Bank→Bank
 | .word=>.field .rev | k=>.unary k
def unaryLayout:Layout BinaryUnaryCount.Alphabet Alphabet:=⟨⟨unarySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .field p=>relocate fieldLayout Phase.field (fun _=>.unary .next) (FieldParse.machine p)
 | .unary p=>relocate unaryLayout Phase.unary (fun _=>.done) (BinaryUnaryCount.machine p)
 | .done=>.halt
def owners (raw word count:List Bool):Bank→List Bool
 | .field .stream=>raw | .field .rev=>word | .unary .count=>count | _=>[]
def cfg (p:Option Phase) (v:Register) (raw word count:List Bool):Cfg:=⟨p,v,owners raw word count⟩
def input (raw:List Bool) (v:Register):Cfg:=cfg (some (.field (.length true))) v raw [] []
def output (raw:List Bool) (x:ℕ):Cfg:=cfg none none raw [] (List.replicate x true)
theorem stack_calls (q:Phase):stackCalls (machine q)≤3:=by
 cases q with
 | field p=>rw [machine,relocate_calls];exact (FieldParse.stack_calls p).trans (by decide)
 | unary p=>rw [machine,relocate_calls];exact BinaryUnaryCount.stack_calls p
 | done=>decide
theorem field_run (xs tail:List Bool) (v:Register):
 Ticks (TM2.step machine) (3*xs.length+3) (input (FieldParse.wire xs++tail) v)
 (cfg (some (.unary .next)) none tail xs.reverse []):=by
 have h:=FieldParse.encoded_reverse_field xs tail v
 obtain ⟨s,hs,p,f⟩:=halt_to_next fieldLayout Phase.field (fun _=>.unary .next) FieldParse.machine machine
  (fun _=>rfl) h (b:=input (FieldParse.wire xs++tail) v) ⟨rfl,rfl,by funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl⟩
 have he:s=owners tail xs.reverse []:=by
   funext j;cases j with
   | field k=>have H:=congrFun p k;change List.map id (s (.field k))=_ at H;rw [List.map_id] at H;cases k <;> exact H
   | unary k=>cases k <;> exact f _ (by intro k e;cases e)
 rw [he] at hs
 exact hs
theorem unary_run (xs tail:List Bool) (x:ℕ) (hx:value xs=x):
 ∃n≤xs.length*(3*x+4)+3,Ticks (TM2.step machine) n
 (cfg (some (.unary .next)) none tail xs.reverse [])
 (output tail x):=by
 obtain ⟨n,hn,h⟩:=BinaryUnaryCount.scan_bits xs.reverse 0 none
 rw [List.length_reverse,BinaryUnaryCount.foldValue_reverse,hx] at hn
 rw [BinaryUnaryCount.foldValue_reverse,hx] at h
 simp only [mul_zero,zero_add] at hn h
 obtain ⟨s,hs,p,f⟩:=halt_to_next unaryLayout Phase.unary (fun _=>.done) BinaryUnaryCount.machine machine
   (fun _=>rfl) h (b:=cfg (some (.unary .next)) none tail xs.reverse []) ⟨rfl,rfl,by funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl⟩
 have he:s=owners tail [] (List.replicate x true):=by
   have hp (j:BinaryUnaryCount.Bank):s (unarySlot j)=BinaryUnaryCount.owners [] (List.replicate x true) [] j:=by
     have H:=congrFun p j;change List.map id (s (unarySlot j))=_ at H;rw [List.map_id] at H;exact H
   funext j;cases j with
   | field j=>cases j with
     | rev=>exact hp .word
     | _=>first | exact f _ (by intro k e;cases k <;> cases e)
   | unary j=>cases j with
     | word=>exact f _ (by intro k e;cases k <;> cases e)
     | count=>exact hp .count
     | work=>exact hp .work
 rw [he] at hs
 have hlast:Ticks (TM2.step machine) 1 (cfg (some .done) none tail [] (List.replicate x true)) (output tail x):=ticks_one rfl
 exact ⟨_,by omega,ticks_join hs hlast⟩
def clock (x:ℕ):ℕ:=(RawPadding.compactWord x).length*(3*x+7)+6
theorem encoded_nat (x:ℕ) (tail:List Bool) (v:Register):
 ∃n≤clock x,Ticks (TM2.step machine) n (input (FieldParse.wire (RawPadding.compactWord x)++tail) v) (output tail x):=by
 have h1:=field_run (RawPadding.compactWord x) tail v
 obtain ⟨n,hn,h2⟩:=unary_run (RawPadding.compactWord x) tail x (RawPadding.compactWord_value x)
 refine ⟨_,?_,ticks_join h1 h2⟩
 unfold clock
 rw [show 3*x+7=3+(3*x+4) by omega,Nat.mul_add]
 omega
end SharpSparseBases.Algorithm.Binary.DirectFieldNat
