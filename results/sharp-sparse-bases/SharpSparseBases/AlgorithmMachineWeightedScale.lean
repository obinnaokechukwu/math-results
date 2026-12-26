module
public import SharpSparseBases.AlgorithmMachineReverseMove
public import SharpSparseBases.AlgorithmMachineProductTape
import Mathlib.Tactic

/-! Actual physical common J-family multiplier 2*K*g*k. The input
K magnitude is the high-first count output of SignedMagnitude and
g*k is the little-endian schoolbook product retained for initial
job coefficients. The actual schoolbook factor is preserved. One
physical push, reverse transfer and high guard-bit pop implement
doubling in the same fixed-width word. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedScale
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | mul (k:MultiplicationTM2.Bank) | out deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | mul (p:MultiplicationTM2.Phase) | shift | move (p:ReverseMove.Phase) | strip | done deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def mulLayout:Layout MultiplicationTM2.Alphabet Alphabet:=
  ⟨⟨Bank.mul,fun _ _ h=>Bank.mul.inj h⟩,fun _=>Equiv.refl Bool⟩
def moveSlot:ReverseMove.Bank→Bank
  | .word=>.mul .accumulator | .out=>.out
def moveLayout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨moveSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .mul p=>relocate mulLayout Phase.mul (fun _=>.shift) (MultiplicationTM2.machine p)
  | .shift=>.push (.mul .accumulator) (fun _=>false) (.goto fun _=>.move .move)
  | .move p=>relocate moveLayout Phase.move (fun _=>.strip) (ReverseMove.machine p)
  | .strip=>.pop .out (fun _ x=>x) (.goto fun _=>.done)
  | .done=>.halt
def owners (s:MultiplicationTM2.Bank→List Bool) (out:List Bool):Bank→List Bool
  | .mul b=>s b | .out=>out
def input (w K G:ℕ):Cfg:=
  ⟨(MultiplicationTM2.encodedInput w K G).l.map Phase.mul,none,
    owners (MultiplicationTM2.encodedInput w K G).stk []⟩
def productOwners (w G P:ℕ):MultiplicationTM2.Bank→List Bool:=
  MultiplicationTM2.bank ⟨.done,[],bits w G,bits w P,[],[],MultiplicationMachine.cleanInner⟩
def output (w G P:ℕ):Cfg:=
  ⟨none,some false,owners (Function.update (productOwners w G P) .accumulator []) (bits w (2*P)).reverse⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | mul p=>rw [machine,relocate_calls];exact (MultiplicationTM2.stack_calls p).trans (by decide)
  | move p=>rw [machine,relocate_calls];exact ReverseMove.stack_calls p
  | _=>decide
private theorem append_bit_value (xs:List Bool) (b:Bool):
    value (xs++[b])=value xs+2^xs.length*b.toNat := by
  induction xs with
  | nil=>simp [value]
  | cons a xs ih=>simp only [List.cons_append,value,List.length_cons,pow_succ',ih];ring
theorem double_shift (w P:ℕ) (h:2*P<2^w):
    (false::bits w P).reverse=false::(bits w (2*P)).reverse :=by
  obtain ⟨a,ha⟩:=MultiplicationMachine.shifted_split w P
  have hh:value (false::bits w P)=2*P:=by
    simp [value,value_bits (w:=w) (n:=P) (by omega)]
  rw [ha,append_bit_value,value_bits h] at hh
  have hzero:a=false:=by cases a <;> simp [bits_length] at hh ⊢
  rw [ha,hzero,List.reverse_append];rfl

theorem encoded (w K G:ℕ) (hK:K<2^w) (hG:G<2^w) (hP:2*(K*G)<2^w):
    ∃ n≤20*w^2+18*w+10,Ticks (TM2.step machine) n (input w K G) (output w G (K*G)) :=by
  obtain ⟨n,hn,r,h⟩:=MultiplicationTM2.encoded_product w K G hK hG (by omega) none
  have hr:Related mulLayout Phase.mul (fun _=>.shift) (MultiplicationTM2.encodedInput w K G) (input w K G):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change ((MultiplicationTM2.encodedInput w K G).stk k).map id=_
    simp
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next mulLayout Phase.mul (fun _=>.shift)
    MultiplicationTM2.machine machine (fun _=>rfl) h hr
  have he:s=owners (productOwners w G (K*G)) []:=by
    funext k
    cases k with
    | mul k=>have e:=congrFun hp k;change (s (.mul k)).map id=productOwners w G (K*G) k at e;simpa [owners] using e
    | out=>exact hf _ (by intro j h;cases h)
  rw [he] at hs
  let u:=productOwners w G (K*G)
  let v:=owners (Function.update u .accumulator (false::bits w (K*G))) []
  have hshift:TM2.step machine ⟨some .shift,r,owners u []⟩=some ⟨some (.move .move),r,v⟩:=by
    simp [machine,TM2.step,TM2.stepAux,v,owners,u,productOwners,MultiplicationTM2.bank]
    funext k;cases k with
    | out=>rfl
    | mul k=>cases k <;> rfl
  have hm:=ReverseMove.encoded (false::bits w (K*G)) [] r
  simp only [List.append_nil] at hm
  have hrel:Related moveLayout Phase.move (fun _=>.strip)
      (ReverseMove.cfg (some .move) r (false::bits w (K*G)) [])
      ⟨some (.move .move),r,v⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,moveLayout,moveSlot,ReverseMove.cfg,ReverseMove.owners,v,owners]
  obtain ⟨t,ht,hp',hf'⟩:=halt_to_next moveLayout Phase.move (fun _=>.strip)
    ReverseMove.machine machine (fun _=>rfl) hm hrel
  let v' := owners (Function.update u .accumulator []) (false::(bits w (2*(K*G))).reverse)
  have he':t=v':=by
    funext k
    cases k with
    | out=>
      have e:=congrFun hp' ReverseMove.Bank.out
      change (t .out).map id=(false::bits w (K*G)).reverse at e
      simpa [v',owners,double_shift w (K*G) hP] using e
    | mul k=>
      by_cases h:k=.accumulator
      · subst k
        have e:=congrFun hp' ReverseMove.Bank.word
        change (t (.mul .accumulator)).map id=[] at e
        simpa [v',owners] using e
      · rw [hf' _ (by intro j;cases j <;> simp [moveLayout,moveSlot,h])]
        simp [v,v',owners,h]
  rw [he'] at ht
  have hend:TM2.step machine ⟨some .strip,none,v'⟩=some ⟨some .done,some false,(output w G (K*G)).stk⟩:=by
    simp [machine,TM2.step,TM2.stepAux,v',output,owners,u]
    funext k;cases k <;> rfl
  have hhalt:TM2.step machine ⟨some .done,some false,(output w G (K*G)).stk⟩=some (output w G (K*G)):=rfl
  refine ⟨n+1+((false::bits w (K*G)).length+2)+1+1,?_,?_⟩
  · simp [bits_length];omega
  · exact ticks_join (ticks_join (ticks_join (ticks_join hs (ticks_one hshift)) ht) (ticks_one hend)) (ticks_one hhalt)

end SharpSparseBases.Algorithm.Binary.WeightedScale
