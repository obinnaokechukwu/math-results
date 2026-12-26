module
public import SharpSparseBases.AlgorithmMachineWeightedFactor

/-! The nested literal membership-token stream is consumed one support
at a time. The actual computed records are prepended, giving precisely
the reverse factor order used by the source DP. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedFactors
open Turing ConditionalTM2 CountedStackCompiler StackLinker
abbrev Tag:=WeightedTag.Tag
abbrev Bank:=WeightedFactor.Bank
abbrev Alphabet:=WeightedFactor.Alphabet
abbrev Reg:=WeightedFactor.Reg
inductive Phase | head | support (p : WeightedFactor.Phase) | error
deriving DecidableEq, Repr, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def layout : Layout Alphabet Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
 | .head=>.pop .source (fun _ x=>x) (.branch (·=some true) (.goto fun _=>.support .next)
     (.branch (·=some false) (.load (fun _=>none) .halt) (.goto fun _=>.error)))
 | .support p=>relocate layout Phase.support (fun _=>.head) (WeightedFactor.machine p)
 | .error=>.halt
def cfg (p : Phase) (r : Reg) (b w : ℕ) (source out : List Bool) : Cfg:=
  ⟨some p,r,WeightedFactor.owners (bits b 0) (bits w 0) [] source [] out⟩
def supportRecord (ts : List Tag) : List Bool:=true::WeightedFactor.supportWire ts
def wire (ts : List (List Tag)) : List Bool:=ts.flatMap supportRecord++[false]
theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | head | error=>decide
  | support p=>rw [machine,relocate_calls];exact WeightedFactor.stack_calls p

set_option linter.unusedSimpArgs false in
theorem one_support (b w : ℕ) (ts : List Tag) (tail out : List Bool) (r : Reg) (hb : 0<b) (hw : 0<w) :
    ∃ n≤1+WeightedFactor.price b w ts,
      Ticks (TM2.step machine) n
        (cfg .head r b w (supportRecord ts++tail) out)
        (cfg .head none b w tail (CompactFactor.factorRecord b w (WeightedFactor.supportFactor ts)++out)) := by
  have h₁ : TM2.step machine (cfg .head r b w (supportRecord ts++tail) out)=
       some (cfg (.support .next) (some true) b w (WeightedFactor.supportWire ts++tail) out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,WeightedFactor.owners,supportRecord,Function.update]
    funext k;cases k <;> rfl
  obtain ⟨n,hn,h⟩:=WeightedFactor.encoded_support b w ts tail out (some true) hb hw
  have hr : Related layout Phase.support (fun _=>.head)
      (WeightedFactor.input b w ts tail out (some true))
      (cfg (.support .next) (some true) b w (WeightedFactor.supportWire ts++tail) out) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((WeightedFactor.input b w ts tail out (some true)).stk k).map id=_
    rw [List.map_id]
  obtain ⟨s,hs,hv,_⟩:=halt_to_next layout Phase.support (fun _=>.head)
    WeightedFactor.machine machine (fun _=>rfl) h hr
  have he : s=(WeightedFactor.output b w ts tail out).stk := by
    funext k;have hh:=congrFun hv k;change (s k).map id=_ at hh;simpa [WeightedFactor.output] using hh
  subst s
  refine ⟨1+n,by omega,?_⟩
  exact ticks_join (ticks_one h₁) hs

def accumulated (b w : ℕ) (ts : List (List Tag)) : List Bool:=
  (ts.reverse.map WeightedFactor.supportFactor).flatMap (CompactFactor.factorRecord b w)
def loopPrice (b w : ℕ) (ts : List (List Tag)) : ℕ:=
  (ts.map fun t=>1+WeightedFactor.price b w t).sum
theorem loop_supports (b w : ℕ) (ts : List (List Tag)) (tail out : List Bool) (r : Reg)
    (hb : 0<b) (hw : 0<w) :
    ∃ n≤loopPrice b w ts,∃ z,
      Ticks (TM2.step machine) n
        (cfg .head r b w (ts.flatMap supportRecord++tail) out)
        (cfg .head z b w tail (accumulated b w ts++out)) := by
  induction ts generalizing out r with
  | nil=>exact ⟨0,by simp [loopPrice],r,by simp [accumulated];exact .nil _⟩
  | cons t ts ih=>
    obtain ⟨n,hn,h₁⟩:=one_support b w t (ts.flatMap supportRecord++tail) out r hb hw
    obtain ⟨m,hm,z,h₂⟩:=ih (CompactFactor.factorRecord b w (WeightedFactor.supportFactor t)++out) none
    refine ⟨n+m,?_,z,?_⟩
    · change n+m≤(1+WeightedFactor.price b w t)+loopPrice b w ts;omega
    · simpa [accumulated,List.reverse_cons,List.map_append,List.flatMap_append,List.append_assoc] using ticks_join h₁ h₂
def input (b w : ℕ) (ts : List (List Tag)) : Cfg:=cfg .head none b w (wire ts) [false]
def output (b w : ℕ) (ts : List (List Tag)) : Cfg:=
  ⟨none,none,WeightedFactor.owners (bits b 0) (bits w 0) [] [] []
    (CompactFactor.factorsWire b w ((ts.map WeightedFactor.supportFactor).reverse))⟩
set_option linter.unusedSimpArgs false in
theorem encoded_factors (b w : ℕ) (ts : List (List Tag)) (hb : 0<b) (hw : 0<w) :
    ∃ n≤loopPrice b w ts+1,Ticks (TM2.step machine) n (input b w ts) (output b w ts) := by
  obtain ⟨n,hn,z,h⟩:=loop_supports b w ts [false] [false] none hb hw
  have ht : TM2.step machine (cfg .head z b w [false] (accumulated b w ts++[false]))=
      some (output b w ts) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,output,WeightedFactor.owners,Function.update,
      accumulated,CompactFactor.factorsWire,List.map_reverse]
    funext k;cases k <;> rfl
  exact ⟨n+1,by omega,ticks_join h (ticks_one ht)⟩

end SharpSparseBases.Algorithm.Binary.WeightedFactors
