module
public import SharpSparseBases.AlgorithmMachineDescriptorWeight
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic

/-! Physical source multiplier selection. A real condition flag chooses
the retained high-first common, zero or initial-J magnitude bank.
Paid physical copy, exact source sign in finite terminal control. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorWeightSelect
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
open DescriptorWeight
inductive Bank | mag (owner:Owner) | work | out deriving DecidableEq,Repr,Fintype
inductive Phase | choose (family:Family) (commonNZ jNonneg jNZ:Bool) | copy (o:Owner) (sgn:Bool) (p:CompactCopy.Phase) | done (sgn:Bool)
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def slot (o:Owner):CompactCopy.Bank→Bank
  | .source=>.mag o | .work=>.work | .out=>.out
def layout (o:Owner):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨slot o,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .choose f nz jp jnz=>.goto fun r=>
      .copy (pick f (r.getD false)) (sign f (r.getD false) nz jp jnz) .take
  | .copy o sgn p=>relocate (layout o) (.copy o sgn) (fun _=>.done sgn) (CompactCopy.machine p)
  | .done _=>.halt
def owners (words:Owner→List Bool) (out:List Bool):Bank→List Bool
  | .mag o=>words o | .work=>[] | .out=>out
def cfg (p:Phase) (r:Register) (words:Owner→List Bool) (out:List Bool):Cfg:=⟨some p,r,owners words out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy o s p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | _=>simp [machine,stackCalls]
theorem encoded (f:Family) (flag nz jp jnz:Bool) (words:Owner→List Bool):
    Ticks (TM2.step machine) (2*(words (pick f flag)).length+4)
      (cfg (.choose f nz jp jnz) (some flag) words [])
      (cfg (.done (sign f flag nz jp jnz)) none words (words (pick f flag))) :=by
  let o:=pick f flag
  let s:=sign f flag nz jp jnz
  have h₁:TM2.step machine (cfg (.choose f nz jp jnz) (some flag) words [])=
      some (cfg (.copy o s .take) (some flag) words []):=rfl
  have h₂:=CompactCopy.encoded_copy (words o) [] (some flag)
  have hr:Related (layout o) (.copy o s) (fun _=>.done s)
      (CompactCopy.cfg .take (some flag) (words o) [] [])
      (cfg (.copy o s .take) (some flag) words []):=by
    refine ⟨rfl,rfl,?_⟩
    funext q;cases q <;> simp [project,layout,slot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (layout o) (.copy o s) (fun _=>.done s)
    CompactCopy.machine machine (fun _=>rfl) h₂ hr
  have he:t=owners words (words o):=by
    funext q
    have hget (b:CompactCopy.Bank):t (slot o b)=CompactCopy.owners (words o) [] (words o) b:=by
      have h:=congrFun hp b
      change (t (slot o b)).map id=_ at h
      simpa using h
    cases q with
    | work=>exact hget .work
    | out=>exact hget .out
    | mag j=>
      by_cases hj:j=o
      · subst j;exact hget .source
      · apply hf;intro b;cases b <;> simp_all [layout,slot]
  rw [he] at ht
  have h:=ticks_join (ticks_one h₁) ht
  have he' : 1+(2*(words o).length+3)=2*(words (pick f flag)).length+4:=by dsimp [o];omega
  rw [he'] at h
  exact h

theorem encoded_source (f:Family) (flag:Bool) (common:ℕ) (J:ℤ) (w:ℕ):
    let words:=fun o=>(bits w (mag common J o)).reverse
    Ticks (TM2.step machine) (2*w+4)
      (cfg (.choose f (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs))) (some flag) words [])
      (cfg (.done (decide (0≤weight f flag common J))) none words (bits w (weight f flag common J).natAbs).reverse):=by
  intro words
  have h:=encoded f flag (decide (0<common)) (decide (0≤J)) (decide (0<J.natAbs)) words
  rw [sign_exact] at h
  change Ticks _ (2*((bits w (mag common J (pick f flag))).reverse).length+4) _ _ at h
  have he:words (pick f flag)=(bits w (weight f flag common J).natAbs).reverse:=physical_word w f flag common J
  rw [he] at h
  simpa only [bits_length,List.length_reverse] using h
end SharpSparseBases.Algorithm.Binary.DescriptorWeightSelect
