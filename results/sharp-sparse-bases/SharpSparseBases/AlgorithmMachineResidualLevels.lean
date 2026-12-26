module
public import SharpSparseBases.AlgorithmMachineResidualUnary
public import SharpSparseBases.AlgorithmMachineUnaryRange
import Mathlib.Tactic
/-! Physical source v=0,...,r enumeration from the actual residual
membership mask. Unary count lives in the same physical remaining
owner, one extra token pays inclusion of zero. The output is the
reverse stack order of all literal source level records. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ResidualLevels
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | count (b:ResidualUnary.Bank) | range (b:UnaryRange.Bank) deriving DecidableEq, Repr, Fintype
inductive Phase | count (p:ResidualUnary.Phase) | bump | range (p:UnaryRange.Phase) | done deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def countLayout:Layout ResidualUnary.Alphabet Alphabet:=
  ⟨⟨Bank.count,fun _ _ h=>Bank.count.inj h⟩,fun _=>Equiv.refl Bool⟩
def rangeSlot:UnaryRange.Bank→Bank | .remaining=>.count .count | b=>.range b
def rangeLayout:Layout UnaryRange.Alphabet Alphabet:=
  ⟨⟨rangeSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .count p=>relocate countLayout Phase.count (fun _=>.bump) (ResidualUnary.machine p)
  | .bump=>.push (.count .count) (fun _=>true) (.goto fun _=>.range .next)
  | .range p=>relocate rangeLayout Phase.range (fun _=>.done) (UnaryRange.machine p)
  | .done=>.halt
def owners (residual:List Bool) (remaining current:ℕ) (tail:List Bool):Bank→List Bool
  | .count b=>MaskCount.owners residual [] (List.replicate remaining true) [] [] [] b
  | .range b=>UnaryRange.owners 0 current [] tail b
def cfg (p:Option Phase) (v:Register) (residual:List Bool) (remaining current:ℕ) (tail:List Bool):Cfg:=
  ⟨p,v,owners residual remaining current tail⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | count p=>rw [machine,relocate_calls];exact ResidualUnary.stack_calls p
  | range p=>rw [machine,relocate_calls];exact UnaryRange.stack_calls p
  | _=>decide
theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

theorem countRun (residual:List Bool):
    Ticks (TM2.step machine) (2*residual.length+3)
      (cfg (some (.count (.read false))) none residual 0 0 [false])
      (cfg (some .bump) none residual (MaskCount.ones residual) 0 [false]):=by
  have h:=ResidualUnary.encoded_count residual
  apply liftExact countLayout Phase.count (fun _=>.bump) ResidualUnary.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj;cases j with
    | count b=>exact (hj b rfl).elim
    | range b=>rfl
set_option linter.unusedSimpArgs false in
theorem bumpStep (residual:List Bool) (n:ℕ):
    TM2.step machine (cfg (some .bump) none residual n 0 [false])=
      some (cfg (some (.range .next)) none residual (n+1) 0 [false]):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update,List.replicate_succ]
  funext k;cases k with
  | count b=>cases b <;> rfl
  | range b=>rfl
theorem rangeRun (residual:List Bool) (n:ℕ):
    ∃t≤n*(6*n+12)+2,Ticks (TM2.step machine) t
      (cfg (some (.range .next)) none residual n 0 [false])
      (cfg (some .done) none residual 0 n (TrialList.queueWire (((List.range n).map UnaryRange.tok).reverse))):=by
  obtain ⟨t,ht,h⟩:=UnaryRange.encoded_range n 0
  simp only [Nat.zero_add,←List.range_eq_range'] at h ht
  refine ⟨t,ht,?_⟩
  apply liftExact rangeLayout Phase.range (fun _=>.done) UnaryRange.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | count b=>cases b <;> first | rfl | exact (hj .remaining rfl).elim
    | range b=>cases b <;> first | rfl | exact (hj .current rfl).elim | exact (hj .out rfl).elim

def queue (residual:List Bool):List Bool:=TrialList.queueWire (((List.range (MaskCount.ones residual+1)).map UnaryRange.tok).reverse)
def clock (C:ℕ):ℕ:=2*C+3+1+(C+1)*(6*(C+1)+12)+3

theorem encoded_levels (residual:List Bool):
    ∃t≤clock residual.length,Ticks (TM2.step machine) t
      (cfg (some (.count (.read false))) none residual 0 0 [false])
      (cfg none none residual 0 (MaskCount.ones residual+1) (queue residual)):=by
  have h1:=countRun residual
  have h2:=ticks_one (bumpStep residual (MaskCount.ones residual))
  obtain ⟨n,hn,h3⟩:=rangeRun residual (MaskCount.ones residual+1)
  have h4:TM2.step machine (cfg (some .done) none residual 0 (MaskCount.ones residual+1) (queue residual))=
    some (cfg none none residual 0 (MaskCount.ones residual+1) (queue residual)):=rfl
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)⟩
  have h:=MaskCount.ones_le_length residual
  have hp:=Nat.mul_le_mul (show MaskCount.ones residual+1≤residual.length+1 by omega)
    (show 6*(MaskCount.ones residual+1)+12≤6*(residual.length+1)+12 by omega)
  unfold clock
  omega

theorem encoded_source_levels {C:ℕ} (remaining:Finset (Fin C)):
    ∃t≤clock C,Ticks (TM2.step machine) t
      (cfg (some (.count (.read false))) none (Bitmap.mask remaining) 0 0 [false])
      (cfg none none (Bitmap.mask remaining) 0 (remaining.card+1)
        (TrialList.queueWire (((List.range (remaining.card+1)).map UnaryRange.tok).reverse))):=by
  simpa [queue,MaskCount.ones_mask,Bitmap.mask_length] using encoded_levels (Bitmap.mask remaining)

end SharpSparseBases.Algorithm.Binary.ResidualLevels
