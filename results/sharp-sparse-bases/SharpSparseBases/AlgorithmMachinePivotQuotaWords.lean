module
public import SharpSparseBases.AlgorithmMachineUnaryBinary
public import SharpSparseBases.AlgorithmMachinePivotMissEval
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic
/-! Literal positive quota tokens to actual factor words s and s−1.
Paid fanout and a single physical token removal give the two independent
unary counters; both are converted by actual binary increments. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotQuotaWords
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | convert (b:Bool) (k:UnaryBinary.Bank) | saved | rev
deriving DecidableEq, Repr, Fintype
inductive Phase | copy (p:CopyWord.Phase) | drop | convert (b:Bool) (p:UnaryBinary.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot:CopyWord.Bank→Bank
  | .source=>.convert false .count | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.convert true .count
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def convLayout (b:Bool):Layout UnaryBinary.Alphabet Alphabet:=
  ⟨⟨Bank.convert b,fun _ _ h=>(Bank.convert.inj h).2⟩,fun _=>Equiv.refl Bool⟩
def finish (b:Bool):Phase:=if b then .done else .convert true .next
def machine:Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.drop) (CopyWord.machine p)
  | .drop=>.pop (.convert true .count) (fun _ _=>none) (.goto fun _=>.convert false .next)
  | .convert b p=>relocate (convLayout b) (Phase.convert b) (fun _=>finish b) (UnaryBinary.machine p)
  | .done=>.halt
def owners (xs ys a b:List Bool):Bank→List Bool
  | .convert false k=>UnaryBinary.owners xs a [] k
  | .convert true k=>UnaryBinary.owners ys b [] k
  | _=>[]
def cfg (q:Option Phase) (v:Register) (xs ys a b:List Bool):Cfg:=⟨q,v,owners xs ys a b⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
  | convert b p=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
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

theorem copyRun (xs a b:List Bool):
    Ticks (TM2.step machine) (3*xs.length+4)
      (cfg (some (.copy (.read false))) none xs [] a b)
      (cfg (some .drop) none xs xs a b):=by
  apply liftExact copyLayout Phase.copy (fun _=>.drop) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy xs none)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;cases j with
    | convert x k=>cases x <;> cases k <;> first | rfl | exact (hj .forwardCopy rfl).elim
    | _=>rfl
theorem dropStep (xs ys a b:List Bool):
    TM2.step machine (cfg (some .drop) none xs (true::ys) a b)=
      some (cfg (some (.convert false .next)) none xs ys a b):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  funext k;cases k with
  | convert x k=>cases x <;> cases k <;> rfl
  | _=>rfl
theorem firstRun (w s:ℕ) (ys b:List Bool) (hs:s<2^w):
    Ticks (TM2.step machine) (s*(2*w+3)+2)
      (cfg (some (.convert false .next)) none (List.replicate s true) ys (bits w 0) b)
      (cfg (some (.convert true .next)) none [] ys (bits w s) b):=by
  apply liftExact (convLayout false) (Phase.convert false) (fun _=>finish false) UnaryBinary.machine (fun _=>rfl) (UnaryBinary.encoded_convert w s none hs)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  · funext k;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | convert x k=>cases x <;> first | exact (hj k rfl).elim | rfl
    | _=>rfl
theorem secondRun (w s:ℕ) (a:List Bool) (hs:s<2^w):
    Ticks (TM2.step machine) (s*(2*w+3)+2)
      (cfg (some (.convert true .next)) none [] (List.replicate s true) a (bits w 0))
      (cfg (some .done) none [] [] a (bits w s)):=by
  apply liftExact (convLayout true) (Phase.convert true) (fun _=>finish true) UnaryBinary.machine (fun _=>rfl) (UnaryBinary.encoded_convert w s none hs)
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  · funext k;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | convert x k=>cases x <;> first | exact (hj k rfl).elim | rfl
    | _=>rfl
theorem encoded_words (w s:ℕ) (hs:0<s) (h:s<2^w):
    ∃ n≤3*s+10+2*s*(2*w+3), Ticks (TM2.step machine) n
      (cfg (some (.copy (.read false))) none (List.replicate s true) [] (bits w 0) (bits w 0))
      (cfg none none [] [] (PivotMissEval.rawWords w s false) (PivotMissEval.rawWords w s true)):=by
  have h₀:=copyRun (List.replicate s true) (bits w 0) (bits w 0)
  have hrep:List.replicate s true=true::List.replicate (s-1) true:=by
    conv_lhs=>rw [show s=(s-1)+1 by omega,List.replicate_succ]
  have h₁:=ticks_one (dropStep (List.replicate s true) (List.replicate (s-1) true) (bits w 0) (bits w 0))
  rw [←hrep] at h₁
  have h₂:=firstRun w s (List.replicate (s-1) true) (bits w 0) h
  have h₃:=secondRun w (s-1) (bits w s) (by omega)
  have h₄:TM2.step machine (cfg (some .done) none [] [] (bits w s) (bits w (s-1)))=
    some (cfg none none [] [] (bits w s) (bits w (s-1))):=rfl
  simp only [List.length_replicate] at h₀
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join h₀ h₁) h₂) h₃) (ticks_one h₄)⟩
  have hm:(s-1)*(2*w+3)≤s*(2*w+3):=Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [show 2*s*(2*w+3)=s*(2*w+3)+s*(2*w+3) by ring] 
  omega
end SharpSparseBases.Algorithm.Binary.PivotQuotaWords
