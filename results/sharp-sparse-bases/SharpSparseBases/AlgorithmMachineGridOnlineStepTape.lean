module
public import SharpSparseBases.AlgorithmMachineGridOnlineStep
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridWordMulAdd
open CountedStackCompiler
instance : Inhabited Phase:=⟨.done⟩
def phaseCode :Phase→ReverseMove.Phase⊕(MulAdd.Phase⊕Unit)
  | .rev p=>.inl p | .calcWord p=>.inr (.inl p) | .done=>.inr (.inr ())
theorem phaseCode_injective:Function.Injective phaseCode:=by
  intro x y h;cases x <;> cases y <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase

theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | rev p=>rw [machine,StackLinker.relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | calcWord p=>rw [machine,StackLinker.relocate_calls];exact MulAdd.stack_calls p
  | done=>simp [machine,stackCalls]

end SharpSparseBases.Algorithm.Binary.GridWordMulAdd

namespace SharpSparseBases.Algorithm.Binary.GridOnlineStep
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open GridOnline GridJobs
instance : Inhabited Phase:=⟨.done⟩
def phaseCode :Phase→(CopyStage×CompactCopy.Phase)⊕(MulStage⊕((MulStage×GridWordMulAdd.Phase)⊕Unit))
  | .copy k p=>.inl (k,p) | .reset k=>.inr (.inl k)
  | .mul k p=>.inr (.inr (.inl (k,p))) | .done=>.inr (.inr (.inr ()))
theorem phaseCode_injective:Function.Injective phaseCode:=by
  intro x y h;cases x <;> cases y <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_injective
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase

theorem stack_calls (b:Bool) (p:Phase):stackCalls (machine b p)≤3:=by
  cases p with
  | copy k p=>rw [machine,StackLinker.relocate_calls];exact CompactCopy.stack_calls p
  | mul k p=>rw [machine,StackLinker.relocate_calls];exact GridWordMulAdd.stack_calls p
  | reset k=>simp [machine,stackCalls]
  | done=>simp [machine,stackCalls]

private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial

theorem finite_support (b:Bool):∃ S,TM1.Supports (tr (machine b)) S:=by
  have h:TM2.Supports (machine b) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports (machine b) h⟩

theorem initial_bound (w:ℕ) (s:State) (q:Atom) (r:Reg):
    Bounded (cfg (some (.copy .dCopy .take)) r (inputWords w s q)).stk w:=by
  intro k
  cases k with
  | inr k=>simp [cfg,owners]
  | inl k=>cases k <;> simp [cfg,owners,inputWords,bits_length]

def price (w:ℕ):ℕ:=80*w^2+116*w+73
def ordinaryClock (w:ℕ):ℕ:=price w*(1+3*(2*(w+price w*3)+3))

theorem encoded_step_one_tape (w:ℕ) (s:State) (q:Atom) (r:Reg)
    (hD:s.den<2^w) (hP:s.pos<2^w) (hN:s.neg<2^w)
    (hn:q.num<2^w) (hd:q.den<2^w) (hterm:s.den*q.num<2^w)
    (hD':(step s q).den<2^w) (hP':(step s q).pos<2^w) (hN':(step s q).neg<2^w):
    ∃ z:TapeCfg Alphabet Phase Reg, ∃ t≤ordinaryClock w, ∃ v,
      TrCfg (cfg none v (outputWords w s q)) z ∧
      Ticks (TM1.step (tr (machine q.positive))) t
        (packedTape w (cfg (some (.copy .dCopy .take)) r (inputWords w s q))) z:=by
  obtain ⟨n,hn',v,hr⟩:=encoded_step w s q r hD hP hN hn hd hterm hD' hP' hN'
  have hb:=initial_bound w s q r
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine q.positive) hr
    (packedTape_related _ _ hb) _ 3 hb (stack_calls q.positive)
  refine ⟨z,t,ht.trans ?_,v,hcfg,htrace⟩
  unfold ordinaryClock price
  exact Nat.mul_le_mul hn' (by omega)

theorem encoded_budget_one_tape (J L k:ℕ) (hk:k+1≤J) (s:State) (q:Atom) (r:Reg)
    (hs:s.Budget (2^L) k) (hn:q.num≤2^L) (hd:q.den≤2^L):
    let w:=scoreWidth J L
    ∃ z:TapeCfg Alphabet Phase Reg, ∃ t≤ordinaryClock w, ∃ v,
      TrCfg (cfg none v (outputWords w s q)) z ∧
      Ticks (TM1.step (tr (machine q.positive))) t
        (packedTape w (cfg (some (.copy .dCopy .take)) r (inputWords w s q))) z:=by
  dsimp only
  obtain ⟨hD,hP,hN,hn',hd',hterm,hD',hP',hN'⟩:=step_words_fit s q J L k hk hs hn hd
  exact encoded_step_one_tape _ s q r hD hP hN hn' hd' hterm hD' hP' hN'

end SharpSparseBases.Algorithm.Binary.GridOnlineStep
