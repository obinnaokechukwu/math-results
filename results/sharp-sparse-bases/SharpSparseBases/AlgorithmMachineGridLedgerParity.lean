module
public import SharpSparseBases.AlgorithmMachineGridJobScoreSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridLedgerParity
open Turing StackLinker GridOnline
def swapWord:GridOnlineStep.Word→GridOnlineStep.Word
  | .oldD=>.newD | .newD=>.oldD
  | .oldP=>.newP | .newP=>.oldP
  | .oldN=>.newN | .newN=>.oldN
  | k=>k
def swapFold:GridOnlineStep.Bank→GridOnlineStep.Bank
  | .inl k=>.inl (swapWord k)
  | .inr k=>.inr k
def swapScore:GridScaleOnlineJoin.Bank→GridScaleOnlineJoin.Bank
  | .inl k=>.inl k
  | .inr k=>.inr (swapFold k)
def swapJob {d J M:ℕ}:GridJobScoreJoin.Bank d J M→GridJobScoreJoin.Bank d J M
  | .inl k=>.inl k
  | .inr k=>.inr (swapScore k)
theorem swapWord_involutive:Function.Involutive swapWord:=by intro k;cases k <;> rfl
theorem swapFold_involutive:Function.Involutive swapFold:=by intro k;cases k with
  | inl k=>exact congrArg Sum.inl (swapWord_involutive k)
  | inr k=>rfl
theorem swapScore_involutive:Function.Involutive swapScore:=by intro k;cases k with
  | inl k=>rfl
  | inr k=>exact congrArg Sum.inr (swapFold_involutive k)
theorem swapJob_involutive {d J M:ℕ}:Function.Involutive (@swapJob d J M):=by intro k;cases k with
  | inl k=>rfl
  | inr k=>exact congrArg Sum.inr (swapScore_involutive k)

def paritySlot {d J M:ℕ} (b:Bool):GridJobScoreJoin.Bank d J M→GridJobScoreJoin.Bank d J M:=
  if b then swapJob else id
theorem parity_injective {d J M:ℕ} (b:Bool):Function.Injective (@paritySlot d J M b):=by
  cases b
  · exact fun _ _ h=>h
  · exact swapJob_involutive.injective
def parityLayout (d J M:ℕ) (b:Bool):Layout (GridJobScoreJoin.Alphabet (d:=d) (J:=J) (M:=M))
    (GridJobScoreJoin.Alphabet (d:=d) (J:=J) (M:=M)):=
  ⟨⟨paritySlot b,parity_injective b⟩,fun _=>Equiv.refl Bool⟩
theorem parity_involutive {d J M:ℕ} (b:Bool):Function.Involutive (paritySlot (d:=d) (J:=J) (M:=M) b):=by
  cases b
  · exact fun _=>rfl
  · exact swapJob_involutive

def initialWords (w:ℕ) (s:State):GridOnlineStep.Words
  | .oldD=>bits w s.den | .oldP=>bits w s.pos | .oldN=>bits w s.neg
  | _=>[]
def nextWords (w:ℕ) (s:State):GridOnlineStep.Words
  | .newD=>bits w s.den | .newP=>bits w s.pos | .newN=>bits w s.neg
  | _=>[]
theorem next_swap (w:ℕ) (s:State) (k:GridOnlineStep.Word):
    nextWords w s (swapWord k)=initialWords w s k:=by cases k <;> rfl
-- Actual online source word result differs from nextWords solely by the
-- preserved zero template (the shared owner is in GridAtomScale).
theorem retired_new (w:ℕ) (s:State) (q:Atom) (k:GridOnlineStep.Word) (hk:k≠.zero):
    GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s q) k=nextWords w (step s q) k:=by
  cases k <;> simp_all [GridOnlineRetire.retireWords,GridOnlineStep.outputWords,nextWords]

-- The old views after toggling are the physical new banks. No word copy
-- or metadata state containing a binary integer is needed.
theorem ledger_physical (w:ℕ) (s:State) (q:Atom) (k:GridOnlineStep.Word) (hk:k≠.zero):
    GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s q) (swapWord k)=
      initialWords w (step s q) k:=by
  rw [retired_new, next_swap]
  intro h
  have he:=congrArg swapWord h
  rw [swapWord_involutive] at he
  exact hk he

end SharpSparseBases.Algorithm.Binary.GridLedgerParity
